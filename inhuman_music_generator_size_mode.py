#!/usr/bin/env python3
"""Generate deliberately unplayable randomized piano music.

Creates two files from the same random event data:
  <name>.musicxml  - open/import this in MuseScore for full notation
  <name>.mid       - MIDI playback with dynamics and basic articulation timing

Features:
  * 3:2 through 9:2 tuplets, with visible tuplet brackets in MusicXML
  * Wide articulation, ornament, dynamic, accidental, notehead, and fingering sets
  * Grace notes, tremolos, arpeggiation, glissandi, fermatas, breaths, and caesuras
  * Palette-style lines: hairpins, octave shifts, pedal, brackets, and dashes
  * Clef, key-signature, time-signature, barline, tempo, repeat, and jump changes
  * Chord symbols with fretboard diagrams, accordion registration, and bagpipe labels
  * Rehearsal marks, lyrics, figured-bass-like text, layout breaks, and score credits
  * Multiple independent voices and oversized chords

This covers the documented preset/optional notation families and a broad sample of
functional palette items as far as MusicXML can express them. MuseScore palettes are
customizable, some palettes have hidden More items, and the Master Palette's Symbols
section contains font-dependent, display-only glyphs. The script therefore cannot
reproduce every tile or every glyph across every installed font or custom palette.

Uses only the Python standard library.
"""

from __future__ import annotations

import argparse
import random
import struct
import os
import re
import secrets
import shutil
import subprocess
import sys
import tempfile
import time
import zipfile
import xml.etree.ElementTree as ET
from dataclasses import dataclass, replace
from pathlib import Path
from collections import Counter

# One quarter note is divided into 10,080 internal units. This is divisible
# by 32 (for 128th notes) and by every integer 3..9 (for exact tuplets).
# The same resolution is used for MusicXML divisions and MIDI PPQ.
UNITS_PER_QUARTER = 10_080
UNITS_PER_BAR = 4 * UNITS_PER_QUARTER  # 4/4
DIVISIONS = UNITS_PER_QUARTER
MIDI_PPQ = UNITS_PER_QUARTER

DURATION_TYPES = {
    315: "128th",
    630: "64th",
    1260: "32nd",
    2520: "16th",
    5040: "eighth",
    10080: "quarter",
    20160: "half",
    40320: "whole",
}

# Small values are weighted heavily. Every value divides a quarter note.
DURATION_CHOICES = [
    315, 315, 315, 315, 315,
    630, 630, 630, 630,
    1260, 1260, 1260,
    2520, 2520, 2520,
    5040, 5040,
    10080,
    20160,
]

# Sharp spellings keep pitch conversion simple and unambiguous.
PITCH_NAMES = [
    ("C", 0), ("C", 1), ("D", 0), ("D", 1),
    ("E", 0), ("F", 0), ("F", 1), ("G", 0),
    ("G", 1), ("A", 0), ("A", 1), ("B", 0),
]

# Palette coverage inventories. Most are emitted as their native MusicXML element;
# entries that MusicXML cannot represent 1:1 are approximated with text or omitted
# from MIDI playback, while remaining visible in the notation when possible.
ARTICULATION_XML = {
    "marcato": ("strong-accent", {"type": "up"}),
    "marcato-down": ("strong-accent", {"type": "down"}),
    "accent": ("accent", {}),
    "staccato": ("staccato", {}),
    "staccatissimo": ("staccatissimo", {}),
    "tenuto": ("tenuto", {}),
    "portato": ("detached-legato", {}),
    "detached-legato": ("detached-legato", {}),
    "spiccato": ("spiccato", {}),
    "soft-accent": ("soft-accent", {}),
    "stress": ("stress", {}),
    "unstress": ("unstress", {}),
    "scoop": ("scoop", {}),
    "plop": ("plop", {}),
    "doit": ("doit", {}),
    "falloff": ("falloff", {}),
    "other-articulation:laissez-vibrer": ("other-articulation", {}),
    "other-articulation:open-tone": ("other-articulation", {}),
}
ARTICULATION_CHOICES = list(ARTICULATION_XML)
CORE_ARTICULATIONS = (
    "marcato", "staccato", "staccatissimo", "tenuto", "accent",
    "portato", "spiccato", "marcato-down", "soft-accent",
)

TECHNICAL_CHOICES = (
    "up-bow", "down-bow", "open-string", "snap-pizzicato", "left-pizzicato",
    "harmonic", "artificial-harmonic", "stopped", "heel", "toe",
    "double-tongue", "triple-tongue", "fingernails", "thumb-position",
    "sul-ponticello", "sul-tasto", "hammer-on", "pull-off", "tap",
    "bend", "fret", "string", "golpe", "handbell", "damp", "damp-all",
)
TECHNICAL_XML = {
    "up-bow": "up-bow", "down-bow": "down-bow", "open-string": "open-string",
    "snap-pizzicato": "snap-pizzicato", "left-pizzicato": "other-technical",
    "harmonic": "other-technical", "artificial-harmonic": "other-technical", "stopped": "stopped",
    "heel": "heel", "toe": "toe", "double-tongue": "double-tongue",
    "triple-tongue": "triple-tongue", "fingernails": "fingernails",
    "thumb-position": "thumb-position", "sul-ponticello": "other-technical",
    "sul-tasto": "other-technical", "hammer-on": "other-technical", "pull-off": "other-technical",
    "tap": "other-technical", "bend": "other-technical", "fret": "fret", "string": "string",
    "golpe": "other-technical", "handbell": "other-technical",
    "damp": "other-technical", "damp-all": "other-technical",
}

ORNAMENT_XML = {
    "trill": "trill-mark",
    "turn": "turn",
    "delayed-turn": "delayed-turn",
    "inverted-turn": "inverted-turn",
    "mordent": "mordent",
    "inverted-mordent": "inverted-mordent",
    "schleifer": "schleifer",
    "shake": "shake",
    "tremblement": "tremblement",
    "haydn": "haydn",
}
ORNAMENT_CHOICES = list(ORNAMENT_XML)

# Standard dynamics plus common extended/sforzando forms.
DYNAMICS = {
    "pppp": 12, "ppp": 20, "pp": 30, "p": 42, "mp": 57,
    "mf": 76, "f": 94, "ff": 108, "fff": 119, "ffff": 126,
    "sf": 106, "sfp": 88, "sfpp": 58, "fp": 96,
    "rf": 108, "rfz": 119, "sfz": 124, "sffz": 127, "fz": 117,
    "niente": 1,
}
DYNAMIC_CHOICES = list(DYNAMICS)

# Common notehead forms supported by MusicXML and commonly exposed by MuseScore.
# Exact MusicXML 4.0 notehead-value spellings. In particular, several values
# contain spaces; converting them to hyphens produces invalid MusicXML.
NOTEHEAD_CHOICES = (
    "arrow down", "arrow up", "back slashed", "circle dot", "circle-x",
    "circled", "cluster", "cross", "diamond", "do", "fa", "fa up",
    "inverted triangle", "la", "left triangle", "mi", "none", "normal",
    "other", "re", "rectangle", "slash", "slashed", "so", "square",
    "ti", "triangle", "x",
)

# Complete MusicXML 4.0 accidental-value vocabulary, including microtonal,
# arrow, Turkish, and Persian accidentals. Some are primarily notational.
ACCIDENTAL_CHOICES = (
    "sharp", "natural", "flat", "double-sharp", "sharp-sharp", "flat-flat",
    "natural-sharp", "natural-flat", "quarter-flat", "quarter-sharp",
    "three-quarters-flat", "three-quarters-sharp", "sharp-down", "sharp-up",
    "natural-down", "natural-up", "flat-down", "flat-up",
    "double-sharp-down", "double-sharp-up", "flat-flat-down", "flat-flat-up",
    "arrow-down", "arrow-up", "triple-sharp", "triple-flat",
    "slash-quarter-sharp", "slash-sharp", "slash-flat", "double-slash-flat",
    "sharp-1", "sharp-2", "sharp-3", "sharp-5", "flat-1", "flat-2",
    "flat-3", "flat-4", "sori", "koron", "other",
)

ACCIDENTAL_XML = {
    1: "sharp", -1: "flat", 2: "double-sharp", -2: "flat-flat",
}

GRACE_NOTE_CHOICES = ("acciaccatura", "appoggiatura")
FERMATA_CHOICES = (
    "normal", "angled", "square", "double-angled", "double-square",
    "double-dot", "half-curve", "curlew",
)
BREATH_CHOICES = ("comma", "tick", "upbow", "salzedo")
BEAM_VALUE_CHOICES = ("begin", "continue", "end", "forward hook", "backward hook")
BEAM_FAN_CHOICES = ("accel", "rit", "none")
FINGERING_CHOICES = ("0", "1", "2", "3", "4", "5", "6", "T", "p", "i", "m", "a", "c", "L", "R")
BARLINE_STYLES = (
    "regular", "dotted", "dashed", "heavy", "light-light",
    "light-heavy", "heavy-light", "heavy-heavy", "tick", "short", "none",
)
TIME_SIGNATURES = (
    (2, 4, None), (3, 4, None), (4, 4, None), (5, 4, None), (7, 4, None),
    (2, 2, "cut"), (4, 4, "common"), (3, 2, None),
    (5, 8, None), (6, 8, None), (7, 8, None), (9, 8, None), (12, 8, None),
)
CLEF_CHOICES = {
    1: (("G", 2), ("C", 3), ("F", 4), ("percussion", 2)),
    2: (("F", 4), ("C", 4), ("G", 2), ("percussion", 2)),
}

TEMPO_WORDS = (
    "Grave", "Largo", "Larghetto", "Adagio", "Andante", "Andantino",
    "Moderato", "Allegretto", "Allegro", "Vivace", "Presto", "Prestissimo",
)
TEXT_MARKINGS = (
    "pizz.", "arco", "con sord.", "senza sord.", "sul pont.", "sul tasto",
    "col legno", "tremolo", "a tempo", "rubato", "molto agitato", "quasi niente",
    "D.C. al Fine", "D.C. al Coda", "D.S. al Fine", "To Coda", "Fine",
    "Nashville number: 5", "Roman numeral: V/V", "Figured bass: 6/5",
    "Guitar: let ring", "Guitar: palm mute", "Guitar: tremolo bar",
    "Keyboard: una corda", "Keyboard: sostenuto", "Accordion: free bass",
    "Accordion: standard bass", "Drum sticking: R L R L", "Buzz roll",
)
BAGPIPE_EMBELLISHMENTS = (
    "grip", "doubling", "birl", "throw on D", "taorluath", "crunluath",
    "half-doubling", "heavy doubling",
)

# Standard MIDI performance approximations for selected articulations.
ARTICULATION_LENGTH = {
    "staccatissimo": 0.22, "spiccato": 0.36, "staccato": 0.50,
    "portato": 0.68, "detached-legato": 0.72, "marcato": 0.88,
    "marcato-down": 0.88, "tenuto": 1.06,
}
ARTICULATION_VELOCITY = {
    "marcato": 14, "marcato-down": 14, "accent": 11, "stress": 8,
    "soft-accent": -8,
}

# Palette categories from the MuseScore 4 Advanced workspace, plus the optional
# Accordion palette and the Master Palette's Symbols category.
PALETTE_CATEGORIES = {
    "Grace Notes": ["acciaccatura", "appoggiatura", "multiple grace notes"],
    "Clefs": ["treble", "bass", "alto", "tenor", "percussion"],
    "Key Signatures": ["-7 through +7 fifths", "major", "minor"],
    "Time Signatures": ["2/4", "3/4", "4/4", "5/4", "7/4", "2/2", "3/2", "5/8", "6/8", "7/8", "9/8", "12/8"],
    "Barlines": list(BARLINE_STYLES),
    "Lines": ["slur", "hairpins", "octave shifts", "pedal", "trill line", "bracket", "dashes", "tempo line", "glissando"],
    "Arpeggios & Glissandi": ["arpeggiate up", "arpeggiate down", "glissando", "slide"],
    "Breaths & Pauses": ["breath comma", "breath tick", "caesura", "fermata"],
    "Brackets": ["brace", "bracket", "volta"],
    "Articulations & Ornaments": list(ARTICULATION_CHOICES) + list(ORNAMENT_CHOICES),
    "Accidentals": list(ACCIDENTAL_CHOICES),
    "Dynamics": list(DYNAMIC_CHOICES) + ["crescendo", "diminuendo"],
    "Fingering": ["0-6", "T (thumb)", "p", "i", "m", "a", "c", "L/R sticking", "circled string numbers", "lute fingerings"],
    "Note Heads": list(NOTEHEAD_CHOICES),
    "Keyboard": ["sustain pedal", "una corda", "sostenuto", "arpeggiation"],
    "Pitch": ["8va", "8vb", "15ma", "15mb", "ottava lines", "pitch shifts"],
    "Guitar": ["bend", "hammer-on", "pull-off", "tap", "slide", "let ring", "palm mute", "tremolo bar"],
    "Layout": ["system break", "page break", "title frame", "text frame", "fretboard diagram legend"],
    "Tremolo": ["single-note tremolo", "two-note tremolo", "rolls"],
    "Repeats & Jumps": ["forward repeat", "backward repeat", "volta", "segno", "coda", "D.C.", "D.S.", "Fine"],
    "Tempo": list(TEMPO_WORDS) + ["rit.", "accel."],
    "Text": ["staff text", "system text", "rehearsal marks", "lyrics", "chord symbols", "figured-bass-style text"],
    "Breaks & Spacers": ["system break", "page break", "measure spacing"],
    "Bagpipe Embellishments": list(BAGPIPE_EMBELLISHMENTS),
    "Beam Properties": ["begin", "continue", "end", "forward hook", "backward hook", "no beam", "break beam left", "break inner beams", "feathered accelerate", "feathered ritardando", "multiple beam levels"],
    "Frames & Measures": ["title/credit frame", "measure width", "implicit measure", "page/system layout"],
    "Fretboard Diagrams": ["6-string chord frame", "finger/fret positions"],
    "Accordion": ["high register", "middle register", "low register", "free bass", "standard bass"],
    "Symbols (Master Palette)": ["music-font glyphs and text; curated sample only because this is font-dependent and display-only"],
}

@dataclass(frozen=True)
class Event:
    start: int                         # 128th/tuplet-resolution units from bar start
    length: int                        # exact duration in internal units
    pitches: tuple[int, ...]           # MIDI pitches; empty tuple means rest
    velocity: int
    notated_type: str | None = None    # overrides standard duration type for tuplets
    tuplet_actual: int | None = None   # e.g. 7 for a 7:2 tuplet
    tuplet_normal: int | None = None   # usually 2
    tuplet_start: bool = False
    tuplet_stop: bool = False
    articulations: tuple[str, ...] = ()
    ornaments: tuple[str, ...] = ()
    dynamic: str | None = None
    accidental_mark: str | None = None
    grace_kind: str | None = None
    notehead: str | None = None
    fingering: str | None = None
    technical_marks: tuple[str, ...] = ()
    fermata: str | None = None
    breath_mark: str | None = None
    arpeggiate: str | None = None
    tremolo_marks: int | None = None
    tremolo_mode: str | None = None  # single, start, stop
    beam_values: tuple[tuple[int, str], ...] = ()
    beam_fans: tuple[tuple[int, str], ...] = ()
    glissando_state: str | None = None
    slide_state: str | None = None
    slur_state: str | None = None
    lyric_text: str | None = None


@dataclass(frozen=True)
class Voice:
    staff: int                         # 1 = treble staff, 2 = bass staff
    voice_number: int                  # voice number on that staff
    midi_channel: int
    events_by_bar: tuple[tuple[Event, ...], ...]


def midi_pitch_to_musicxml(midi_pitch: int) -> tuple[str, int, int]:
    """Return (step, alter, octave) for a MIDI pitch number."""
    pitch_class = midi_pitch % 12
    octave = midi_pitch // 12 - 1
    step, alter = PITCH_NAMES[pitch_class]
    return step, alter, octave


def choose_event_features(
    rng: random.Random,
    has_pitches: bool,
    articulation_chance: float,
    ornament_chance: float,
    dynamics_chance: float,
) -> tuple[tuple[str, ...], tuple[str, ...], str | None, int]:
    if not has_pitches:
        return (), (), None, rng.randint(40, 100)

    articulations: tuple[str, ...] = ()
    if rng.random() < articulation_chance:
        count = rng.choices([1, 2, 3], weights=[65, 28, 7], k=1)[0]
        articulations = tuple(rng.sample(ARTICULATION_CHOICES, count))

    ornaments: tuple[str, ...] = ()
    if rng.random() < ornament_chance:
        ornaments = (rng.choice(ORNAMENT_CHOICES),)

    dynamic = rng.choice(DYNAMIC_CHOICES) if rng.random() < dynamics_chance else None
    if dynamic:
        velocity = max(1, min(127, DYNAMICS[dynamic] + rng.randint(-5, 5)))
    else:
        velocity = rng.randint(45, 119)

    return articulations, ornaments, dynamic, velocity


def make_event(
    rng: random.Random,
    start: int,
    length: int,
    low_pitch: int,
    high_pitch: int,
    max_chord: int,
    rest_chance: float,
    articulation_chance: float,
    ornament_chance: float,
    dynamics_chance: float,
    *,
    force_huge_chord: bool = False,
    notated_type: str | None = None,
    tuplet_actual: int | None = None,
    tuplet_normal: int | None = None,
    tuplet_start: bool = False,
    tuplet_stop: bool = False,
) -> Event:
    if not force_huge_chord and rng.random() < rest_chance:
        pitches: tuple[int, ...] = ()
    else:
        if force_huge_chord and max_chord >= 11:
            chord_size = rng.randint(11, max_chord)
        else:
            chord_size = rng.randint(1, max_chord)
        pitches = tuple(sorted(rng.sample(
            range(low_pitch, high_pitch + 1), chord_size
        )))

    articulations, ornaments, dynamic, velocity = choose_event_features(
        rng, bool(pitches), articulation_chance, ornament_chance, dynamics_chance
    )
    grace_kind = None
    notehead = None
    fingering = None
    technical_marks: tuple[str, ...] = ()
    fermata = None
    breath_mark = None
    arpeggiate = None
    tremolo_marks = None
    tremolo_mode = None
    lyric_text = None
    accidental_mark = None
    if pitches:
        if rng.random() < 0.12:
            accidental_mark = rng.choice(ACCIDENTAL_CHOICES)
        if rng.random() < 0.13:
            grace_kind = rng.choice(GRACE_NOTE_CHOICES)
        if rng.random() < 0.32:
            notehead = rng.choice(NOTEHEAD_CHOICES)
        if rng.random() < 0.22:
            fingering = rng.choice(FINGERING_CHOICES)
        if rng.random() < 0.18:
            technical_marks = tuple(rng.sample(TECHNICAL_CHOICES, k=1))
        if rng.random() < 0.06:
            fermata = rng.choice(FERMATA_CHOICES)
        if rng.random() < 0.07:
            breath_mark = rng.choice(BREATH_CHOICES)
        if len(pitches) > 1 and rng.random() < 0.22:
            arpeggiate = rng.choice(("up", "down", "non-arpeggiate"))
        if rng.random() < 0.12:
            tremolo_marks = rng.randint(1, 4)
            tremolo_mode = "single"
        if rng.random() < 0.06:
            lyric_text = rng.choice(("IN", "HU", "MAN", "AAAA", "fortissimo", "impossible"))

    return Event(
        start=start,
        length=length,
        pitches=pitches,
        velocity=velocity,
        notated_type=notated_type,
        tuplet_actual=tuplet_actual,
        tuplet_normal=tuplet_normal,
        tuplet_start=tuplet_start,
        tuplet_stop=tuplet_stop,
        articulations=articulations,
        ornaments=ornaments,
        dynamic=dynamic,
        accidental_mark=accidental_mark,
        grace_kind=grace_kind,
        notehead=notehead,
        fingering=fingering,
        technical_marks=technical_marks,
        fermata=fermata,
        breath_mark=breath_mark,
        arpeggiate=arpeggiate,
        tremolo_marks=tremolo_marks,
        tremolo_mode=tremolo_mode,
        lyric_text=lyric_text,
    )


def make_voice_events(
    rng: random.Random,
    bars: int,
    bar_lengths: list[int],
    low_pitch: int,
    high_pitch: int,
    max_chord: int,
    rest_chance: float,
    tuplet_chance: float,
    articulation_chance: float,
    ornament_chance: float,
    dynamics_chance: float,
) -> tuple[tuple[Event, ...], ...]:
    result: list[tuple[Event, ...]] = []

    for bar_index in range(bars):
        events: list[Event] = []
        cursor = 0
        this_bar_length = bar_lengths[bar_index]

        while cursor < this_bar_length:
            remaining = this_bar_length - cursor

            # Force one random 3:2 through 9:2 tuplet in the first bar of each
            # voice. Later tuplets are inserted probabilistically.
            force_first_tuplet = bar_index == 0 and cursor == 0
            make_tuplet = remaining >= UNITS_PER_QUARTER and (
                force_first_tuplet or rng.random() < tuplet_chance
            )

            if make_tuplet:
                actual = rng.randint(3, 9)
                note_length = UNITS_PER_QUARTER // actual
                for tuplet_index in range(actual):
                    event = make_event(
                        rng=rng,
                        start=cursor,
                        length=note_length,
                        low_pitch=low_pitch,
                        high_pitch=high_pitch,
                        max_chord=max_chord,
                        rest_chance=rest_chance,
                        articulation_chance=articulation_chance,
                        ornament_chance=ornament_chance,
                        dynamics_chance=dynamics_chance,
                        force_huge_chord=(cursor == 0),
                        notated_type="eighth",
                        tuplet_actual=actual,
                        tuplet_normal=2,
                        tuplet_start=(tuplet_index == 0),
                        tuplet_stop=(tuplet_index == actual - 1),
                    )
                    events.append(event)
                    cursor += note_length
                continue

            possible = [duration for duration in DURATION_CHOICES if duration <= remaining]
            length = rng.choice(possible)
            event = make_event(
                rng=rng,
                start=cursor,
                length=length,
                low_pitch=low_pitch,
                high_pitch=high_pitch,
                max_chord=max_chord,
                rest_chance=rest_chance,
                articulation_chance=articulation_chance,
                ornament_chance=ornament_chance,
                dynamics_chance=dynamics_chance,
                force_huge_chord=(cursor == 0),
            )
            events.append(event)
            cursor += length

        if cursor != this_bar_length:
            raise AssertionError(f"Voice bar ended at {cursor}, expected {this_bar_length}")
        # Explicit beam states for dense notes. Each beam level is grouped
        # independently so 32nd/64th/128th passages receive additional beams.
        events = assign_beams(events)
        result.append(tuple(events))

    return tuple(result)


def assign_beams(events: list[Event]) -> list[Event]:
    """Assign valid begin/continue/end beam groups to consecutive short notes."""
    result = list(events)
    for level in range(1, 6):
        threshold = UNITS_PER_QUARTER // (2 ** level)
        eligible = [i for i, event in enumerate(result)
                    if event.pitches and event.length <= threshold]
        groups: list[list[int]] = []
        current: list[int] = []
        for index in eligible:
            if current and index != current[-1] + 1:
                if len(current) >= 2:
                    groups.append(current)
                current = []
            current.append(index)
        if len(current) >= 2:
            groups.append(current)
        for group_no, group in enumerate(groups):
            fan = BEAM_FAN_CHOICES[group_no % len(BEAM_FAN_CHOICES)]
            for position, index in enumerate(group):
                state = "begin" if position == 0 else "end" if position == len(group) - 1 else "continue"
                event = result[index]
                beam_values = dict(event.beam_values)
                beam_values[level] = state
                beam_fans = dict(event.beam_fans)
                if position == 0:
                    beam_fans[level] = fan
                result[index] = replace(
                    event,
                    beam_values=tuple(sorted(beam_values.items())),
                    beam_fans=tuple(sorted(beam_fans.items())),
                )
    # Pair glissandi/slurs across adjacent pitched events. These are deliberately
    # dense and often overlap other markings in this composition.
    pitched = [i for i, event in enumerate(result) if event.pitches]
    for pair_no, pos in enumerate(range(0, len(pitched) - 1, 11)):
        first, second = pitched[pos], pitched[pos + 1]
        result[first] = replace(
            result[first], glissando_state="start", slide_state="start", slur_state="start"
        )
        result[second] = replace(
            result[second], glissando_state="stop", slide_state="stop", slur_state="stop"
        )
    for pos in range(4, len(pitched) - 1, 37):
        first, second = pitched[pos], pitched[pos + 1]
        marks = 2 + (pos % 2)
        result[first] = replace(result[first], tremolo_marks=marks, tremolo_mode="start")
        result[second] = replace(result[second], tremolo_marks=marks, tremolo_mode="stop")
    return result


def ensure_notation_coverage(voices: list[Voice]) -> list[Voice]:
    """Guarantee every enumerated expressive option appears at least once."""
    mutable = [
        [list(bar_events) for bar_events in voice.events_by_bar]
        for voice in voices
    ]
    positions = [
        (vi, bi, ei)
        for vi, voice_bars in enumerate(mutable)
        for bi, bar in enumerate(voice_bars)
        for ei, event in enumerate(bar)
        if event.pitches
    ]
    if not positions:
        return voices

    cursor = 0

    def update_next(**changes: object) -> None:
        nonlocal cursor
        vi, bi, ei = positions[cursor % len(positions)]
        cursor += 1
        mutable[vi][bi][ei] = replace(mutable[vi][bi][ei], **changes)

    # Every named articulation and ornament option in the generator's palette
    # inventory is forced into each output, not left to random probability.
    for articulation in ARTICULATION_CHOICES:
        update_next(articulations=(articulation,))
    for ornament in ORNAMENT_CHOICES:
        update_next(ornaments=(ornament,))
    for dynamic in DYNAMIC_CHOICES:
        update_next(dynamic=dynamic, velocity=DYNAMICS[dynamic])
    for accidental in ACCIDENTAL_CHOICES:
        update_next(accidental_mark=accidental)
    for notehead in NOTEHEAD_CHOICES:
        update_next(notehead=notehead)
    for grace_kind in GRACE_NOTE_CHOICES:
        update_next(grace_kind=grace_kind)
    for technical in TECHNICAL_CHOICES:
        update_next(technical_marks=(technical,))
    for fingering in FINGERING_CHOICES:
        update_next(fingering=fingering)
    for fermata in FERMATA_CHOICES:
        update_next(fermata=fermata)
    for breath in BREATH_CHOICES:
        update_next(breath_mark=breath)
    for marks in (1, 2, 3, 4):
        update_next(tremolo_marks=marks)
    for direction in ("up", "down"):
        update_next(arpeggiate=direction)
    # Ensure both MusicXML beam-hook values occur in addition to normal beams.
    for beam_value in ("forward hook", "backward hook"):
        vi, bi, ei = positions[cursor % len(positions)]
        cursor += 1
        event = mutable[vi][bi][ei]
        mutable[vi][bi][ei] = replace(event, beam_values=((1, beam_value),))
    update_next(lyric_text="UNPLAYABLE")

    return [
        replace(voice, events_by_bar=tuple(tuple(bar) for bar in voice_bars))
        for voice, voice_bars in zip(voices, mutable)
    ]


def add_text(parent: ET.Element, tag: str, value: object) -> ET.Element:
    node = ET.SubElement(parent, tag)
    node.text = str(value)
    return node


def add_dynamic_direction(
    measure: ET.Element, event: Event, staff: int, voice_number: int
) -> None:
    if not event.dynamic:
        return
    direction = ET.SubElement(measure, "direction", placement="above")
    direction_type = ET.SubElement(direction, "direction-type")
    dynamics = ET.SubElement(direction_type, "dynamics")
    native_dynamics = {
        "pppp", "ppp", "pp", "p", "mp", "mf", "f", "ff", "fff", "ffff",
        "sf", "sfp", "sfpp", "fp", "sfz", "fz",
    }
    if event.dynamic in native_dynamics:
        add_text(dynamics, event.dynamic, "")
    else:
        add_text(dynamics, "other-dynamics", event.dynamic)
    add_text(direction, "voice", voice_number)
    add_text(direction, "staff", staff)
    sound_level = round(DYNAMICS[event.dynamic] / 127 * 100)
    ET.SubElement(direction, "sound", dynamics=str(sound_level))


def add_direction_words(measure: ET.Element, words: str, staff: int = 1,
                        placement: str = "above", offset: int | None = None) -> None:
    direction = ET.SubElement(measure, "direction", placement=placement)
    direction_type = ET.SubElement(direction, "direction-type")
    add_text(direction_type, "words", words)
    if offset is not None:
        add_text(direction, "offset", offset)
    add_text(direction, "staff", staff)


def add_spanner_direction(measure: ET.Element, tag: str, state: str,
                          offset: int, *, number: int = 1, **attrs: str) -> None:
    direction = ET.SubElement(measure, "direction", placement="below")
    direction_type = ET.SubElement(direction, "direction-type")
    xml_attrs = {key.replace("_", "-"): value for key, value in attrs.items()}
    ET.SubElement(direction_type, tag, {"type": state, "number": str(number), **xml_attrs})
    add_text(direction, "offset", offset)
    add_text(direction, "staff", 1)


def add_palette_measure_markings(
    measure: ET.Element,
    bar_index: int,
    bar_length: int,
    total_bars: int,
    tempo: int,
) -> None:
    """Add representative range-/measure-level items from MuseScore palettes."""
    # Tempo palette: spoken tempo + metronome mark + playback tempo.
    direction = ET.SubElement(measure, "direction", placement="above")
    direction_type = ET.SubElement(direction, "direction-type")
    add_text(direction_type, "words", TEMPO_WORDS[bar_index % len(TEMPO_WORDS)])
    metronome = ET.SubElement(direction_type, "metronome")
    add_text(metronome, "beat-unit", "quarter")
    add_text(metronome, "per-minute", tempo)
    ET.SubElement(direction, "sound", tempo=str(tempo))

    # Text palette: expressive text, staff/system-style text, and rehearsal marks.
    add_direction_words(measure, TEXT_MARKINGS[bar_index % len(TEXT_MARKINGS)], 1)
    rehearsal = ET.SubElement(measure, "direction", placement="above")
    rehearsal_type = ET.SubElement(rehearsal, "direction-type")
    add_text(rehearsal_type, "rehearsal", chr(65 + (bar_index % 26)))
    add_text(rehearsal, "staff", 1)

    # Bagpipe Embellishments: grace-note events are used elsewhere; these labels
    # name the specialised embellishment requested from that optional palette.
    add_direction_words(
        measure,
        "Bagpipe: " + BAGPIPE_EMBELLISHMENTS[bar_index % len(BAGPIPE_EMBELLISHMENTS)],
        2,
    )

    # Accordion palette: these are genuine MusicXML accordion-registration tags.
    if bar_index % 3 == 0:
        acc = ET.SubElement(measure, "direction", placement="above")
        acc_type = ET.SubElement(acc, "direction-type")
        registration = ET.SubElement(acc_type, "accordion-registration")
        if bar_index % 2 == 0:
            ET.SubElement(registration, "accordion-high")
        ET.SubElement(registration, "accordion-middle")
        if bar_index % 4 == 0:
            ET.SubElement(registration, "accordion-low")
        add_text(acc, "staff", 1)

    # Lines palette: only emit spanners when their matching stop measure exists.
    # MuseScore's MusicXML importer is more reliable when a score never ends with
    # an open wedge, octave shift, pedal, dash, or bracket line.
    if total_bars >= 2 and bar_index == 0:
        add_spanner_direction(measure, "wedge", "crescendo", 0, spread="15")
        add_spanner_direction(measure, "octave-shift", "up", 0, size="8")
        add_spanner_direction(measure, "pedal", "start", 0)
        add_spanner_direction(measure, "dashes", "start", 0)
        add_spanner_direction(measure, "bracket", "start", 0, line_end="down", line_type="dashed")
    if total_bars >= 2 and bar_index == 1:
        add_spanner_direction(measure, "wedge", "stop", 0)
        add_spanner_direction(measure, "octave-shift", "stop", 0, size="8")
        add_spanner_direction(measure, "pedal", "stop", 0)
        add_spanner_direction(measure, "dashes", "stop", 0)
        add_spanner_direction(measure, "bracket", "stop", 0, line_end="down", line_type="dashed")
    # This second line pair needs five measures: start in measure 3, stop the
    # diminuendo in measure 4, and close the octave shift in measure 5.
    if total_bars >= 5 and bar_index == 2:
        add_spanner_direction(measure, "wedge", "diminuendo", 0, spread="15", number=2)
    if total_bars >= 5 and bar_index == 3:
        add_spanner_direction(measure, "wedge", "stop", 0, number=2)
        add_spanner_direction(measure, "octave-shift", "down", 0, size="15", number=2)
    if total_bars >= 5 and bar_index == 4:
        add_spanner_direction(measure, "octave-shift", "stop", 0, size="15", number=2)

    # Repeats & Jumps: never leave a forward repeat or ending without its close.
    if total_bars >= 4 and bar_index == 0:
        jump = ET.SubElement(measure, "direction", placement="above")
        jt = ET.SubElement(jump, "direction-type")
        ET.SubElement(jt, "segno")
        ET.SubElement(jump, "sound", segno="segno")
    if total_bars >= 4 and bar_index == 3:
        jump = ET.SubElement(measure, "direction", placement="above")
        jt = ET.SubElement(jump, "direction-type")
        add_text(jt, "words", "D.S. al Coda")
        ET.SubElement(jump, "sound", dalsegno="segno", tocoda="coda")
    if total_bars >= 4 and bar_index == total_bars - 1:
        jump = ET.SubElement(measure, "direction", placement="above")
        jt = ET.SubElement(jump, "direction-type")
        ET.SubElement(jt, "coda")
        add_text(jt, "words", "Fine")
        ET.SubElement(jump, "sound", fine="Fine")

    # A little caesura text supplements the note-attached breath/fermata marks.
    if bar_index % 5 == 0:
        pause = ET.SubElement(measure, "direction", placement="above")
        pt = ET.SubElement(pause, "direction-type")
        ET.SubElement(pt, "caesura")

    # Named palette items that have no one-to-one MusicXML representation are
    # surfaced as text directions instead of being silently omitted.
    if bar_index % 4 == 0:
        add_direction_words(measure, "Text palette sample: " + TEXT_MARKINGS[(bar_index + 9) % len(TEXT_MARKINGS)])
    if bar_index % 3 == 1:
        add_direction_words(measure, "Accordion register: " + ("free bass" if bar_index % 2 else "standard bass"))


def add_fretboard_harmony(measure: ET.Element, bar_index: int) -> None:
    """Add a chord symbol with a 6-string fretboard frame."""
    roots = ("C", "D", "E", "F", "G", "A", "B")
    kinds = ("major", "minor", "dominant", "major-seventh", "minor-seventh", "diminished")
    root = roots[bar_index % len(roots)]
    harmony = ET.SubElement(measure, "harmony")
    root_node = ET.SubElement(harmony, "root")
    add_text(root_node, "root-step", root)
    add_text(harmony, "kind", kinds[bar_index % len(kinds)])
    frame = ET.SubElement(harmony, "frame")
    add_text(frame, "frame-strings", 6)
    add_text(frame, "frame-frets", 5)
    add_text(frame, "first-fret", 1)
    # A deliberately dense, absurd chord-box diagram.
    for string_no in range(1, 7):
        frame_note = ET.SubElement(frame, "frame-note")
        add_text(frame_note, "string", string_no)
        add_text(frame_note, "fret", 1 + ((string_no + bar_index) % 5))
        add_text(frame_note, "fingering", (string_no % 4) + 1)


def add_figured_bass(measure: ET.Element, bar_index: int) -> None:
    """Emit a native MusicXML figured-bass stack as a Text-palette analogue."""
    figures = (("6", "5"), ("6", "4"), ("7",), ("9", "7", "5"))[bar_index % 4]
    figured_bass = ET.SubElement(measure, "figured-bass", placement="below")
    for number in figures:
        figure = ET.SubElement(figured_bass, "figure")
        if bar_index % 3 == 0 and number == figures[0]:
            add_text(figure, "prefix", "sharp")
        add_text(figure, "figure-number", number)
        if bar_index % 5 == 0 and number == figures[-1]:
            add_text(figure, "suffix", "slash")


def add_grace_note(measure: ET.Element, event: Event, staff: int, voice_number: int) -> None:
    if not event.grace_kind or not event.pitches:
        return
    base = event.pitches[0]
    grace_pitch = max(0, min(127, base + (1 if event.grace_kind == "acciaccatura" else -2)))
    step, alter, octave = midi_pitch_to_musicxml(grace_pitch)
    note = ET.SubElement(measure, "note")
    if event.grace_kind == "acciaccatura":
        ET.SubElement(note, "grace", slash="yes")
    else:
        ET.SubElement(note, "grace")
    pitch = ET.SubElement(note, "pitch")
    add_text(pitch, "step", step)
    if alter:
        add_text(pitch, "alter", alter)
    add_text(pitch, "octave", octave)
    add_text(note, "voice", voice_number)
    add_text(note, "type", "16th")
    add_text(note, "staff", staff)


def add_musicxml_note(
    measure: ET.Element,
    event: Event,
    staff: int,
    voice_number: int,
    is_chord_member: bool,
) -> None:
    if not is_chord_member:
        add_grace_note(measure, event, staff, voice_number)

    note = ET.SubElement(measure, "note")
    if is_chord_member:
        ET.SubElement(note, "chord")

    if not event.pitches:
        ET.SubElement(note, "rest")
    else:
        step, alter, octave = midi_pitch_to_musicxml(event.pitches[0])
        pitch = ET.SubElement(note, "pitch")
        add_text(pitch, "step", step)
        if alter:
            add_text(pitch, "alter", alter)
        add_text(pitch, "octave", octave)

    add_text(note, "duration", event.length)
    add_text(note, "voice", voice_number)
    add_text(note, "type", event.notated_type or DURATION_TYPES[event.length])

    if event.pitches:
        if event.accidental_mark:
            # Deliberately randomized, sometimes microtonal/contradictory visual
            # accidentals are part of the score's impossible-notation character.
            add_text(note, "accidental", event.accidental_mark)
        else:
            _step, alter, _octave = midi_pitch_to_musicxml(event.pitches[0])
            accidental = ACCIDENTAL_XML.get(alter)
            if accidental:
                add_text(note, "accidental", accidental)

    if event.tuplet_actual is not None:
        time_modification = ET.SubElement(note, "time-modification")
        add_text(time_modification, "actual-notes", event.tuplet_actual)
        add_text(time_modification, "normal-notes", event.tuplet_normal or 2)

    if event.notehead and event.pitches:
        add_text(note, "notehead", event.notehead)

    add_text(note, "staff", staff)
    fan_by_level = dict(event.beam_fans)
    for beam_number, beam_value in event.beam_values:
        beam_attrs = {"number": str(beam_number)}
        if beam_value in ("begin", "continue") and beam_number in fan_by_level:
            beam_attrs["fan"] = fan_by_level[beam_number]
        add_text(note, "beam", beam_value).attrib.update(beam_attrs)

    if is_chord_member:
        return

    has_notations = (
        event.tuplet_start or event.tuplet_stop or event.articulations
        or event.ornaments or event.technical_marks or event.fingering
        or event.fermata or event.breath_mark or event.arpeggiate
        or event.tremolo_marks or event.glissando_state or event.slide_state or event.slur_state
    )
    notations = ET.SubElement(note, "notations") if has_notations else None
    if notations is not None:
        # MusicXML line numbers identify independent concurrent notation lines.
        # Give each staff/voice its own number rather than reusing one number.
        notation_number = str((staff - 1) * 7 + voice_number)
        if event.slur_state:
            ET.SubElement(notations, "slur", type=event.slur_state, number=notation_number)

        if event.tuplet_start:
            tuplet_number = (staff - 1) * 7 + voice_number
            tuplet = ET.SubElement(
                notations, "tuplet", type="start", number=str(tuplet_number),
                bracket="yes", placement="above"
            )
            actual = ET.SubElement(tuplet, "tuplet-actual")
            add_text(actual, "tuplet-number", event.tuplet_actual)
            add_text(actual, "tuplet-type", "eighth")
            normal = ET.SubElement(tuplet, "tuplet-normal")
            add_text(normal, "tuplet-number", event.tuplet_normal or 2)
            add_text(normal, "tuplet-type", "eighth")
        if event.tuplet_stop:
            ET.SubElement(
                notations, "tuplet", type="stop",
                number=str((staff - 1) * 7 + voice_number)
            )

        if event.glissando_state:
            gliss = ET.SubElement(
                notations, "glissando", type=event.glissando_state, number=notation_number
            )
            gliss.text = "gliss."
        if event.slide_state:
            slide = ET.SubElement(
                notations, "slide", type=event.slide_state, number=notation_number, line_type="dashed"
            )
            slide.text = "slide"

        if event.ornaments or event.tremolo_marks or event.slide_state:
            ornaments = ET.SubElement(notations, "ornaments")
            for ornament in event.ornaments:
                ET.SubElement(ornaments, ORNAMENT_XML[ornament])
            if event.tremolo_marks:
                tremolo_type = event.tremolo_mode or "single"
                tremolo = ET.SubElement(ornaments, "tremolo", type=tremolo_type)
                tremolo.text = str(event.tremolo_marks)
            if event.slide_state:
                ET.SubElement(ornaments, "wavy-line", type=event.slide_state, number=notation_number)

        if event.technical_marks or event.fingering:
            technical = ET.SubElement(notations, "technical")
            for mark in event.technical_marks:
                tag = TECHNICAL_XML[mark]
                node = ET.SubElement(technical, tag)
                if tag == "other-technical":
                    node.text = mark
                elif tag == "fret":
                    node.text = "12"
                elif tag == "string":
                    node.text = "6"
            if event.fingering:
                add_text(technical, "fingering", event.fingering)

        standard_articulations = []
        other_articulations = []
        for articulation in event.articulations:
            if articulation.startswith("other-articulation:"):
                other_articulations.append(articulation.split(":", 1)[1])
            else:
                standard_articulations.append(articulation)
        if standard_articulations or other_articulations or event.breath_mark:
            articulations = ET.SubElement(notations, "articulations")
            for articulation in standard_articulations:
                tag, attributes = ARTICULATION_XML[articulation]
                ET.SubElement(articulations, tag, attributes)
            for label in other_articulations:
                add_text(articulations, "other-articulation", label)
            if event.breath_mark:
                # MusicXML breath-mark uses a text value, not a SMuFL attribute.
                add_text(articulations, "breath-mark", event.breath_mark)

        if event.fermata:
            # Fermata shape is element text in MusicXML 4.0, not a shape attribute.
            add_text(notations, "fermata", event.fermata).set("type", "upright")
        if event.arpeggiate in ("up", "down"):
            ET.SubElement(notations, "arpeggiate", direction=event.arpeggiate)
        elif event.arpeggiate == "non-arpeggiate":
            ET.SubElement(notations, "non-arpeggiate", type="top")

    # Text palette: lyrics are attached to notes. Chord members do not duplicate them.
    if event.lyric_text and not is_chord_member:
        lyric = ET.SubElement(note, "lyric", number="1")
        add_text(lyric, "syllabic", "single")
        add_text(lyric, "text", event.lyric_text)



def write_musicxml(
    path: Path,
    voices: list[Voice],
    bars: int,
    bpm: int,
    time_signatures: list[tuple[int, int, str | None]],
    bar_lengths: list[int],
    bar_tempos: list[int],
) -> None:
    root = ET.Element("score-partwise", version="4.0")

    work = ET.SubElement(root, "work")
    add_text(work, "work-title", "INHUMAN - The Entire Palette Problem")

    identification = ET.SubElement(root, "identification")
    add_text(identification, "creator", "INHUMAN Random Music Generator").set("type", "composer")
    encoding = ET.SubElement(identification, "encoding")
    add_text(encoding, "software", "INHUMAN Random Music Generator")

    # MusicXML credits approximate MuseScore's title/text-frame content.
    credit = ET.SubElement(root, "credit", page="1")
    add_text(credit, "credit-words", "INHUMAN").set("default-y", "1600")
    subtitle_credit = ET.SubElement(root, "credit", page="1")
    add_text(subtitle_credit, "credit-words", "A random catalogue of notation chaos").set("default-y", "1550")
    symbols_credit = ET.SubElement(root, "credit", page="1")
    symbol_words = ET.SubElement(symbols_credit, "credit-words")
    symbol_words.text = "Master Symbols sample: ♯ ♭ ♮ 𝄪 𝄫 𝄐 𝄑 𝄒 𝄞 𝄢 𝄡"

    part_list = ET.SubElement(root, "part-list")
    group = ET.SubElement(part_list, "part-group", type="start", number="1")
    add_text(group, "group-symbol", "brace")
    add_text(group, "group-barline", "yes")
    score_part = ET.SubElement(part_list, "score-part", id="P1")
    add_text(score_part, "part-name", f"Piano - {len(voices)} independent voices")
    score_instrument = ET.SubElement(score_part, "score-instrument", id="P1-I1")
    add_text(score_instrument, "instrument-name", "Acoustic Grand Piano")
    midi_instrument = ET.SubElement(score_part, "midi-instrument", id="P1-I1")
    add_text(midi_instrument, "midi-channel", 1)
    add_text(midi_instrument, "midi-program", 1)
    ET.SubElement(part_list, "part-group", type="stop", number="1")

    part = ET.SubElement(root, "part", id="P1")

    for bar_index in range(bars):
        measure = ET.SubElement(part, "measure", number=str(bar_index + 1))

        # Breaks & spacers palette: system/page breaks and a deliberately varied
        # measure width. MusicXML has no exact horizontal/vertical-frame object.
        if bar_index and bar_index % 8 == 0:
            ET.SubElement(measure, "print", **{"new-page": "yes"})
        elif bar_index and bar_index % 4 == 0:
            ET.SubElement(measure, "print", **{"new-system": "yes"})

        beats, beat_type, time_symbol = time_signatures[bar_index]
        attributes = ET.SubElement(measure, "attributes")
        if bar_index == 0:
            add_text(attributes, "divisions", DIVISIONS)
        key = ET.SubElement(attributes, "key")
        fifths = (bar_index % 15) - 7
        add_text(key, "fifths", fifths)
        add_text(key, "mode", "minor" if bar_index % 2 else "major")
        time_attrs = {"symbol": time_symbol} if time_symbol else {}
        time = ET.SubElement(attributes, "time", time_attrs)
        add_text(time, "beats", beats)
        add_text(time, "beat-type", beat_type)
        add_text(attributes, "staves", 2)

        clef1 = CLEF_CHOICES[1][bar_index % len(CLEF_CHOICES[1])]
        clef2 = CLEF_CHOICES[2][(bar_index + 1) % len(CLEF_CHOICES[2])]
        for number, clef_choice in ((1, clef1), (2, clef2)):
            clef = ET.SubElement(attributes, "clef", number=str(number))
            add_text(clef, "sign", clef_choice[0])
            add_text(clef, "line", clef_choice[1])

        add_palette_measure_markings(
            measure, bar_index, bar_lengths[bar_index], bars, bar_tempos[bar_index]
        )
        if bar_index % 2 == 0:
            add_fretboard_harmony(measure, bar_index)
        if bar_index % 3 == 0:
            add_figured_bass(measure, bar_index)

        # A left-side repeat and bracketed volta are measure-level palette items.
        # Add each forward repeat only when its matching backward repeat exists.
        if (bar_index == 0 and bars >= 4) or (bar_index == 5 and bars >= 8):
            left = ET.SubElement(measure, "barline", location="left")
            add_text(left, "bar-style", "heavy-light")
            if bar_index == 0:
                ET.SubElement(left, "ending", number="1", type="start")
            ET.SubElement(left, "repeat", direction="forward")

        for voice_index, voice in enumerate(voices):
            if voice_index > 0:
                backup = ET.SubElement(measure, "backup")
                add_text(backup, "duration", bar_lengths[bar_index])

            for event in voice.events_by_bar[bar_index]:
                add_dynamic_direction(measure, event, voice.staff, voice.voice_number)
                if not event.pitches:
                    add_musicxml_note(
                        measure, event, voice.staff, voice.voice_number, False
                    )
                else:
                    for chord_index, pitch_value in enumerate(event.pitches):
                        chord_event = replace(event, pitches=(pitch_value,))
                        add_musicxml_note(
                            measure, chord_event, voice.staff, voice.voice_number,
                            chord_index > 0,
                        )

        # Barlines palette: cycle through the complete standard style family.
        right = ET.SubElement(measure, "barline", location="right")
        style = "light-heavy" if bar_index == bars - 1 else BARLINE_STYLES[bar_index % len(BARLINE_STYLES)]
        add_text(right, "bar-style", style)
        if bars >= 4 and bar_index == 3:
            ET.SubElement(right, "ending", number="1", type="stop")
        if (bar_index == 3 and bars >= 4) or (bar_index == 7 and bars >= 8):
            ET.SubElement(right, "repeat", direction="backward")

    ET.indent(root, space="  ")
    ET.ElementTree(root).write(path, encoding="utf-8", xml_declaration=True)


def write_palette_report(path: Path, voices: list[Voice], time_signatures: list[tuple[int, int, str | None]], bars: int) -> None:
    all_events = [event for voice in voices for bar in voice.events_by_bar for event in bar]
    lines = [
        "INHUMAN MuseScore palette coverage report",
        "=========================================",
        f"Generated bars: {bars}",
        f"Independent voices: {len(voices)}",
        f"Distinct time signatures: {len(set((n, d, s) for n, d, s in time_signatures))}",
        "",
        "The score samples every category below using MusicXML equivalents or labelled approximations:",
    ]
    for category, items in PALETTE_CATEGORIES.items():
        lines.append(f"- {category}: " + ", ".join(items))
    lines.extend([
        "",
        "Important limitations:",
        "- The Symbols section is a font-dependent collection of display-only glyphs. The score includes a curated Unicode/music-glyph sample, not every glyph in every installed music font.",
        "- MuseScore's More sections, extra palettes, custom palettes, custom workspaces, and installed font collections can differ between computers. There is no single immutable complete palette inventory.",
        "- The generator covers the documented preset palette families and representative functional elements. It does not claim byte-for-byte coverage of each individual preset tile or each hidden More item.",
        "- MusicXML has no exact native equivalent for every MuseScore-specific layout object (notably free-positioned frames/spacers, custom palette layout, and some specialised palette symbols). Those are approximated with credits, breaks, text, or standard notation where possible.",
        "- MIDI represents sound and timing, not most visual notation. Some score items therefore have no MIDI playback effect.",
        "",
        "Research references:",
        "- MuseScore Studio handbook, palettes: https://handbook.musescore.org/basics/using-the-palettes",
        "- MuseScore palette customization: https://handbook.musescore.org/customization/palettes",
        "- MuseScore Master Palette Symbols: https://handbook.musescore.org/notation/expressive-markings/other-symbols",
        "- MusicXML 4.0 reference: https://www.w3.org/2021/06/musicxml40/musicxml-reference/",
        "",
        f"Articulation choices present: {len(set(a for e in all_events for a in e.articulations))}/{len(ARTICULATION_CHOICES)}",
        f"Ornament choices present: {len(set(o for e in all_events for o in e.ornaments))}/{len(ORNAMENT_CHOICES)}",
        f"Notehead choices present: {len(set(e.notehead for e in all_events if e.notehead))}/{len(NOTEHEAD_CHOICES)}",
        f"Accidental choices present: {len(set(e.accidental_mark for e in all_events if e.accidental_mark))}/{len(ACCIDENTAL_CHOICES)}",
        f"Dynamics present: {len(set(e.dynamic for e in all_events if e.dynamic))}/{len(DYNAMIC_CHOICES)}",
        f"Fermata shapes present: {len(set(e.fermata for e in all_events if e.fermata))}/{len(FERMATA_CHOICES)}",
        f"Breath-mark types present: {len(set(e.breath_mark for e in all_events if e.breath_mark))}/{len(BREATH_CHOICES)}",
        f"Technical markings present: {len(set(mark for e in all_events for mark in e.technical_marks))}/{len(TECHNICAL_CHOICES)}",
        f"Beam-hook forms in score: {len(set(value for e in all_events for _level, value in e.beam_values))}/{len(BEAM_VALUE_CHOICES)}",
        f"Feathered-beam fan forms: {len(set(value for e in all_events for _level, value in e.beam_fans))}/{len(BEAM_FAN_CHOICES)}",
        f"Notes with lyrics/text syllables: {sum(1 for e in all_events if e.lyric_text)}",
        f"Events with slides/glissandi: {sum(1 for e in all_events if e.slide_state or e.glissando_state)}",
        f"Events with tremolos: {sum(1 for e in all_events if e.tremolo_marks)}",
    ])
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")


def encode_variable_length(value: int) -> bytes:
    """Encode a non-negative MIDI variable-length quantity."""
    if value < 0:
        raise ValueError("MIDI delta time cannot be negative")
    buffer = value & 0x7F
    value >>= 7
    while value:
        buffer <<= 8
        buffer |= (value & 0x7F) | 0x80
        value >>= 7
    output = bytearray()
    while True:
        output.append(buffer & 0xFF)
        if buffer & 0x80:
            buffer >>= 8
        else:
            break
    return bytes(output)


def make_midi_track(events: list[tuple[int, int, bytes]], end_tick: int) -> bytes:
    """events are (absolute_tick, priority, raw_message)."""
    events.sort(key=lambda item: (item[0], item[1]))
    track = bytearray()
    previous_tick = 0

    for tick, _priority, message in events:
        if tick < previous_tick:
            raise ValueError("MIDI events are not chronological")
        track.extend(encode_variable_length(tick - previous_tick))
        track.extend(message)
        previous_tick = tick

    track.extend(encode_variable_length(max(0, end_tick - previous_tick)))
    track.extend(b"\xFF\x2F\x00")
    return b"MTrk" + struct.pack(">I", len(track)) + track


def midi_performance(event: Event) -> tuple[int, int]:
    """Return (velocity, duration) after basic articulation interpretation."""
    velocity = event.velocity
    duration_ratio = 1.0

    for articulation in event.articulations:
        velocity += ARTICULATION_VELOCITY.get(articulation, 0)
        duration_ratio = min(
            duration_ratio,
            ARTICULATION_LENGTH.get(articulation, 1.0),
        )

    velocity = max(1, min(127, velocity))
    duration = max(1, round(event.length * duration_ratio))
    return velocity, duration


def write_midi(
    path: Path,
    voices: list[Voice],
    bars: int,
    bpm: int,
    bar_lengths: list[int],
    time_signatures: list[tuple[int, int, str | None]],
    bar_tempos: list[int],
) -> None:
    tracks: list[bytes] = []
    bar_offsets: list[int] = []
    cursor = 0
    for length in bar_lengths:
        bar_offsets.append(cursor)
        cursor += length
    end_tick = cursor

    conductor_name = b"INHUMAN Conductor"
    conductor_events = [
        (0, 0, b"\xFF\x03" + bytes([len(conductor_name)]) + conductor_name),
    ]
    for bar_index, offset in enumerate(bar_offsets):
        tempo = bar_tempos[bar_index]
        conductor_events.append((offset, 2, b"\xFF\x51\x03" + int(60_000_000 / tempo).to_bytes(3, "big")))
        beats, beat_type, _symbol = time_signatures[bar_index]
        denominator_power = int(round(beat_type.bit_length() - 1))
        conductor_events.append((offset, 3, bytes([0xFF, 0x58, 4, beats, denominator_power, 24, 8])))
    tracks.append(make_midi_track(conductor_events, end_tick))

    for voice in voices:
        channel = voice.midi_channel
        track_name = f"Staff {voice.staff} Voice {voice.voice_number}".encode("ascii")
        events: list[tuple[int, int, bytes]] = [
            (0, -2, b"\xFF\x03" + bytes([len(track_name)]) + track_name),
            (0, -1, bytes([0xC0 | channel, 0])),
        ]

        for bar_index, bar_events in enumerate(voice.events_by_bar):
            bar_offset = bar_offsets[bar_index]
            for event in bar_events:
                if not event.pitches:
                    continue
                start_tick = bar_offset + event.start
                velocity, sounding_length = midi_performance(event)
                stop_tick = start_tick + sounding_length
                for pitch in event.pitches:
                    events.append((start_tick, 1, bytes([0x90 | channel, pitch, velocity])))
                    events.append((stop_tick, 0, bytes([0x80 | channel, pitch, 0])))

        tracks.append(make_midi_track(events, end_tick))

    header = b"MThd" + struct.pack(">IHHH", 6, 1, len(tracks), MIDI_PPQ)
    path.write_bytes(header + b"".join(tracks))


def parse_args() -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Generate an intentionally unplayable randomized piano score, MIDI, and palette coverage report."
    )
    parser.add_argument("--bars", type=int, default=16,
                        help="number of bars; default 16 gives full structural palette coverage")
    parser.add_argument("--voices-per-staff", type=int, default=4,
                        help="independent voices on each piano staff, 1-7 (default: 4)")
    parser.add_argument("--max-chord", type=int, default=12,
                        help="maximum notes in a chord, 1-40 (default: 12)")
    parser.add_argument("--bpm", type=int, default=180,
                        help="quarter-note tempo (default: 180)")
    parser.add_argument("--rest-chance", type=float, default=0.03,
                        help="probability of a rest event, 0-0.9 (default: 0.03)")
    parser.add_argument("--tuplet-chance", type=float, default=0.16,
                        help="chance of additional tuplets, 0-1 (default: 0.16)")
    parser.add_argument("--articulation-chance", type=float, default=0.55,
                        help="chance of an event receiving articulations (default: 0.55)")
    parser.add_argument("--ornament-chance", type=float, default=0.07,
                        help="chance of an event receiving an ornament (default: 0.07)")
    parser.add_argument("--dynamics-chance", type=float, default=0.13,
                        help="chance of an event receiving a dynamic marking (default: 0.13)")
    parser.add_argument("--seed", type=int, default=None,
                        help="optional random seed for reproducible output")
    parser.add_argument("--fixed-bpm", action="store_true",
                        help=argparse.SUPPRESS)
    parser.add_argument("--output", default="INHUMAN",
                        help="output file prefix (default: INHUMAN)")
    args = parser.parse_args()

    if not 1 <= args.bars <= 256:
        parser.error("--bars must be between 1 and 256")
    if not 1 <= args.voices_per_staff <= 7:
        parser.error("--voices-per-staff must be between 1 and 7")
    if not 1 <= args.max_chord <= 40:
        parser.error("--max-chord must be between 1 and 40")
    if not 20 <= args.bpm <= 400:
        parser.error("--bpm must be between 20 and 400")
    for name in ("rest_chance", "tuplet_chance", "articulation_chance",
                 "ornament_chance", "dynamics_chance"):
        if not 0 <= getattr(args, name) <= 1:
            parser.error(f"--{name.replace('_', '-')} must be between 0 and 1")
    return args


def generate_from_args(args: argparse.Namespace) -> None:
    rng = random.Random(args.seed)

    # Shuffle the complete meter list before cycling through it. One bar's
    # internal duration matches its displayed meter exactly.
    meter_order = list(TIME_SIGNATURES)
    rng.shuffle(meter_order)
    time_signatures = [meter_order[i % len(meter_order)] for i in range(args.bars)]
    bar_lengths = [
        UNITS_PER_QUARTER * beats * 4 // beat_type
        for beats, beat_type, _symbol in time_signatures
    ]
    if args.fixed_bpm:
        bar_tempos = [args.bpm for _ in range(args.bars)]
    else:
        bar_tempos = [max(20, min(400, args.bpm + rng.randint(-args.bpm // 3, args.bpm // 3)))
                      for _ in range(args.bars)]

    # Skip MIDI channel 10 (index 9), reserved for percussion.
    available_channels = [channel for channel in range(16) if channel != 9]
    total_voices = args.voices_per_staff * 2
    if total_voices > len(available_channels):
        raise ValueError("Too many voices for available MIDI channels")

    voices: list[Voice] = []
    channel_iter = iter(available_channels)
    for staff in (1, 2):
        low_pitch, high_pitch = (48, 108) if staff == 1 else (21, 81)
        for voice_number in range(1, args.voices_per_staff + 1):
            bars_of_events = make_voice_events(
                rng=rng,
                bars=args.bars,
                bar_lengths=bar_lengths,
                low_pitch=low_pitch,
                high_pitch=high_pitch,
                max_chord=args.max_chord,
                rest_chance=args.rest_chance,
                tuplet_chance=args.tuplet_chance,
                articulation_chance=args.articulation_chance,
                ornament_chance=args.ornament_chance,
                dynamics_chance=args.dynamics_chance,
            )
            voices.append(Voice(
                staff=staff,
                voice_number=voice_number,
                midi_channel=next(channel_iter),
                events_by_bar=bars_of_events,
            ))

    voices = ensure_notation_coverage(voices)

    prefix = Path(args.output)
    if prefix.parent != Path("."):
        prefix.parent.mkdir(parents=True, exist_ok=True)
    musicxml_path = Path(str(prefix) + ".musicxml")
    midi_path = Path(str(prefix) + ".mid")
    report_path = Path(str(prefix) + "_palette_coverage.txt")

    write_musicxml(
        musicxml_path, voices, args.bars, args.bpm,
        time_signatures, bar_lengths, bar_tempos,
    )
    write_midi(
        midi_path, voices, args.bars, args.bpm,
        bar_lengths, time_signatures, bar_tempos,
    )
    write_palette_report(report_path, voices, time_signatures, args.bars)

    all_events = [
        event for voice in voices for bar in voice.events_by_bar for event in bar
    ]
    event_count = len(all_events)
    note_count = sum(len(event.pitches) for event in all_events)
    tuplet_sizes = Counter(
        event.tuplet_actual for event in all_events if event.tuplet_start
    )
    articulation_counts = Counter(
        articulation for event in all_events for articulation in event.articulations
    )
    ornament_counts = Counter(
        ornament for event in all_events for ornament in event.ornaments
    )
    dynamic_counts = Counter(event.dynamic for event in all_events if event.dynamic)
    notehead_counts = Counter(event.notehead for event in all_events if event.notehead)
    technical_counts = Counter(mark for event in all_events for mark in event.technical_marks)

    print("Generated randomized impossible piano piece with broad MuseScore palette coverage:")
    print(f"  Bars:                {args.bars}")
    print(f"  Independent lines:   {total_voices}")
    print(f"  Musical events:      {event_count:,}")
    print(f"  Noteheads in chords: {note_count:,}")
    print(f"  Tuplet groups:       {sum(tuplet_sizes.values()):,}")
    print(f"  Tuplet sizes:        {dict(sorted(tuplet_sizes.items()))}")
    print(f"  Articulation types:  {len(articulation_counts)}/{len(ARTICULATION_CHOICES)}")
    print(f"  Ornament types:      {len(ornament_counts)}/{len(ORNAMENT_CHOICES)}")
    print(f"  Notehead types:      {len(notehead_counts)}/{len(NOTEHEAD_CHOICES)}")
    print(f"  Technical marks:     {len(technical_counts)}/{len(TECHNICAL_CHOICES)}")
    print(f"  Dynamics:            {len(dynamic_counts)}/{len(DYNAMIC_CHOICES)}")
    print(f"  Time signatures:     {len(set(time_signatures))}/{len(TIME_SIGNATURES)}")
    print(f"  Tempo range:         {min(bar_tempos)}-{max(bar_tempos)} BPM")
    print(f"  MusicXML:            {musicxml_path.resolve()}")
    print(f"  MIDI:                {midi_path.resolve()}")
    print(f"  Palette report:      {report_path.resolve()}")
    print("Open the .musicxml file in MuseScore to inspect the notation.")
    print("The MIDI carries notes, tempo, meter, dynamics, and basic articulation timing.")
    print("See the coverage report for explicit limitations of font glyphs and layout objects.")


def parse_size_bytes(raw: str) -> int:
    """Parse a size such as '25 MB'. A bare number is interpreted as MiB."""
    match = re.fullmatch(r"\s*(\d+(?:\.\d+)?)\s*([a-zA-Z]*)\s*", raw)
    if not match:
        raise ValueError("Enter a size such as 25 MB, 750 KB, or 1 GB.")

    amount = float(match.group(1))
    unit = (match.group(2) or "MB").upper()
    multipliers = {
        "B": 1,
        "BYTE": 1,
        "BYTES": 1,
        "K": 1000,
        "KB": 1000,
        "M": 1000 ** 2,
        "MB": 1000 ** 2,
        "G": 1000 ** 3,
        "GB": 1000 ** 3,
        "KIB": 1024,
        "MIB": 1024 ** 2,
        "GIB": 1024 ** 3,
    }
    if unit not in multipliers:
        raise ValueError("Units supported: B, KB, MB, and GB (also KiB, MiB, GiB).")
    if amount <= 0:
        raise ValueError("The target size must be greater than zero.")
    return max(1, int(amount * multipliers[unit]))


def format_bytes(size: int) -> str:
    value = float(size)
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if value < 1000 or unit == "TB":
            return f"{value:,.2f} {unit}" if unit != "B" else f"{size:,} B"
        value /= 1000
    return f"{size:,} B"


def find_musescore_executable() -> str | None:
    """Find MuseScore's command-line executable on macOS, Windows, or Linux."""
    for command in ("mscore", "musescore", "MuseScore4", "MuseScore4.exe"):
        found = shutil.which(command)
        if found:
            return found

    home = Path.home()
    candidates = [
        Path("/Applications/MuseScore 4.app/Contents/MacOS/mscore"),
        Path("/Applications/MuseScore Studio 4.app/Contents/MacOS/mscore"),
        Path("/Applications/MuseScore Studio.app/Contents/MacOS/mscore"),
        home / "Applications/MuseScore 4.app/Contents/MacOS/mscore",
        home / "Applications/MuseScore Studio 4.app/Contents/MacOS/mscore",
        Path("/Applications/MuseScore 4.app/Contents/MacOS/MuseScore4"),
        home / "Applications/MuseScore 4.app/Contents/MacOS/MuseScore4",
    ]

    program_files = os.environ.get("ProgramFiles", r"C:\Program Files")
    candidates.extend([
        Path(program_files) / "MuseScore 4/bin/MuseScore4.exe",
        Path(program_files) / "MuseScore 4/bin/mscore.exe",
    ])
    for candidate in candidates:
        if candidate.is_file():
            return str(candidate)

    # Also cover renamed MuseScore app bundles in the usual macOS app folders.
    if sys.platform == "darwin":
        for apps_folder in (Path("/Applications"), home / "Applications"):
            if apps_folder.is_dir():
                for app_binary in apps_folder.glob("MuseScore*.app/Contents/MacOS/*"):
                    if app_binary.is_file() and app_binary.name in ("mscore", "MuseScore4"):
                        return str(app_binary)

    # Spotlight can find renamed or non-default MuseScore app locations on macOS.
    if sys.platform == "darwin" and shutil.which("mdfind"):
        try:
            result = subprocess.run(
                ["mdfind", "kMDItemFSName == 'MuseScore 4.app'"],
                capture_output=True, text=True, timeout=10, check=False,
            )
            for app_path in result.stdout.splitlines():
                for binary_name in ("mscore", "MuseScore4"):
                    candidate = Path(app_path) / "Contents" / "MacOS" / binary_name
                    if candidate.is_file():
                        return str(candidate)
        except (OSError, subprocess.SubprocessError):
            pass
    return None


def convert_musicxml_to_mscz(
    musescore_executable: str,
    musicxml_path: Path,
    mscz_path: Path,
) -> int:
    """Use MuseScore itself to create and validate a native compressed score."""
    # -o/--export-to switches MuseScore into converter mode (no GUI), so the
    # MIDI/synthesizer flags are unnecessary for MusicXML-to-MSCZ conversion.
    # Some MuseScore4 launchers reject the legacy short -s and -m options.
    command = [musescore_executable, "-o", str(mscz_path), str(musicxml_path)]
    environment = os.environ.copy()
    environment.setdefault("SKIP_LIBJACK", "1")
    if sys.platform.startswith("linux") and not environment.get("DISPLAY"):
        environment.setdefault("QT_QPA_PLATFORM", "offscreen")

    try:
        result = subprocess.run(
            command,
            capture_output=True,
            text=True,
            timeout=300,
            env=environment,
            check=False,
        )
    except subprocess.TimeoutExpired as exc:
        raise RuntimeError("MuseScore took longer than 5 minutes to export this trial.") from exc
    except OSError as exc:
        raise RuntimeError(f"Could not start MuseScore: {exc}") from exc

    captured_output = "\n".join(
        part.strip() for part in (result.stdout, result.stderr) if part and part.strip()
    )
    details = captured_output or "MuseScore returned no text on stdout or stderr."
    if not mscz_path.is_file() or mscz_path.stat().st_size == 0:
        if result.returncode != 0:
            raise RuntimeError(
                f"MuseScore export failed (exit code {result.returncode}) and did not create an .mscz file.\n"
                f"{details[-2500:]}"
            )
        raise RuntimeError("MuseScore did not create the requested .mscz file. " + details[-1500:])

    # MSCZ is MuseScore's ZIP-compressed native score format. Check that it is
    # genuinely a readable archive containing the editable .mscx score. A few
    # MuseScore builds can return a nonzero exit status after writing the file,
    # so the file itself is validated before treating the export as failed.
    try:
        with zipfile.ZipFile(mscz_path, "r") as archive:
            bad_member = archive.testzip()
            has_mscx = any(name.lower().endswith(".mscx") for name in archive.namelist())
            if bad_member is not None or not has_mscx:
                raise RuntimeError("MuseScore produced an invalid MSCZ archive (missing or damaged MSCX score).")
    except zipfile.BadZipFile as exc:
        raise RuntimeError("MuseScore output is not a valid compressed .mscz archive.") from exc

    if result.returncode != 0:
        print(
            f"[Note: MuseScore returned exit code {result.returncode}, but the exported MSCZ passed validation.]",
            flush=True,
        )
    return mscz_path.stat().st_size


def next_output_path() -> Path:
    """Return an unused MSCZ path, reserving matching XML/MIDI/report names too."""
    def bundle_exists(stem: str) -> bool:
        return any((
            Path(stem + ".mscz").exists(),
            Path(stem + ".musicxml").exists(),
            Path(stem + ".mid").exists(),
            Path(stem + "_palette_coverage.txt").exists(),
        ))

    base_stem = "INHUMAN_size_match"
    if not bundle_exists(base_stem):
        return Path(base_stem + ".mscz")
    index = 2
    while True:
        candidate_stem = f"{base_stem}_{index}"
        if not bundle_exists(candidate_stem):
            return Path(candidate_stem + ".mscz")
        index += 1


def score_musicxml_difficulty(musicxml_path: Path) -> tuple[float, dict[str, int]]:
    """Estimate performance difficulty from the notation actually generated.

    This is a transparent heuristic, not an objective measure of human skill.
    It rewards dense note writing, chord density, fast values, tuplets, and
    expressive/technical notation rather than file size by itself.
    """
    root = ET.parse(musicxml_path).getroot()
    notes = root.findall(".//note")
    pitched = [note for note in notes if note.find("pitch") is not None]
    events = [note for note in notes if note.find("chord") is None]
    chord_tones = sum(1 for note in pitched if note.find("chord") is not None)
    tuplet_notes = sum(1 for note in pitched if note.find("time-modification") is not None)
    short_notes = sum(
        1 for note in pitched
        if (note.findtext("type") or "") in {"128th", "64th", "32nd"}
    )
    articulation_marks = len(root.findall(".//articulations/*"))
    ornament_marks = len(root.findall(".//ornaments/*"))
    technical_marks = len(root.findall(".//technical/*"))
    accidental_marks = len(root.findall(".//accidental"))
    grace_notes = sum(1 for note in notes if note.find("grace") is not None)
    voices = {
        (note.findtext("staff") or "1", note.findtext("voice") or "1")
        for note in notes
    }
    pitches = []
    for note in pitched:
        pitch = note.find("pitch")
        if pitch is None:
            continue
        step = pitch.findtext("step") or "C"
        octave = int(pitch.findtext("octave") or 4)
        alter = int(pitch.findtext("alter") or 0)
        semitones = {"C": 0, "D": 2, "E": 4, "F": 5, "G": 7, "A": 9, "B": 11}
        pitches.append((octave + 1) * 12 + semitones[step] + alter)
    pitch_span = max(pitches) - min(pitches) if pitches else 0
    dynamic_marks = len(root.findall(".//direction-type/dynamics/*"))
    rests = sum(1 for note in notes if note.find("rest") is not None)

    metrics = {
        "pitched_notes": len(pitched),
        "musical_events": len(events),
        "extra_chord_tones": chord_tones,
        "tuplet_notes": tuplet_notes,
        "short_notes": short_notes,
        "articulations": articulation_marks,
        "ornaments": ornament_marks,
        "technical_marks": technical_marks,
        "accidentals": accidental_marks,
        "grace_notes": grace_notes,
        "independent_voices": len(voices),
        "dynamic_marks": dynamic_marks,
        "rests": rests,
        "pitch_span_semitones": pitch_span,
    }
    score = (
        len(pitched) * 1.0
        + chord_tones * 1.5
        + tuplet_notes * 1.4
        + short_notes * 0.8
        + articulation_marks * 0.55
        + ornament_marks * 1.25
        + technical_marks * 1.5
        + accidental_marks * 0.75
        + grace_notes * 1.6
        + dynamic_marks * 0.35
        + len(voices) * 40
        + pitch_span * 0.08
    )
    return score, metrics


def run_size_target_mode() -> None:
    print("INHUMAN | target-size / difficulty-optimization mode")
    print("Enter the maximum size for the final MuseScore .mscz file.")
    print("Examples: 25 MB, 750 KB, 1 GB. A bare number means MB.")
    while True:
        try:
            target_bytes = parse_size_bytes(input("Maximum .mscz size: "))
            break
        except ValueError as exc:
            print(f"Invalid size: {exc}")

    musescore = find_musescore_executable()
    if not musescore:
        print("\nI couldn't find MuseScore's command-line executable.")
        print("Install MuseScore 4, or add its command-line executable to PATH.")
        print("On macOS it is commonly inside /Applications/MuseScore 4.app/Contents/MacOS/.")
        print("No output was generated.")
        return

    print(f"MuseScore executable: {musescore}", flush=True)

    # Keep the user's chosen musical settings fixed. The optimizer searches
    # independent random seeds and bar counts, then ranks candidates by a
    # notation-based difficulty heuristic instead of simply choosing the
    # largest compressed file.
    output_path = next_output_path().resolve()
    script_path = Path(__file__).resolve()
    max_bars = 256
    seed_count = 3
    best_candidate: tuple[float, int, int, int, Path, Path, Path, Path, dict[str, int]] | None = None
    trial_number = 0
    failed_exports: set[tuple[int, int]] = set()

    def evaluate(bars: int, seed: int, temp_dir: Path) -> int | None:
        nonlocal best_candidate, trial_number
        bars = max(1, min(max_bars, int(bars)))
        failure_key = (seed, bars)
        if failure_key in failed_exports:
            print(
                f"  Candidate already failed for this seed at {bars} bars; skipping repeat.",
                flush=True,
            )
            return None
        trial_number += 1
        prefix = temp_dir / f"trial_{trial_number:03d}_{bars:03d}"
        command = [
            sys.executable, str(script_path),
            "--bars", str(bars),
            "--seed", str(seed),
            "--voices-per-staff", "1",
            "--max-chord", "3",
            "--bpm", "120",
            "--rest-chance", "0.03",
            "--tuplet-chance", "0.16",
            "--articulation-chance", "1",
            "--ornament-chance", "0.1",
            "--dynamics-chance", "0.5",
            "--fixed-bpm",
            "--output", str(prefix),
        ]
        print(f"  Candidate {trial_number:>2}: seed {seed}, {bars:>3} bars...", end=" ", flush=True)
        generated = subprocess.run(
            command,
            capture_output=True,
            text=True,
            timeout=300,
            check=False,
        )
        if generated.returncode != 0:
            detail = (generated.stderr or generated.stdout or "No error text was returned.").strip()
            raise RuntimeError(f"Score generation failed for {bars} bars.\n{detail[-2500:]}")

        musicxml_path = Path(str(prefix) + ".musicxml")
        midi_path = Path(str(prefix) + ".mid")
        report_path = Path(str(prefix) + "_palette_coverage.txt")
        mscz_path = Path(str(prefix) + ".mscz")
        size = None
        last_export_error = None
        for attempt in range(1, 4):
            try:
                mscz_path.unlink(missing_ok=True)
                size = convert_musicxml_to_mscz(musescore, musicxml_path, mscz_path)
                break
            except RuntimeError as exc:
                last_export_error = exc
                # An option-parser error is deterministic and applies to every
                # candidate. Abort immediately rather than repeating the same
                # broken command dozens of times.
                if "unknown option" in str(exc).casefold():
                    raise RuntimeError(
                        "MuseScore rejected the export command-line options. "
                        "The optimizer stopped immediately instead of retrying "
                        f"every candidate. Original error: {exc}"
                    ) from exc
                if attempt < 3:
                    print(f"EXPORT RETRY {attempt}/2... ", end="", flush=True)
                    # A short pause helps avoid immediately relaunching MuseScore
                    # while macOS is still cleaning up the previous CLI process.
                    time.sleep(1.0)
        if size is None:
            failed_exports.add(failure_key)
            print(f"EXPORT FAILED after 3 attempts: {last_export_error}", flush=True)
            return None

        difficulty, metrics = score_musicxml_difficulty(musicxml_path)
        print(f"{format_bytes(size)} | difficulty score {difficulty:,.1f}")

        if size <= target_bytes:
            candidate = (
                difficulty, size, bars, seed, mscz_path,
                musicxml_path, midi_path, report_path, metrics,
            )
            if best_candidate is None or (difficulty, size) > (best_candidate[0], best_candidate[1]):
                best_candidate = candidate
        else:
            print(f"  Over the size limit ({format_bytes(target_bytes)}); trying fewer bars.")
        return size

    try:
        with tempfile.TemporaryDirectory(prefix="inhuman_difficulty_search_") as work_dir:
            temp_dir = Path(work_dir)
            for seed_index in range(seed_count):
                seed = secrets.randbits(64)
                print(f"\nSearching candidate family {seed_index + 1}/{seed_count}...")

                # Failed exports are unknown results, not evidence that the file
                # would exceed the size cap. Probe a spread of bar counts so a
                # single bad import at (say) 3 or 48 bars cannot force the search
                # down to a tiny score. Include a size-based estimate as well.
                one_bar_size = evaluate(1, seed, temp_dir)
                if one_bar_size is None:
                    print("  Initial one-bar export failed; continuing the scan.")
                elif one_bar_size > target_bytes:
                    print(
                        f"  Even the one-bar project ({format_bytes(one_bar_size)}) "
                        "exceeds the requested size limit."
                    )
                    continue

                estimated_bars = 2
                if one_bar_size and one_bar_size < target_bytes:
                    estimated_bars = max(
                        2,
                        min(max_bars, round(target_bytes / one_bar_size * 0.82)),
                    )

                probe_bars = {
                    1, 2, 3, 4, 5, 8, 16, 32, 64, 96, 128,
                    160, 192, 224, 256, estimated_bars,
                }
                ordered_probes = sorted(
                    bars for bars in probe_bars if 1 <= bars <= max_bars
                )
                successful_fit_bars: list[int] = []
                successful_oversize_bars: list[int] = []
                measured_sizes: dict[int, int] = {}

                # Avoid regenerating the one-bar candidate if it already worked.
                if one_bar_size is not None:
                    measured_sizes[1] = one_bar_size
                    if one_bar_size <= target_bytes:
                        successful_fit_bars.append(1)
                    else:
                        successful_oversize_bars.append(1)

                for candidate_bars in ordered_probes:
                    if candidate_bars == 1 and one_bar_size is not None:
                        continue
                    size = evaluate(candidate_bars, seed, temp_dir)
                    if size is None:
                        continue
                    measured_sizes[candidate_bars] = size
                    if size <= target_bytes:
                        successful_fit_bars.append(candidate_bars)
                    else:
                        successful_oversize_bars.append(candidate_bars)
                        print(
                            f"  Confirmed size ceiling at {candidate_bars} bars; "
                            "refining below it."
                        )
                        # The score is built by appending measures, so its
                        # compressed project size should grow with bar count.
                        # Stop after the first *successful* over-limit export;
                        # unlike an export error, this is a real measured bound.
                        break

                # Refine only between measured, successful candidates. Failed
                # imports never become artificial size boundaries.
                if successful_fit_bars and successful_oversize_bars:
                    low = max(successful_fit_bars)
                    high = min(
                        bars for bars in successful_oversize_bars if bars > low
                    ) if any(bars > low for bars in successful_oversize_bars) else None
                    refinement_steps = 8
                    for _ in range(refinement_steps):
                        if high is None or high - low <= 1:
                            break
                        # Pick the untested bar count nearest the interval's
                        # midpoint. A failed count is cached by evaluate(), so
                        # refinement moves to another value instead of retrying
                        # the same failing import over and over.
                        untested = [
                            bars for bars in range(low + 1, high)
                            if bars not in measured_sizes and (seed, bars) not in failed_exports
                        ]
                        if not untested:
                            break
                        middle = min(untested, key=lambda bars: abs(bars - (low + high) / 2))
                        middle_size = evaluate(middle, seed, temp_dir)
                        if middle_size is None:
                            continue
                        measured_sizes[middle] = middle_size
                        if middle_size <= target_bytes:
                            successful_fit_bars.append(middle)
                            low = max(low, middle)
                        else:
                            successful_oversize_bars.append(middle)
                            high = min(high, middle)

                if successful_fit_bars:
                    best_fit = max(successful_fit_bars)
                    print(
                        f"  Largest successfully tested fitting candidate for this seed: "
                        f"{best_fit} bars."
                    )
                else:
                    print("  No fitting candidate exported successfully for this seed.")

            if best_candidate is None:
                print("\nNo candidate fit below the requested maximum; no file was saved.")
                return

            (
                difficulty, size, bars, seed, best_path, best_musicxml,
                best_midi, best_report, metrics,
            ) = best_candidate
            output_musicxml = output_path.with_suffix(".musicxml")
            output_midi = output_path.with_suffix(".mid")
            output_report = output_path.with_name(output_path.stem + "_palette_coverage.txt")
            shutil.copy2(best_path, output_path)
            shutil.copy2(best_musicxml, output_musicxml)
            shutil.copy2(best_midi, output_midi)
            shutil.copy2(best_report, output_report)
            print("\nFinished. Highest-scoring candidate found:")
            print(f"  Target maximum:  {format_bytes(target_bytes)}")
            print(f"  Actual file:     {format_bytes(size)}")
            print(f"  Bars:            {bars}")
            print(f"  Difficulty:     {difficulty:,.1f} (heuristic score)")
            print(f"  Random seed:     {seed}")
            print(f"  Pitched notes:   {metrics['pitched_notes']:,}")
            print(f"  Tuplet notes:    {metrics['tuplet_notes']:,}")
            print(f"  Short notes:     {metrics['short_notes']:,}")
            print(f"  Articulations:   {metrics['articulations']:,}")
            print(f"  Ornaments:       {metrics['ornaments']:,}")
            print(f"  Technical marks: {metrics['technical_marks']:,}")
            print(f"  MSCZ:            {output_path}")
            print(f"  MusicXML:        {output_musicxml}")
            print(f"  MIDI:            {output_midi}")
            print(f"  Palette report:  {output_report}")
            print("  Output:          .mscz + .musicxml + .mid + palette report")
            print(f"  Search:          {seed_count} independent random-seed families; adaptive bar-count search")
            print("  Note: this is the hardest candidate found in the search, not a proof of the globally hardest possible score.")
    except (RuntimeError, OSError, subprocess.SubprocessError, ET.ParseError) as exc:
        print(f"\nDifficulty-optimized generation failed: {exc}")
        print("No final file was saved.")


def main() -> None:
    if len(sys.argv) == 1:
        run_size_target_mode()
    else:
        generate_from_args(parse_args())


if __name__ == "__main__":
    main()
