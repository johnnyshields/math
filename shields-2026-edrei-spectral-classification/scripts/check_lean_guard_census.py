r"""Verification harness, not a paper section: the axiom-footprint guards of `lean/`.

`lean/README.md`'s "Verification" section states, in prose, how many `#print axioms`
guards the development carries, how they split between `EdreiClass/AxiomCheck.lean` and
the individual modules, which module heads the per-module list, and which results are
proved without `Classical.choice`.  Those are hand-typed numbers describing a tree that
grows, and nothing in `lake build` compares the two: a guard added or deleted leaves the
paragraph quietly wrong.  This script closes that gap.  It reads the module sources, derives
every number the paragraph asserts, and fails if the text and the tree disagree.

It needs no Lean toolchain and no build: `#print axioms` guards are pinned with
`#guard_msgs`, so each one carries its expected output as a preceding doc comment, and the
footprint of every guarded result is therefore readable from the source text.  What the
build checks is that those pins are TRUE; what this script checks is that the README's
census of them is ACCURATE.  The two are independent, and only the second one drifts.

Five properties are asserted, in order.

(1) THE MODULE SET IS THE ONE THE LIBRARY ACTUALLY BUILDS.  A `lean_lib` globbing
    `.andSubmodules` compiles every file under its directory whether or not the root
    `EdreiClass.lean` imports it, so a flat listing of the directory is not the library and
    a file missing from the re-export still builds.  The census is therefore taken over the
    transitive closure of imports from the root, and both directions are checked: a `.lean`
    on disk that nothing reaches is a gap the glob hides, and an import naming a file that
    does not exist is a broken tree.

(2) EVERY GUARD IS WELL FORMED.  A `#print axioms` line pins nothing unless a
    `#guard_msgs in` precedes it and an `info:` doc comment states the expected footprint;
    without those the command prints to the build log and passes whatever it prints.  Each
    guard is matched to its block, which also yields the fully qualified name of the result
    and its expected axiom list.  The doc comments wrap across lines, so the block is
    joined rather than read one line at a time.

(3) NO GUARD ADMITS AN AXIOM OUTSIDE THE DECLARED ALPHABET.  Every pinned footprint is
    either Mathlib's ambient `[propext, Classical.choice, Quot.sound]` or the shorter
    `[propext, Quot.sound]` of a proof needing no choice.  `sorryAx` in particular occurs
    nowhere, and the tree declares no `axiom` and calls no `native_decide` of its own --
    each of which would let a guard pass while the result rested on something unproved.

(4) THE CHOICE-FREE RESULTS ARE EXACTLY THE ONES THE README NAMES.  This is the one
    substantive claim in the paragraph, and it is the one a later proof edit is most likely
    to falsify without anyone noticing: a rewrite that reaches for `Classical.choice` moves
    a result off the list, and the `#guard_msgs` mismatch says only that one file changed.

(5) THE README'S NUMBERS EQUAL THE MEASURED ONES.  Totals, the split, the module count,
    and the head of the per-module list, each parsed back out of the README's own prose so
    that the text is the thing under test rather than a copy of it.

Failures under (5) are expected whenever guards are added, and are not defects in the tree:
the message names the measured value against the stated one, and updating the sentence is
the fix.  That is the mechanism -- an unguarded count in a README is discovered stale, a
guarded one is reported stale.
"""

import collections
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
PAPER = os.path.dirname(HERE)
LEAN = os.path.join(PAPER, "lean")
NAMESPACE = "EdreiClass"
README = os.path.join(LEAN, "README.md")

AMBIENT = ("propext", "Classical.choice", "Quot.sound")
CHOICE_FREE = ("propext", "Quot.sound")

failures = []
checks = 0


def check(ok, label, detail=""):
    """Record one assertion.  Collect rather than raise, so one pass reports every
    disagreement instead of only the first -- a census is most useful whole."""
    global checks
    checks += 1
    if not ok:
        failures.append("%s%s" % (label, ("\n      " + detail) if detail else ""))


# ---------------------------------------------------------------------------
# (1) the module set: transitive closure of imports from the library root
# ---------------------------------------------------------------------------

IMPORT = re.compile(r"^import\s+(" + NAMESPACE + r"(?:\.[A-Za-z0-9_']+)*)\s*$")


def module_path(module):
    return os.path.join(LEAN, module.replace(".", os.sep) + ".lean")


reachable, absent, stack = set(), [], [NAMESPACE]
while stack:
    module = stack.pop()
    if module in reachable:
        continue
    reachable.add(module)
    path = module_path(module)
    if not os.path.exists(path):
        absent.append(module)
        continue
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            found = IMPORT.match(line)
            if found:
                stack.append(found.group(1))

on_disk = {NAMESPACE}
for dirpath, _, filenames in os.walk(os.path.join(LEAN, NAMESPACE)):
    for filename in filenames:
        if filename.endswith(".lean"):
            rel = os.path.relpath(os.path.join(dirpath, filename), LEAN)
            on_disk.add(rel[: -len(".lean")].replace(os.sep, "."))

unreachable = sorted(on_disk - reachable)
check(not unreachable,
      "modules on disk but unreachable from %s.lean" % NAMESPACE,
      ", ".join(unreachable))
check(not absent,
      "modules imported but absent on disk",
      ", ".join(sorted(absent)))

modules = sorted(reachable & on_disk)

# ---------------------------------------------------------------------------
# (2) every guard is well formed, and (3) its footprint is in the alphabet
# ---------------------------------------------------------------------------

GUARD = re.compile(r"^#print axioms\s+(\S+)\s*$")
INFO = re.compile(r"^/--\s*info:\s*'(\S+)'\s+depends on axioms:\s*\[(.*)\]\s*-/$",
                  re.DOTALL)

per_module = collections.Counter()
guarded = []            # (module, qualified name, footprint tuple)
malformed = []
declared_axioms = []
native_decide = []
sorry_lines = []

for module in modules:
    path = module_path(module)
    with open(path, encoding="utf-8") as handle:
        lines = handle.read().splitlines()
    for index, line in enumerate(lines):
        if re.match(r"^axiom\s", line):
            declared_axioms.append("%s:%d" % (module, index + 1))
        if "native_decide" in line:
            native_decide.append("%s:%d" % (module, index + 1))
        # `sorry` is discussed in prose all over the docstrings -- "entered as a typed
        # hypothesis, never as a `sorry`" -- so inline code spans and line comments come
        # out before looking, or the probe reports sixteen mentions and no occurrences.
        bare = re.sub(r"--.*$", "", re.sub(r"`[^`]*`", "", line))
        if re.search(r"\bsorry\b", bare):
            sorry_lines.append("%s:%d" % (module, index + 1))

        found = GUARD.match(line)
        if not found:
            continue
        per_module[module] += 1

        # Walk back over the `#guard_msgs in` to the `/--` that opens the info block.
        # The expected-output comment wraps, so the block is joined before matching.
        if index < 2 or lines[index - 1].strip() != "#guard_msgs in":
            malformed.append("%s:%d  no `#guard_msgs in`" % (module, index + 1))
            continue
        start = index - 2
        while start >= 0 and not lines[start].lstrip().startswith("/--"):
            start -= 1
        if start < 0:
            malformed.append("%s:%d  no `info:` block" % (module, index + 1))
            continue
        block = " ".join(part.strip() for part in lines[start:index - 1]).strip()
        info = INFO.match(block)
        if not info:
            malformed.append("%s:%d  info block unparsed: %s" % (module, index + 1, block[:70]))
            continue
        qualified = info.group(1)
        footprint = tuple(a.strip() for a in info.group(2).split(",") if a.strip())
        check(qualified.split(".")[-1] == found.group(1).split(".")[-1],
              "%s:%d  guard names %s, block names %s"
              % (module, index + 1, found.group(1), qualified))
        guarded.append((module, qualified, footprint))

check(not malformed, "malformed guards (a `#print axioms` that pins nothing)",
      "\n      ".join(malformed))
check(not declared_axioms, "the tree declares an axiom of its own",
      ", ".join(declared_axioms))
check(not native_decide, "`native_decide` occurs in the tree", ", ".join(native_decide))
check(not sorry_lines, "`sorry` occurs in the tree", ", ".join(sorry_lines))

outside = [(m, n, f) for m, n, f in guarded if f not in (AMBIENT, CHOICE_FREE)]
check(not outside,
      "guarded footprint outside {ambient, choice-free}",
      "\n      ".join("%s in %s: %s" % (n, m, list(f)) for m, n, f in outside))

# ---------------------------------------------------------------------------
# (4) the choice-free results are exactly the ones the README names
# ---------------------------------------------------------------------------

choice_free = sorted({n.split(".")[-1] for _, n, f in guarded if f == CHOICE_FREE})

readme_text = open(README, encoding="utf-8").read()
verification = readme_text[readme_text.index("\n## Verification"):]
next_heading = verification.find("\n## ", 1)
if next_heading != -1:
    verification = verification[:next_heading]
# Flattened before any match: every claim below is a phrase, and the README is
# hard-wrapped, so a pattern with a literal space in it silently finds nothing.
flat = re.sub(r"\s+", " ", verification).strip()

# The names are the backticked run between the ambient footprint and the shorter one, so
# they are read out of the README's own sentence rather than restated here.
between = flat[flat.index("report the ambient"):flat.index("report the shorter")]
named = re.findall(r"`([A-Za-z_][A-Za-z0-9_']*)`", between)
check(sorted(named) == choice_free,
      "the README's choice-free list is not the measured set",
      "README: %s\n      measured: %s" % (sorted(named), choice_free))

# ---------------------------------------------------------------------------
# (5) the README's numbers equal the measured ones
# ---------------------------------------------------------------------------

total = sum(per_module.values())
axiomcheck = per_module[NAMESPACE + ".AxiomCheck"]
elsewhere = total - axiomcheck
carrying = sorted(((c, m) for m, c in per_module.items()
                   if m != NAMESPACE + ".AxiomCheck"), reverse=True)
n_carrying = len(carrying)
tail = carrying[-1][0] if carrying else 0
distinct = len({n for _, n, _ in guarded})
in_axiomcheck = {n for m, n, _ in guarded if m == NAMESPACE + ".AxiomCheck"}
# A result pinned both in its own module and in AxiomCheck is one result, two guards.  The
# README's per-module figure is therefore stated twice over: guards, and the results those
# guards add to the central file's list.
elsewhere_only = len({n for m, n, _ in guarded
                      if m != NAMESPACE + ".AxiomCheck"} - in_axiomcheck)

WORDS = {"one": 1, "two": 2, "three": 3, "four": 4, "five": 5, "six": 6, "seven": 7,
         "eight": 8, "nine": 9, "ten": 10}


def stated(pattern, label, measured, spell=False, group=1):
    """Read one number back out of the README's own prose and compare it."""
    found = re.search(pattern, flat)
    if not found:
        check(False, "README: cannot find the %s claim" % label,
              "pattern %r did not match the Verification section" % pattern)
        return
    raw = found.group(group)
    value = WORDS.get(raw.rstrip("-"), None) if spell else int(raw.replace(",", ""))
    if value is None:
        # spelled compounds, e.g. "seventy-seven"
        tens = {"twenty": 20, "thirty": 30, "forty": 40, "fifty": 50, "sixty": 60,
                "seventy": 70, "eighty": 80, "ninety": 90}
        parts = raw.split("-")
        value = tens.get(parts[0], 0) + (WORDS.get(parts[1], 0) if len(parts) > 1 else 0)
    check(value == measured,
          "README's %s is %s, measured %d" % (label, raw, measured),
          "rewrite the Verification paragraph with the measured value")


stated(r"footprint of \*\*(\d[\d,]*) headline results\*\*",
       "AxiomCheck guard count", axiomcheck)
stated(r"and ([a-z]+(?:-[a-z]+)?) further modules",
       "count of modules carrying guards", n_carrying, spell=True)
stated(r"\*\*(\d[\d,]*)\*\* guards over \*\*(\d[\d,]*)\*\* results the central file",
       "non-AxiomCheck guard count", elsewhere)
stated(r"\*\*(\d[\d,]*)\*\* guards over \*\*(\d[\d,]*)\*\* results the central file",
       "count of results guarded only outside AxiomCheck", elsewhere_only, group=2)
stated(r"\*\*(\d[\d,]*)\*\* guards over \*\*(\d[\d,]*)\*\* distinct results in all",
       "total guard count", total)
stated(r"\*\*(\d[\d,]*)\*\* guards over \*\*(\d[\d,]*)\*\* distinct results in all",
       "count of distinct guarded results", distinct, group=2)
stated(r"(\d[\d,]*) report the ambient",
       "ambient-footprint count", total - len(choice_free))
stated(r"a tail of modules carrying ([a-z]+)\b", "tail minimum", tail, spell=True)

# The head of the per-module list, by name and by count, in the order stated.
head_claimed = re.findall(r"`([A-Za-z][A-Za-z0-9_]*)` (\d+)", flat)
head_measured = [(m.split(".")[-1], c) for c, m in carrying[:len(head_claimed)]]
check([(n, int(c)) for n, c in head_claimed] == head_measured,
      "the README's head of the per-module list is not the measured head",
      "README: %s\n      measured: %s"
      % ([(n, int(c)) for n, c in head_claimed], head_measured))

# The named head is a genuine head and not an arbitrary prefix of a plateau: the next
# module down carries strictly fewer.  `carrying` is sorted, so a "nothing outside
# outranks the head" test would be vacuously true -- the drop is the claim with content,
# and it is what "the largest collections being" and "falling away" assert.
if len(carrying) > len(head_claimed) > 0:
    floor = head_measured[-1][1]
    runner_up = carrying[len(head_claimed)]
    check(runner_up[0] < floor,
          "the README names a head the ranking does not support",
          "%s carries %d against the named tail of the head, %s %d -- the head is a "
          "plateau, not a head" % (runner_up[1].split(".")[-1], runner_up[0],
                                   head_measured[-1][0], floor))
check(axiomcheck > carrying[0][0] if carrying else True,
      "AxiomCheck is no longer the largest single collection of guards",
      "AxiomCheck %d, largest module %s %d"
      % (axiomcheck, carrying[0][1], carrying[0][0]) if carrying else "")

# ---------------------------------------------------------------------------

print("modules reachable from %s.lean : %d" % (NAMESPACE, len(modules)))
print("modules carrying guards         : %d (AxiomCheck + %d)" % (n_carrying + 1, n_carrying))
print("guards: %d total = %d in AxiomCheck + %d elsewhere"
      % (total, axiomcheck, elsewhere))
print("footprints: %d ambient, %d choice-free (%s)"
      % (total - len(choice_free), len(choice_free), ", ".join(choice_free)))
print("head of per-module list         : %s"
      % ", ".join("%s %d" % (m.split(".")[-1], c) for c, m in carrying[:5]))
print("tail minimum                    : %d (%s)"
      % (tail, ", ".join(sorted(m.split(".")[-1] for c, m in carrying if c == tail))))
print("distinct guarded results        : %d (%d added outside AxiomCheck)"
      % (distinct, elsewhere_only))

if failures:
    print("\n%d of %d checks FAILED:" % (len(failures), checks))
    for line in failures:
        print("  - " + line)
    sys.exit(1)

print("\ncheck_lean_guard_census: %d checks PASS" % checks)
