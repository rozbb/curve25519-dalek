#!/usr/bin/env python3
"""Drop `Iterator` fields Aeneas emits but its own Lean model does not declare.

Aeneas models `core::iter::traits::iterator::Iterator` as a Lean structure with four
fields — `next`, `step_by`, `enumerate` and `take`. The other provided methods are
deliberately left out; `Aeneas/Std/Core/Iter.lean` says so:

    -- TODO: adding more fields like rev leads to a circularity.

The extractor does not know that. When it meets a Rust `impl Iterator for _` it emits a
value for *every* provided method — `map`, `skip`, `rev`, `collect`, `fold`, … — warning
as it goes that "the model defined in the Lean library seems to be missing the
corresponding field", and then writes the field out anyway. The result does not
typecheck: `error: `map` is not a field of structure `core.iter.traits.iterator.Iterator``.

This script deletes exactly those surplus fields, and only inside `impl_def`s whose target
type is that structure. Every field it drops is a defaulted method that nothing in the
extraction projects, so removing them changes no definition's meaning: it produces the
record Aeneas's own model describes. Remove this step once the extractor stops emitting
fields it has just warned are absent.
"""

import re
import sys

# The fields `core.iter.traits.iterator.Iterator` actually declares, in the Aeneas commit
# named in `extract_rust_to_lean.sh`. Anything else the extractor emits for that structure
# is surplus. Keep in sync with `Aeneas/Std/Core/Iter.lean`.
MODEL_FIELDS = {"next", "step_by", "enumerate", "take"}

ITERATOR = "core.iter.traits.iterator.Iterator"
FIELD = re.compile(r"^  (\w+) :=")


def strip(lines):
    out, dropped = [], []
    i, n = 0, len(lines)
    while i < n:
        line = lines[i]
        if not line.startswith("impl_def "):
            out.append(line)
            i += 1
            continue

        # An `impl_def` header runs from `impl_def` to the line opening the record literal.
        header = []
        while i < n:
            header.append(lines[i])
            if lines[i].rstrip().endswith(":= {"):
                break
            i += 1
        i += 1
        out.extend(header)

        # Only `Iterator` instances are affected; copy any other record through untouched.
        joined = " ".join(header)
        is_iterator = re.search(r":\s*" + re.escape(ITERATOR) + r"\b", joined) is not None

        keep = True
        while i < n and not lines[i].startswith("}"):
            match = FIELD.match(lines[i])
            if match:
                keep = not is_iterator or match.group(1) in MODEL_FIELDS
                if not keep:
                    dropped.append(match.group(1))
            if keep:
                out.append(lines[i])
            i += 1

    return out, dropped


def main():
    if len(sys.argv) != 2:
        sys.exit(f"usage: {sys.argv[0]} <extracted.lean>")
    path = sys.argv[1]
    with open(path) as f:
        lines = f.read().split("\n")

    out, dropped = strip(lines)
    with open(path, "w") as f:
        f.write("\n".join(out))

    if dropped:
        counts = {name: dropped.count(name) for name in sorted(set(dropped))}
        summary = ", ".join(f"{name} ×{count}" for name, count in counts.items())
        print(f"stripped {len(dropped)} unmodelled Iterator field(s): {summary}")
    else:
        print("no unmodelled Iterator fields found")


if __name__ == "__main__":
    main()
