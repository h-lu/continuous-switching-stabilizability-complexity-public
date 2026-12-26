# Reproduction checks

Python 3 with assertions enabled and SymPy 1.14.0 (reference environment Python 3.14.4). Run from repository root:

```sh
python3 -B checks/identities.py
python3 -B checks/digits.py
python3 -B checks/polygon.py /tmp/switching-polygon.json
cmp /tmp/switching-polygon.json evidence/polygon.json
python3 -B checks/clarifications.py
python3 -B checks/consistency.py
```

The paper is a self-contained TeX source. Compile with pdfLaTeX twice in an output directory; the reference build used TeX Live 2025 and SOURCE_DATE_EPOCH=1798102800, FORCE_SOURCE_DATE=1, TZ=UTC, LC_ALL=C.

The finite checks are original paper evidence, not a formal verification of the complete theorems. The frozen article hash is recorded in SHA256SUMS.
