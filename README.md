# Optimal nonlinear L² disturbance attenuation

A smooth coordinate change can preserve the achievable disturbance attenuation while changing the radial derivative prediction in Conjecture 2 of Middleton, Lau and Braslavsky.

- [Paper PDF](paper/manuscript.pdf) and [TeX source](paper/manuscript.tex)
- [Supplement PDF](paper/supplement.pdf) and [TeX source](paper/supplement.tex)

The manuscript and supplements are available to read and download. The code uses the MIT License. [License scope and prior permissions](LICENSE-SCOPE.md)

## Reproduce the checks

Run from the repository root with Python 3.13 and assertions enabled. Use a fresh virtual environment.

```sh
python -m pip install -r requirements.txt
python scripts/check_exact.py
python scripts/audit_extended.py
```

The worked example separates an achievable squared gain of 17/16 from the radial supremum of 35/32. The two scripts check symbolic identities. [Main.lean](formal/Attenuation/Main.lean) contains the counterexample theorem. The paper also treats more general coordinate changes.

## Build the PDFs

Use TeX Live with pdfLaTeX.

In [paper](paper) run

```sh
pdflatex manuscript.tex
bibtex manuscript
pdflatex manuscript.tex
pdflatex manuscript.tex

pdflatex supplement.tex
bibtex supplement
pdflatex supplement.tex
pdflatex supplement.tex
```

[Original papers and statements](SOURCES.md)

## Lean checks

From [formal](formal), use Lean 4.36.0 and the pinned Mathlib revision.

```sh
lake exe cache get
lake build
```

The endpoint theorem is `AttenuationCounterexample.middletonLauBraslavsky_conjecture2_false`. The general gain and slope results also use analytic proofs in the paper.
