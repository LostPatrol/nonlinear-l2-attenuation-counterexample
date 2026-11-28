# A Counterexample in Nonlinear L2 Disturbance Attenuation

Research by LostPatrol.

This snapshot studies a candidate counterexample to the Middleton–Lau–Braslavsky radial formula for the optimal squared $L^2$ disturbance attenuation. A smooth norm-preserving change of coordinates keeps the achievable gain unchanged while changing the radial value-function quotient. The explicit witness places the achievable squared gain at most $17/16$ and the quotient at $35/32$.

The two scripts check the rational HJB, dissipation, and radial derivative identities. The trajectory, stability, and minimum-energy arguments are analytic. Independent proof review and end-to-end Lean verification remain pending.

[Construction](COUNTEREXAMPLE.md) · [Original conjecture and references](SOURCES.md)

## Reproduce

Use Python 3.13. The scripts use SymPy 1.14.0.

```powershell
python -m pip install -r requirements.txt
python scripts/check_exact.py
python scripts/audit_extended.py
```

## Citation and evidence

Both symbolic suites passed on Windows with Python 3.13.9 and SymPy 1.14.0, including the $17/16$ storage identity and the $35/32$ radial quotient.

Use the immutable release and [CITATION.cff](CITATION.cff) to cite this snapshot. Original materials in this repository are available under the [MIT License](LICENSE). Source excerpts in [SOURCES.md](SOURCES.md) retain their original attribution.

[research-commitment.sha256](research-commitment.sha256) records the SHA-256 digest of a retained research manifest. The manifest contains one UTF-8 LF-terminated entry per selected file, with its SHA-256 and relative path separated by two spaces. To verify a later disclosure, compare the supplied manifest's hash with this release, then hash each supplied file and compare it with its manifest entry. A match links the disclosed bytes to the digest recorded at release.
