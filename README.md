# The linear Kwapień–Schütt inequality does not imply the metric inequality

Willy Nilsson · December 2026

[certXiv v1](https://certxiv.org/abs/certxiv:2612.00215v1) · [Read the paper](paper.pdf) · [LaTeX source](paper.tex) · [Bibliography](references.bib)

The paper answers the question of Naor and Schechtman about the linear and metric Kwapień–Schütt inequalities. One separable real target with the Schur property satisfies both linear selector laws, fails the metric inequality and admits locally Lipschitz coarse embeddings of all separable metric spaces. The quantitative coarse estimates apply at distances at least two.

## Scope of verification

The interval-target statements are in [KSIntervalSeparation.lean](KSIntervalSeparation.lean) in namespace `KSPaper`.

- `interval_separation` supplies the two linear laws, failure of metric KS, the Schur property of the second space and the even-size witnesses.
- `intervalTarget_coarse_universal` treats the first target.
- `intervalSchur_coarse_universal` includes the locally Lipschitz refinement for the second.

[KSAll.lean](KSAll.lean) imports these and also supplies a separate Cantor-ambient statement. See the appendix for the norm, weak convergence, packing and selector declarations. The Lean metric witness has selector average at most two. The equality for that witness and the improved linear constant √6(1+2√20) in Section 4 are written calculations. No optimal compression rate is asserted.

## Single-module replay

The [initial run](https://certxiv.org/api/v1/jobs/job-cec659f106ab) completed the Lake build. The separate `leanchecker` process exited with status 139 on a batch of 16 modules. Running the original modules individually succeeded locally. To allow one checker invocation on the full development, [certxiv.json](certxiv.json) selects [the combined target](replay/KSComplete.lean).

[The generator](replay/assemble.py) checks the source list against both the Lake roots and all 38 top-level Lean files in the original project. It collects the external imports and encloses each module body in a section in dependency order. It also includes [type checks for the 3 mapped statements](audit/ClaimTypes.lean). Two pairs of unrelated private declarations share names across the original files. The generator renames the private helper in `KSAnnularLift` to `annular_weighted_norm` and the private helper in `KSFullSchurCoarse` to `cantorSampleLift`, together with their uses. The additional declaration `KSPaper.interval_selector_bound` checks the larger explicit constant for both interval targets. The sharper constant still has a written proof.

The combined project uses the same Lean toolchain and pinned Mathlib dependencies as the modular build. Starting at the repository root with Python 3.11 or later and elan, run

```sh
python3 -IB replay/assemble.py
cd replay
lake exe cache get
LEAN_NUM_THREADS=1 lake build
LEAN_NUM_THREADS=1 lake env leanchecker -v KSComplete
```

The Python command compares the generated project against the checked-in files without modifying them. After editing the originals, use `python3 -IB replay/assemble.py --write` from the repository root to regenerate the target. For a separate local audit of all original modules, use the commands below.

## Modular Lean replay

Lean 4.36.0 and Mathlib commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` are pinned. With elan installed, start at the repository root. The first run needs network access for the pinned dependencies.

```sh
lake exe cache get
LEAN_NUM_THREADS=1 lake build KSAll
LEAN_NUM_THREADS=1 lake env sh audit/replay.sh
LEAN_NUM_THREADS=1 lake env lean audit/ClaimTypes.lean
```

The local check compiled all 38 project modules against the pinned cached dependencies and ran `leanchecker -v` separately on each one. The audit inspected 569 theorem declarations including private and generated declarations. It found only dependencies from `propext`, `Classical.choice` and `Quot.sound`. This declaration count measures audit coverage. See [the audit program](audit/Declarations.lean) and [the module list](audit/modules.txt).

## Typesetting

The bibliography is embedded in the manuscript. The separate BibTeX file is for reference checking. With a current TeX Live installation, use

```sh
for pass in 1 2 3
do
  pdflatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex || exit 1
done
```

OpenAI ChatGPT and Codex provided substantial assistance with mathematics, writing, review and verification. The author is responsible for the article. The project makes no claim of historical priority.
