# YesMetaZFC

[中文](README.md) | [English](README.en.md)

**A general-purpose formalization platform for set theory and metamathematics in Lean 4.**

YesMetaZFC develops formalized first-order logic, axiomatic set theory, and metamathematics in Lean 4. It provides reusable infrastructure across **object-language syntax, formal proof systems, model-theoretic semantics, and proof automation**, relying solely on the `Lean` and `Std` libraries bundled with the toolchain (with zero external Lake dependencies).

> **General semantic convention**: Unless stated otherwise, model-theoretic theorems in this repository hold for **arbitrary** first-order membership structures satisfying the relevant axioms—models are not assumed to be externally well-founded in Lean's metatheory, nor is their internal $\omega$ assumed to be externally standard. Notions such as ordinals, finiteness, countability, well-orders, and power sets are interpreted internally within the model.

---

## Highlights & Current Results

For a complete index of formalized theorems, entry points, and exact hypotheses, see [TROPHIES.md](markdown/TROPHIES.md).

### 1. Metamathematics and Consistency of ZFC

The following results are formalized for ZFC in the **pure membership language** (containing only $\in$, $=$, and first-order logical symbols), represented by `PureModel.theory` with provability given by the standard Hilbert derivation kernel `Derives`:

| Result | Source Entry Point | Assumptions and Scope |
| --- | --- | --- |
| **Native small-graph model and ZFC consistency** | [SmallGraph/ZFC](YesMetaZFC/Model/SmallGraph/ZFC.lean): `sg_models_zfc`, `zfc_consistent` | Explicitly constructs a model of all ZFC axioms and schemas from well-founded pointed small graphs modulo bisimulation, proving the consistency of `PureModel.theory` in Lean's metatheory without assuming model existence or consistency. |
| **Boolean-valued ZFC models** | [Boolean/ZFC](YesMetaZFC/Model/Boolean/ZFC.lean): `bv_models_zfc`, `zfc_consistent` | Constructs the universe of small graph names over any complete Boolean algebra, verifies all ZFC axioms and finite-parameter schemas, and derives ZFC consistency via Boolean soundness. |
| **Rosser's incompleteness theorem** | [PureRosserComplete](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserComplete.lean): `PureRosser.independent` | Assuming ZFC is consistent, constructs an explicit pure sentence $R$ such that neither $R$ nor $\neg R$ is provable in ZFC. |
| **Hilbert–Bernays–Löb derivability conditions D1–D3** | [PureProvability](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean): `necessitation_m`, `distribution_m`, `introspection_m` | Proved for arbitrary pure sentences without consistency or standard-model assumptions. |
| **Löb's theorem** | [PureLoeb](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean): `PureProvability.loeb_axiom_m`, `loeb_m` | Formalizes both the internal Löb axiom $\mathrm{ZFC} \vdash \Box(\Box\varphi \to \varphi) \to \Box\varphi$ and the metatheoretic Löb inference rule via explicit diagonalization. |
| **Gödel's second incompleteness theorem** | [PureSecondIncompleteness](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean): `PureProvability.second_incompleteness_m` | Assuming ZFC is consistent, it cannot prove the consistency sentence $\mathrm{Con}_{\mathrm{ZFC}}$ associated with its represented provability predicate. |
| **Diagonal lemma (fixed points with parameters)** | [PureFixedPoint](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureFixedPoint.lean): `fixed_point_m` | Supports arbitrary finite free parameters, using the complete AST code of the resulting pure formula itself. |
| **Tarski's undefinability of truth** | [PureTarski](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean): `undefinable_syntax_m`, `undefinable_parameters_m` | The syntactic version assumes ZFC consistency. The semantic version covers every ZFC model and finite parameter assignment, ruling out any truth predicate valid for all pure open formulas in the same parameter context. |

---

### 2. Forcing, Independence of CH, and Iterated Forcing

See the [Forcing Guide](YesMetaZFC/Model/Forcing/README.md), [Module Index & Reading Order](YesMetaZFC/Model/Forcing/INDEX.md), and [Iterated Forcing Reference](YesMetaZFC/Model/Forcing/ITERATION.md) for details.

- **Internal names and generic extensions**: Over any ground model of $\mathrm{ZF}$ / $\mathrm{ZFC}$ (including externally ill-founded models), the library defines internal names and conditioned bisimulation, constructs the generic quotient model in the same type universe, and proves the full first-order forcing truth theorem (`forcing_truth_l`) together with the preservation of all $\mathrm{ZF}$ and $\mathrm{ZFC}$ axioms and schemas (`preserves_zf_l`, `preserves_zfc_l`).
- **Independence of the Continuum Hypothesis (CH)**:
  - **Models of $\mathrm{ZFC} + \neg\mathrm{CH}$**: Parameterized Cohen forcing $\mathrm{Add}(\omega, \kappa)$ adds an internally injective family of $\kappa$ new reals while preserving all ground-model infinite cardinals via the countable chain condition (CCC). Instantiating $\kappa = \omega_2$ yields models of $\mathrm{ZFC} + \neg\mathrm{CH}$ (`not_ch_extension_l`, `not_ch_model_l`).
  - **Models of $\mathrm{ZFC} + \mathrm{CH}$**: Countably closed collapse forcing via countable partial functions collapses the continuum to $\omega_1$ without adding new reals, yielding models of $\mathrm{ZFC} + \mathrm{CH}$ (`ch_extension_l`, `ch_model_l`).
  - **Unprovability in the derivation kernel**: Combining a countable elementary submodel of the small-graph ZFC model with both generic extensions proves unconditionally in the first-order `Derives` kernel that **neither $\mathrm{CH}$ nor $\neg\mathrm{CH}$ is provable from ZFC** ([Forcing/CHIndependence](YesMetaZFC/Model/Forcing/Applications/Continuum/Independence.lean): `ch_independent_l`, `ch_consistency_l`).
- **Two-step and transfinite iterated forcing**:
  - Formalizes two-step generic factorization, name translation, double valuation, and the flattening isomorphism between single two-step extensions and iterated extensions (`two_step_iso_l`).
  - Constructs **finite-support** and **countable-support** iterated forcing systems of arbitrary internal ordinal length by transfinite recursion in $\mathrm{ZF}$ (`row_iteration_l`).
  - **Preservation theorems**: Proves preservation of CCC under finite-support iterations (`row_iteration_ccc_exists_l`); establishes full internal elementary lifts $N[G] \prec H(\chi)[G]$, two-step master condition decomposition, and limit master-prefix fusion to prove **preservation of properness** (`row_iteration_proper_l`) and **countable closure** (`row_iteration_closed_l`) under countable-support iterations, automatically yielding preservation of $\omega_1$, countability reflection, countable covering of ground sets, and $\omega$-cofinality.

---

### 3. Inner Models, Admissible Recursion, and HOD

See the [Inner Model Guide](YesMetaZFC/SetTheory/InnerModel/README.md) for exact interfaces and remaining tasks.

| Area | Implemented Results |
| --- | --- |
| **Jensen's $J$ hierarchy and $L$** | Constructs rudimentary closure, the $J_\alpha$ hierarchy, and the constructible universe $L \models \mathrm{KP} + V=L$ over $\mathrm{KPi}$ ($\mathrm{KP}$ + full formula membership induction); proves $L \models \mathrm{ZFC} + \mathrm{GCH}$ over any $\mathrm{ZF}$ background (`l_model_gch_l`). |
| **Uniform local $\Sigma_1$ well-order & condensation** | Defines a single parameter-free $\Sigma_1$ / $\Delta_1$ formula that well-orders every nonempty $J_\alpha$ level as an initial segment of the global Jensen order without assuming level admissibility (`jh_order_model_l`); proves $\Sigma_1$ condensation onto unique $J_\beta$ levels with cardinality bounds (`jc_bounded_condensation_l`). |
| **Set computation and C-style DSL** | Provides the `setfn!` macro for writing set programs, two-way compilation between $\Delta_0$ decisions / $\Sigma_1$ verifiers and rudimentary programs, and equivalence between $\Delta_1$ definability and total $J$-search programs over $\mathrm{KPi} + V=L$ (`cd_equiv_l`). |
| **Relative constructibility and $L(\mathbb{R})$** | Constructs the relative Jensen hierarchy starting from $\mathrm{TC}(\{\mathbb{R}\})$ over $\mathrm{ZF}$, proving that the canonical inner model $L(\mathbb{R})$ satisfies full $\mathrm{ZF}$ and contains all ordinals and reals (`lr_model_zf_l`). |
| **$\mathrm{OD}$, $\mathrm{HOD}$, and parameterized variants** | Formalizes internal $V_\alpha$ satisfaction, canonical ordinal coding, $\Sigma_2$ membership definitions, and the global $\mathrm{OD}$ well-order in $\mathrm{ZF}$; proves $\mathrm{HOD}[A] \models \mathrm{ZFC}$ (with $A$ as a fixed set parameter) and $\mathrm{HOD}(A) \models \mathrm{ZF}$ (allowing internally finite sequences from $A$). |
| **Weakly homogeneous forcing and $\mathrm{HOD}$** | Proves over $\mathrm{ZF}$ that for any weakly homogeneous forcing presentation in $\mathrm{OD}$ (or $\mathrm{OD}[A]$), the $\mathrm{HOD}$ of the generic extension is contained in the embedded ground-model $\mathrm{HOD}$ ($\mathrm{HOD}^{M[G]} \subseteq e[\mathrm{HOD}^M]$, `whom_hod_comparison_l`), with a concrete instantiation for Cohen forcing. |

---

### 4. Large Cardinals and Determinacy in $L(\mathbb{R})$

Main entry point: [`wd_lr_ad_l`](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean)

> **Theorem**: Every model of $\mathrm{ZFC}$ with an internal proper class of Woodin cardinals satisfies the Axiom of Determinacy ($\mathrm{AD}$) in its canonical inner model $L(\mathbb{R})$.

The proof follows Neeman's iteration-tree and auxiliary-game architecture, with all objects (extenders, ultrapowers, iteration trees, formula codes, games, and strategies) constructed internally within the background model:
1. **Extenders and internal ultrapowers**: Derives unboundedly many measurable cardinals below a Woodin cardinal, finite-support short extender systems, internal Łoś's theorem, and well-foundedness of direct limits under $\mathrm{ZF} + \mathrm{DC}$.
2. **Iteration trees and copying return**: Formalizes cross-model two-step copying, full $P_n$ predecessor histories, the elementary return theorem for countable nice $\omega$-trees back to the original rank level (Neeman Theorem 2.3), and $\omega_1$-weak iterability (Corollary 2.4).
3. **Elastic types, auxiliary closed games, and twin-tree determinacy**: Codes $V_\nu$ satisfaction inside $V_{\nu+1}$, proves one-step stretching for elastic types (Neeman 3.22–3.23), constructs the three-stage auxiliary closed game, and applies Gale–Stewart closed determinacy to obtain twin-tree determinacy and winning strategy ranks over $\mathrm{Col}(\omega, \delta)$.
4. **Real absorption and height-lifting contradiction**: Absorbs reals and dense tasks along iteration branches, uses a spare Woodin cardinal to absorb well-order codes and lift realization height, and transports the least bad payoff together with the canonical strategy real down to a common lower Jensen level to reach a contradiction.

See the [Large Cardinal Module Guide](YesMetaZFC/SetTheory/LargeCardinal/README.md) and the [Proof Outline (LR_AD.md)](markdown/LR_AD.md).

---

### 5. Descriptive Set Theory and Arithmetic

#### Descriptive Set Theory ([YesMetaZFC/SetTheory/Descriptive.lean](YesMetaZFC/SetTheory/Descriptive.lean))
Except for closed-game determinacy (which uses $\mathrm{ZFC}$), the descriptive set theory library is developed internally within arbitrary models of **pure $\mathrm{ZF}$** (without assuming $\mathrm{AC}_\omega$ or the regularity of $\omega_1$):
- **Baire and Cantor spaces**: Internal topologies on $\omega^\omega$ and $2^\omega$, countable clopen bases, prefix ultrametrics, internal completeness, Hausdorff separation, absence of isolated points, compactness of Cantor space, and equivalence between closed sets and bodies of canonical pruned prefix trees (requiring only $\mathrm{KP}$).
- **Borel codes and Borel rank** ([Borel/Universe](YesMetaZFC/SetTheory/Descriptive/Borel/Universe.lean), [Topology/BorelRank](YesMetaZFC/SetTheory/Descriptive/Topology/BorelRank.lean)): Internally well-founded labelled prefix trees with unique evaluation, basic cylinders, complements, coded countable unions, and subspace restrictions; distinguishes code-tree rank from the canonical countable Borel rank of a coded set.
- **Analytic sets ($\Sigma^1_1$), Suslin's theorem, and the Perfect Set Theorem** ([Topology/Analytic](YesMetaZFC/SetTheory/Descriptive/Topology/Analytic.lean)): Baire projections of Borel relations, closed-set and closed-tree projection normal forms, Borel separation for disjoint analytic sets, **Suslin's theorem** ($\Delta^1_1 = \mathrm{Borel}$, including relative analytic subspaces), and the **Perfect Set Theorem** in $\mathrm{ZF}$ (every internal analytic or coded Borel set is either internally countable or contains a nonempty closed set without isolated points).
- **Projective hierarchy ($\Sigma^1_n, \Pi^1_n, \Delta^1_n$)** ([Topology/Projective](YesMetaZFC/SetTheory/Descriptive/Topology/Projective.lean)): Constructed along the model's own $\omega$ (including nonstandard levels), with code operations for complements, quantifier merging, level raising, continuous preimages, universal sets, and diagonal proofs of strict hierarchy growth in $\mathrm{ZF}$.
- **Infinite games** ([Game/ClosedDeterminacy](YesMetaZFC/SetTheory/Descriptive/Game/ClosedDeterminacy.lean)): Gale–Stewart determinacy for closed games over arbitrary set alphabets in $\mathrm{ZFC}$.

#### Arithmetic Library & Lightweight Tactics
- **Arithmetic sublibrary**: Axiom schemas, derivations, internal finite sequence coding, and representation / provable totality of primitive-recursive programs for Robinson arithmetic $\mathrm{Q}$, Peano arithmetic $\mathrm{PA}$, and second-order arithmetic $\mathrm{Z}_2$. Entry points: `YesMetaZFC.Logic.Arithmetic` and `YesMetaZFC.Model.Arithmetic`; see [ARITHMETIC_STATUS.md](markdown/ARITHMETIC_STATUS.md).
- **Lightweight derivation tactics**: Entry point `YesMetaZFC.Tactic`, providing propositional Hilbert derivation (`derive_prop`), free-variable closure checking, theory inclusion, and finite axiom-basis assembly (the standalone proof-search engine was split into a separate archive; see [PROVER_SPLIT.md](markdown/PROVER_SPLIT.md)).

---

## Documentation & Architecture Guide

In addition to module-level `README.md` files, architecture and engineering guides are maintained in [`markdown/`](markdown/):

| Topic / Task | Start Here |
| --- | --- |
| Complete table of formalized theorems, entry points, and exact hypotheses | [TROPHIES.md](markdown/TROPHIES.md) |
| General model theory, small-graph & Boolean-valued models, internal satisfaction | [YesMetaZFC/Model/README.md](YesMetaZFC/Model/README.md) |
| Forcing, CH independence, proper forcing, and transfinite support iterations | [Forcing/README.md](YesMetaZFC/Model/Forcing/README.md) · [INDEX.md](YesMetaZFC/Model/Forcing/INDEX.md) · [ITERATION.md](YesMetaZFC/Model/Forcing/ITERATION.md) |
| Jensen's $J/L$, set computation DSL, $\mathrm{OD}/\mathrm{HOD}$, and forcing comparisons | [InnerModel/README.md](YesMetaZFC/SetTheory/InnerModel/README.md) |
| Woodin cardinals, iteration trees, auxiliary games, and $L(\mathbb{R}) \models \mathrm{AD}$ | [LargeCardinal/README.md](YesMetaZFC/SetTheory/LargeCardinal/README.md) · [LR_AD.md](markdown/LR_AD.md) |
| Natural-number proof certificates, AST self-quotation, and proof checkers | [NAT_DECODING.md](markdown/NAT_DECODING.md) |
| Definitional elimination, internal recursion, staged extensions, and axiom audit | [ELIMINATION.md](markdown/ELIMINATION.md) · [UNIFIED_VERIFICATION.md](markdown/UNIFIED_VERIFICATION.md) |
| Reusable proof interfaces, performance diagnostics, and coding conventions | [ENGINEERING.md](markdown/ENGINEERING.md) · [AGENTS.md](markdown/AGENTS.md) · [ProofNaming.md](markdown/ProofNaming.md) |

*(Note: Most in-depth technical guides in `markdown/` are currently written in Chinese, with direct links to the corresponding Lean declarations.)*

---

## Build & Prebuilt Caches

The project is pinned to **Lean 4.33.1** (see [lean-toolchain](lean-toolchain)).

### 1. Download Prebuilt Caches (Recommended)

CI builds and publishes per-commit caches for Linux (x86-64 / ARM64), Windows (x86-64), and macOS (Intel / Apple Silicon). With the Lean toolchain and Python 3.11+ installed, run from the repository root:

```bash
# Fetch olean caches for interactive editing and proof development
python scripts/lean_cache.py get

# Include native object files and static/shared libraries:
python scripts/lean_cache.py get --kind full
```

See [CACHE.md](markdown/CACHE.md) for platform details and offline restoration, and [RESTORE.md](markdown/RESTORE.md) for environment setup.

### 2. Local Build & Full-Source Verification

```bash
# Build default targets (warnings are treated as errors)
lake --wfail build

# Check all independent modules across the repository (requires Python 3.11+)
python scripts/lean_cache.py build
# Or via the shell wrapper:
bash scripts/check-all.sh
```

To also compile and verify native targets and libraries, append `--native` (`python scripts/lean_cache.py build --native` or `bash scripts/check-all.sh --native`).

---

## Get Involved & License

Contributions—such as English documentation, focused entry-point guides, reusable model and coding interfaces, and improvements to proof automation or checking performance—are welcome via [GitHub Issues](https://github.com/lanxinge/YesMetaZFC/issues).

Original project code and accompanying documentation are licensed under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution. Separately identified third-party material retains its original license.
