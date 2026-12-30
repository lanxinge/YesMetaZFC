# YesMetaZFC

[中文](README.md) | [English](README.en.md)

**A comprehensive, zero-dependency formalization platform for modern axiomatic set theory and metamathematics in Lean 4.**

YesMetaZFC develops first-order logic, axiomatic set theory, and metamathematics from scratch in Lean 4, providing self-contained infrastructure across **object-language syntax, Hilbert proof kernels, general model-theoretic semantics, inner models, iterated forcing, large cardinals & determinacy, stationary towers, Woodin's $\mathbb{P}_{\max}$, $\Omega$-logic, and the set-theoretic multiverse**. Spanning **over 6,000 Lean 4 modules (about 900,000 lines including comments and blank lines)**, the main library relies solely on the `Lean` and `Std` libraries bundled with the toolchain—with **zero external Lake dependencies, zero `sorryAx`, and zero custom axioms**.

> **Semantic & Foundational Conventions**:
> - **Arbitrary first-order models**: Unless an external well-foundedness hypothesis is explicitly stated in a theorem's signature (such as `WellFounded M.mem` in terminal $\mathbb{P}_{\max}$ external-iterability theorems), model-theoretic results hold for **arbitrary** first-order membership structures satisfying the relevant axioms—models are neither assumed to be externally well-founded in Lean's metatheory nor assumed to have an externally standard $\omega$. Ordinals, finiteness, countability, well-orders, and power sets are interpreted internally within the model.
> - **Trusted axiom boundary**: General theorems depend only on Lean's standard kernel axioms (`propext`, `Quot.sound`, `Classical.choice`), strictly separating host `Prop` classical reasoning from object-theory Choice; moreover, the constructive Zermelo tree model (`Model.Zermelo.z_consistent`) uses no excluded middle, choice, or extensionality axioms at all. See [UNIFIED_VERIFICATION.md](markdown/UNIFIED_VERIFICATION.md).

---

## Highlights & Formalized Results

For the complete theorem index, source entry points, and exact hypotheses, see **[TROPHIES.md](markdown/TROPHIES.md)**.

### 1. Consistency of Set Theory & Metamathematics of Pure ZFC

Aside from the constructive Zermelo model, all metamathematical results below are formalized for ZFC in the **pure membership language** ($\in$, $=$, and first-order logical connectives/quantifiers), represented by `PureModel.theory` over the standard Hilbert derivation kernel `Derives`:

| Result | Source Entry Point | Assumptions and Scope |
| --- | --- | --- |
| **Constructive Zermelo ($\mathrm{Z}$) tree model & axiom-free consistency** | [Zermelo/Model](YesMetaZFC/Model/Zermelo/Model.lean): `models_z`, `z_consistent` | Interprets full first-order Zermelo set theory via small branching trees with double-negation-translated stable truth, proving the consistency of `Z` without excluded middle, choice, function/propositional extensionality, or model-existence assumptions. |
| **Native small-graph model & unconditional ZFC consistency** | [SmallGraph/ZFC](YesMetaZFC/Model/SmallGraph/ZFC.lean): `sg_models_zfc`, `zfc_consistent` | Explicitly constructs a model of all ZFC axioms and schemas from well-founded pointed small graphs modulo bisimulation, proving `PureModel.theory` consistent unconditionally in Lean's metatheory. |
| **Boolean-valued ZFC models** | [Boolean/ZFC](YesMetaZFC/Model/Boolean/ZFC.lean): `bv_models_zfc`, `zfc_consistent` | Constructs the universe of small graph names over any complete Boolean algebra, verifies all ZFC axioms and finite-parameter schemas, and derives ZFC consistency via Boolean soundness. |
| **Rosser's incompleteness theorem** | [PureRosserComplete](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureRosserComplete.lean): `PureRosser.independent` | Assuming pure ZFC is consistent, constructs an explicit pure sentence $R$ such that $\mathrm{ZFC} \nvdash R$ and $\mathrm{ZFC} \nvdash \neg R$ (and proves $R$ admits no closed $\Delta_0$ equivalent). |
| **Derivability conditions D1–D3 & Löb's theorem** | [PureProvability](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureProvability.lean): `necessitation_m`, `distribution_m`, `introspection_m`; [PureLoeb](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureLoeb.lean): `loeb_axiom_m`, `loeb_m` | Proved via positive internal reflection of proof-checker traces (covering nonstandard internal numerals), establishing D1–D3, the internal Löb axiom, and the metatheoretic Löb rule without consistency or standard-model assumptions. |
| **Gödel's second incompleteness theorem** | [PureSecondIncompleteness](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureSecondIncompleteness.lean): `PureProvability.second_incompleteness_m` | Assuming pure ZFC is consistent, it cannot prove the consistency sentence $\mathrm{Con}_{\mathrm{ZFC}}$ associated with its represented provability predicate. |
| **Parameterized diagonal lemma & Tarski's undefinability of truth** | [PureFixedPoint](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureFixedPoint.lean): `fixed_point_m`; [PureTarski](YesMetaZFC/Logic/FirstOrder/FormalSystem/Metatheory/ProofT/ZFC/PureTarski.lean): `undefinable_syntax_m`, `undefinable_parameters_m` | Constructs parameterized fixed points using the complete AST code of the resulting pure formula itself; establishes both syntactic undefinability (under consistency) and semantic undefinability across every ZFC model and finite parameter assignment. |

---

### 2. Forcing, Independence of CH & AC, Proper Iterations, and $\mathrm{MA}_{\omega_1}$

See the [Forcing Guide](YesMetaZFC/Model/Forcing/README.md), [Module Index](YesMetaZFC/Model/Forcing/INDEX.md), [Iterated Forcing Reference](YesMetaZFC/Model/Forcing/ITERATION.md), and [Ideals & Precipitousness Guide](YesMetaZFC/SetTheory/Ideal/README.md).

- **Generic quotients over arbitrary ground models.** Conditioned bisimulation gives a name quotient in the same universe, even for externally ill-founded ground models with nonstandard $\omega$. The library proves the forcing truth theorem (`forcing_truth_l`) and preservation of ZF and ZFC (`preserves_zf_l` and `preserves_zfc_l`). In ZF, [`unique_maximum_l`](YesMetaZFC/Model/Forcing/Maximum/Unique.lean) gives a unique normalized name when every nonzero condition forces existence and uniqueness. The general maximum principle [`maximum_l`](YesMetaZFC/Model/Forcing/Maximum/Bounded.lean) uses ZFC.
- **Unconditional syntactic independence of CH (over ZFC) and AC (over ZF)**:
  - **Independence of CH**: Combining a countable elementary submodel of the small-graph ZFC model with parameterized Cohen forcing $\mathrm{Add}(\omega, \omega_2)$ ($\mathrm{ZFC} + \neg\mathrm{CH}$) and countable partial-function collapse ($\mathrm{ZFC} + \mathrm{CH}$) proves unconditionally in `Derives` that **neither $\mathrm{CH}$ nor $\neg\mathrm{CH}$ is provable from ZFC** ([Continuum/Independence](YesMetaZFC/Model/Forcing/Applications/Continuum/Independence.lean): `ch_independent_l`).
  - **Independence of AC**: Proves that $\mathrm{HOD}(A)$ of a Cohen real family $A$ satisfies $\mathrm{ZF} + \neg\mathrm{AC}$, establishing unconditionally in `Derives` that **neither $\mathrm{AC}$ nor $\neg\mathrm{AC}$ is provable from ZF** ([Cohen/NoChoice](YesMetaZFC/Model/Forcing/Applications/Cohen/NoChoice.lean): `ac_independent_l`).
- **Two-step isomorphism & transfinite support iterations**:
  - Proves two-step factorization and the flattening isomorphism $\mathcal{M}[G * H] \cong \mathcal{M}[G][H]$ (`two_step_iso_l`), and constructs **finite-support** and **countable-support** iterations of arbitrary internal ordinal length by transfinite recursion in $\mathrm{ZF}$ (`row_iteration_l`).
  - Proves **CCC preservation** under finite-support iterations (`row_iteration_ccc_exists_l`), and establishes full internal elementary lifts $N[G] \prec H(\chi)[G]$ and limit master-prefix fusion to prove **preservation of Properness** (`row_iteration_proper_l`) and **countable closure** (`row_iteration_closed_l`) under countable-support iterations (preserving $\omega_1$, countable covering of ground sets, and $\omega$-cofinality).
- **Nonstationary ideals, precipitous ideals, and Martin's Axiom ($\mathrm{MA}_{\omega_1}$)**:
  - In ZF, diagonal intersections of given club sequences are club and $\mathrm{NS}_\kappa$ is a proper ideal for regular uncountable $\kappa$. The ZFC results cover completeness and normality (Fodor's lemma, [`ns_normal_l`](YesMetaZFC/SetTheory/Ideal/Nonstationary.lean)), preservation of stationary subsets of $\omega_1$ by proper and countably closed forcing, the characterization of precipitousness by internal well-foundedness of generic ultrapowers (`id_precipitous_iff_ultrapower_wf_l`), and its preservation under $\omega$-c.c. forcing (`ccc_ns_precipitous_l`).
  - Constructs the two-step preparation poset $\mathop{\mathrm{Coll}}\nolimits(\omega_1, <\eta) * \dot{R}$ (finite-support $\omega$-c.c. bookkeeping iteration) forcing **$\mathrm{MA}_{\omega_1}$** with $2^\omega = \omega_2 = \eta$ ([LevyMAExtension](YesMetaZFC/SetTheory/Pmax/Condition/LevyMAExtension.lean): `co_levy_ma_extension_l`), and proves via Woodin semiproper reflection that **real $\mathrm{NS}_{\omega_1}$ becomes precipitous** when $\eta$ is Woodin ([PreparationPrecipitous](YesMetaZFC/SetTheory/Pmax/Condition/PreparationPrecipitous.lean): `co_lcoll_precipitous_l`).

---

### 3. Inner Models, Admissible Computation DSL, $\mathrm{OD}/\mathrm{HOD}$, and EM Blueprints

See the [Inner Model Guide](YesMetaZFC/SetTheory/InnerModel/README.md) and [EM Term Models & Indiscernibles Guide](YesMetaZFC/Model/SetTheory/EM/README.md).

| Area | Formalized Results |
| --- | --- |
| **Jensen's $J$ hierarchy & $L \models \mathrm{ZFC}+\mathrm{GCH}$** | Constructs rudimentary closure, the $J_\alpha$ hierarchy, and $L \models \mathrm{KP} + V=L$ over $\mathrm{KPi}$ ($\mathrm{KP}$ + full formula membership induction); proves **$L \models \mathrm{ZFC} + \mathrm{GCH}$** over any pure $\mathrm{ZF}$ background ([GCH/Model](YesMetaZFC/SetTheory/InnerModel/GCH/Model.lean): `l_model_gch_l`). |
| **Jensen hierarchies with a predicate and the Dodd–Jensen core model** | Over ZF, the [Jensen hierarchy with a set predicate](YesMetaZFC/SetTheory/InnerModel/Jensen/PredicateModel.lean) yields a model of ZFC. Over ZFC, the [Dodd–Jensen core model](YesMetaZFC/SetTheory/InnerModel/DoddJensen/README.md) satisfies ZFC. If no inner model has a measurable cardinal, the core model also satisfies GCH, covers sets of ordinals and computes successors of singular cardinals correctly. |
| **Uniform local $\Sigma_1$ well-order & condensation** | Defines a single parameter-free $\Sigma_1/\Delta_1$ formula well-ordering every nonempty $J_\alpha$ level as an initial segment of the global Jensen order without assuming level admissibility (`jh_order_model_l`); proves $\Sigma_1$ condensation onto unique $J_\beta$ levels with height injections $\beta \hookrightarrow X$ (`jc_bounded_condensation_l`). |
| **Admissible computation & `setfn!` DSL** | Provides the C-style `setfn!` macro, bidirectional compilation between $\Delta_0$ decisions / $\Sigma_1$ verifiers and rudimentary programs, and equivalence between $\Delta_1$ definability and total $J$-search programs over $\mathrm{KPi} + V=L$ (`cd_equiv_l`). |
| **Relative constructibility & canonical $L(\mathbb{R})$** | Constructs the relative Jensen hierarchy over $\mathrm{TC}(\{\mathbb{R}\})$ in $\mathrm{ZF}$, proving $L(\mathbb{R}) \models \mathrm{ZF}$ while preserving all ordinals and reals (`lr_model_zf_l`), along with Choice over well-ordered transitive seeds (`la_wellordered_seed_choice_l`). |
| **$\mathrm{OD}/\mathrm{HOD}$, parameterized variants & forcing** | Formalizes $\Sigma_2$ definitions and canonical ordinal-code well-orders in $\mathrm{ZF}$; proves $\mathrm{HOD}[A] \models \mathrm{ZFC}$, $\mathrm{HOD}(A) \models \mathrm{ZF}$, and $\mathrm{HOD}^{\mathcal{M}[U]} \subseteq e[\mathrm{HOD}^{\mathcal{M}}]$ under weakly homogeneous $\mathrm{OD}$ (or $\mathrm{OD}[A]$) forcing (`whom_hod_comparison_l`). |
| **Choice-free EM term models & indiscernibles** | Normalizes measurable ultrafilters in $\mathrm{ZF}+\mathrm{DC}$; proves internal finite-arity Ramsey homogenization ([FiniteRamsey](YesMetaZFC/SetTheory/LargeCardinal/Cardinals/FiniteRamsey.lean)), simultaneous all-formula indiscernibles, choice-free weak-Skolem EM blueprint quotients along arbitrary ordinal segments (`bp_ordinal_family_l`), and two-club blueprint uniqueness in $\mathrm{ZF}$ ([EM.lean](YesMetaZFC/Model/SetTheory/EM.lean)). |

---

### 4. Large Cardinals, Iteration Trees, and Determinacy in $L(A,\mathbb R)$

[Formal derivation `wd_ub_lar_ad_plus_dc_d`](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LRealPlus.lean) · [Proof outline](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/README.md) · [Large cardinals](YesMetaZFC/SetTheory/LargeCardinal/README.md)

> Over $\mathrm{ZFC}$, a strictly increasing $\omega$-sequence of Woodin cardinals with a measurable cardinal above it implies $L(A,\mathbb R)\models\mathrm{AD}^+ + \mathrm{DC}$ for every universally Baire set $A\in\Gamma^\infty$. The model-theoretic result `wd_gamma_lar_ad_plus_dc_l` allows externally ill-founded models. Taking $A=\varnothing$ gives `wd_lr_ad_plus_dc_d`.

**Full dependent choice.** For each $A\subseteq\mathbb R$, [`lar_dc_internal_d`](YesMetaZFC/SetTheory/InnerModel/Relative/LarDC.lean) proves in ZF that $\mathrm{DC}_{\mathbb R}$ and full DC are equivalent inside $L(A,\mathbb R)$. [`lar_dc_d`](YesMetaZFC/SetTheory/InnerModel/Relative/LarDC.lean) gives DC in all these models from ZFC alone. The exact background hypothesis is given by [`dcr_iff_lar_dc_d`](YesMetaZFC/SetTheory/InnerModel/Relative/LarDCExact.lean).

$$
\mathrm{ZF}\vdash\quad \mathrm{DC}_{\mathbb R}
\ \longleftrightarrow\ \forall A\subseteq\mathbb R\ \bigl(L(A,\mathbb R)\models\mathrm{DC}\bigr).
$$

A [corollary](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/BoundedPlus.lean) fixes a single Woodin cardinal $\delta$ independently of $A$. It suffices that two trees project to $A$ and its complement in the ground model and that $\operatorname{Col}(\omega,\delta)$ forces their projections to cover all reals.

The [three clauses of AD⁺](YesMetaZFC/SetTheory/Descriptive/Game/ADPlusCriteria.lean) are dependent choice for reals, an $\infty$-Borel code for each set of reals, and determinacy for continuous preimages in games on nonzero ordinals below $\Theta$. The strengthening reuses the [AD proof](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LReal.lean).
1. **Short extenders & internal ultrapowers**: Unbounded measurables below a Woodin cardinal, finite-support short extender systems, internal Łoś's theorem, and well-foundedness of direct limits under $\mathrm{ZF} + \mathrm{DC}$ (`ep_limit_wf_l`, `woodin_extender_l`).
2. **Iteration trees and elementary return.** Two-step copying and full $P_n$ predecessor histories yield [`It_pnice_d.copyable_l`](YesMetaZFC/SetTheory/LargeCardinal/Iteration/CopyTree.lean) for nice trees. Given an elementary map from a countable transitive root into a rank segment, [`it_copyable_return_l`](YesMetaZFC/SetTheory/LargeCardinal/Iteration/NiceReturn.lean) produces a cofinal well-founded branch and a return factor (Neeman, Theorem 2.3). See [`it_nice_weakly_iterable_l`](YesMetaZFC/SetTheory/LargeCardinal/Iteration/Weak.lean) for $\omega_1$-weak iterability (Corollary 2.4).
3. **Elastic types, three-stage auxiliary closed games & twin-tree determinacy**: $V_\nu$ satisfaction coded inside $V_{\nu+1}$, one-step stretching of elastic types (Neeman 3.22–3.23), instantiation of Gale–Stewart closed determinacy to the seven-rule type game, and twin-tree determinacy over $\mathrm{Col}(\omega,\delta)$ (`td_determinacy_l`).
4. **Universally Baire predicates and real absorption**. A continuous reading map on a space of filters gives a symmetric name for the predicate. Both query-tree absorption and the normal measure iteration recover the trace $A\cap\mathbb R^*[H]$. Once the final model is tall enough, transferring the real that codes the winning strategy rules out the original counterexample.
5. **From AD to AD⁺ for the given predicate.** A two-sided query selects a putative counterexample. The [second proof](markdown/LAR_AD_PLUS_BASIS.md) builds two semiscales for that payoff and its complement, codes their comparisons into one parameter together with $A$, and recovers the required code and strategies by downward transfer.
6. **Full DC.** For each real parameter, choose the least ordinal code that defines a legal successor, when such a code exists. Encoding finite histories of real parameters by reals lets us apply dependent choice for reals. The [equivalence in ZF](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/LarPlus.lean) yields the joint conclusion from the AD⁺ proof in step 5.

---

### 5. Stationary Towers, $\mathbb{R}^\#$, and Measure-Pool Tree Representations in $L(\mathbb{R})$

See the [Stationary Tower Guide](YesMetaZFC/SetTheory/Stationary/README.md) and [Maximality Proof DAG (Region R)](markdown/PMAX_DAG.md).

- **Full $\mathcal{P}(X)$ stationary tower & common transitive model $P$**: Formalizes full stationary projections, Łoś's theorem for the raw ground-function quotient $N \models \mathrm{ZFC}$, measure-one fully Jónsson reflection ([FullyJonsson](YesMetaZFC/SetTheory/LargeCardinal/Cardinals/FullyJonsson.lean)) yielding $J(m)=m$, and an internal transitive $\mathrm{ZFC}$ model $P$ of height $m$ covering ground $V_m$ and all bounded generic traces ([FullP](YesMetaZFC/SetTheory/Stationary/FullP.lean): `fe_extension_p_l`, [`fe_extension_bounded_l`](YesMetaZFC/SetTheory/Stationary/FullPNames.lean)).
- **Countable stationary tower & two-layer fair-scheduling capture**: Proves without assuming presaturation that the single-Woodin countable tower $\mathbb{Q}_{<\delta}$ has well-founded bounded quotients ([SingleTowerWellFounded](YesMetaZFC/SetTheory/Stationary/SingleTowerWellFounded.lean): `ct_quotient_wf_l`), captures all extension reals, and has tower height $\omega_1$ ([`ct_height_l`](YesMetaZFC/SetTheory/Stationary/SingleTowerHeight.lean)); constructs the SH14 two-layer fair-scheduling capture condition ([CaptureCondition](YesMetaZFC/SetTheory/Stationary/CaptureCondition.lean): `sh14_condition_l`) to obtain simultaneous lower-tower generic restrictions inside $P$, elementary factor direct limits, and full-rank transitive collapses.
- **Real sharps and measured trees.** [`cr_sharp_finish_l`](YesMetaZFC/SetTheory/Stationary/CountableSharpFinish.lean) identifies $B_N=A_H^\#$ by EM collapse and club comparison in a common outer collapse, with accessibility `Acc M.mem W` for the ground rank segment. Given an increasing Woodin sequence, two Woodin coordinates below its first term and a measurable $m$ above the sequence, [`cr_sharp_measured_trees_l`](YesMetaZFC/SetTheory/Stationary/CountableSharpMeasuredTrees.lean) also requires `Acc M.mem m`. Under the stated completeness bounds, [`cr_lr_template_trees_l`](YesMetaZFC/SetTheory/Stationary/CountableSharpTemplateTrees.lean) uses one countable pool of measures for complementary representations of sets of reals in $L(\mathbb R)$ and relative $HC$ templates. The completeness bound controls [complementarity under small forcing](YesMetaZFC/SetTheory/LargeCardinal/Demand/MeasureProjectionForcing.lean).

---

### 6. Woodin's $\mathbb{P}_{\max}$ Forcing, $L(\mathcal{P}(\omega_1)) \models \mathrm{ZFC}$, and $\Pi_2$-Maximality

Main entry points: [`co_pmax_max_l` / `co_pmax_max_local_l`](YesMetaZFC/SetTheory/Pmax/Closure/WitnessForced.lean), [`co_pmax_max_forced_l`](YesMetaZFC/SetTheory/Pmax/Closure/WitnessMaximality.lean), [`co_pmax_zfc_lr_l`](YesMetaZFC/SetTheory/Pmax/Closure/ExtensionChoice.lean) · See [PMAX_MAXIMALITY.md](markdown/PMAX_MAXIMALITY.md) and [PMAX_DAG.md](markdown/PMAX_DAG.md)

> **Theorem (Structure of $\mathbb{P}_{\max}$ and $\Pi_2$-Maximality from Local Large Cardinals)**: Let $\mathcal{M}$ be an externally well-founded (`WellFounded M.mem`) model of $\mathrm{ZFC}$ with internal ordinals $\Lambda < m$ such that $\Lambda$ is a limit of Woodin cardinals and $m$ is measurable. Then the $\mathbb{P}_{\max}$ poset in the canonical inner model $L(\mathbb{R})$ satisfies:
> 1. **$\omega$-closure, no new reals, and full $\mathrm{ZFC}$**: $\mathbb{P}_{\max}$ is $\omega$-closed and $\omega$-distributive in $L(\mathbb{R})$. Every generic extension $E = L(\mathbb{R})[G]$ preserves $\omega$, regular $\omega_1$, Baire space, and all of $HC$, satisfies the canonical function axiom $\psi_{\mathrm{AC}}$ (yielding an injection $\mathcal{P}(\omega_1) \hookrightarrow \omega_2$), and satisfies $E = L(\mathcal{P}(\omega_1))$ with **$E \models \mathrm{ZFC}$**.
> 2. **$H(\omega_2)$ synthesis & exact $\mathrm{NS}_{\omega_1}$ identification**: Every subset of $\omega_1$ and every element of $H(\omega_2)$ in $E$ arises via the generic terminal leg of a condition in $G$, and the union of terminal condition ideals equals the true nonstationary ideal $\mathrm{NS}_{\omega_1}$ of $E$.
> 3. **$\Pi_2$-maximality with arbitrary $A \in L(\mathbb{R})$ and $\mathrm{NS}_{\omega_1}$**: For any $A_0 \in \mathcal{P}(\mathbb{R}) \cap L(\mathbb{R})$ and any forcing poset of rank $< \Lambda$, if some nonzero condition forces the bounded witness matrix in the expanded language $\{ \in, \mathrm{NS}_{\omega_1}, A^H \}$ (under the complementary-tree reinterpretation), then every $L(\mathbb{R})[G]$ satisfies the corresponding $\Pi_2$ statement $\forall x \in H(\omega_2)\,\exists y \in H(\omega_2)\,\psi(x,y)$ relative to its own true $\mathrm{NS}_{\omega_1}$ and $j(A_0)$.

Key infrastructure spans cross-background condition and order absoluteness (`ConditionAbsolute`, `OrderAbsolute`), measure-guided synchronized hull collapse and non-analytic height checks (`Pmax/Hull`), full-length generic iteration lifting and minimal-bad-iteration well-foundedness (`Pmax/Iteration`), $HC(A)$-elementarity along iterations (`HCElementarity`), Ulam-scheduled name absorption and ideal trace identification ([GenericIdealTrace](YesMetaZFC/SetTheory/Pmax/Closure/GenericIdealTrace.lean)), real-sharp critical-point clubs and paired scheduling ([CriticalPairedAxiom](YesMetaZFC/SetTheory/Pmax/Closure/CriticalPairedAxiom.lean)), and countable reflection of small forcing witnesses with ground re-preparation (`WitnessForceReflection`, `WitnessDenseLR`).

---

### 7. Woodin's $\Omega$-Logic, the Gitman–Hamkins Multiverse, and the Multi-Multiverse

See the [$\Omega$-Logic Guide](YesMetaZFC/Model/SetTheory/OmegaLogic/README.md) and [Multiverse Guide](YesMetaZFC/Model/SetTheory/Multiverse/README.md).

- **Woodin's $\Omega$-Logic: Boolean Forcing Semantics, Noncompactness, and Set-Forcing Invariance** ([YesMetaZFC/Model/SetTheory/OmegaLogic.lean](YesMetaZFC/Model/SetTheory/OmegaLogic.lean)):
  - **Rank satisfaction & generic criterion**: Defines universal satisfaction of coded theories in cumulative rank levels $V_\alpha$ (`Ol_rank_d`) and Boolean-valued $\Omega$-consequence (`Ol_valid_d`) inside arbitrary $\mathrm{ZF}$ ground models, proving equivalence over countable ground models with preservation across actual set-generic extensions via principal regular-open interval completions (`ol_valid_generic_l`, `ol_generic_valid_l`).
  - **Internal noncompactness & upward preservation**: Over any pure **$\mathrm{ZF}$** model (without Choice or external countability/well-foundedness), constructs an eventual successor theory true in $V_{\omega+\omega}$ and a five-instruction limit-rank sentence refuting compactness internally ([Noncompactness](YesMetaZFC/Model/SetTheory/OmegaLogic/Noncompactness.lean): `ol_noncompact_l`), and proves via two-step extension composition that $\Omega$-validity is preserved upward under arbitrary set forcing ([Preservation](YesMetaZFC/Model/SetTheory/OmegaLogic/Preservation.lean): `ol_valid_forces_l`, `ol_valid_extension_l`).
  - **Woodin's $\Omega$-Forcing Invariance Theorem**: Over any model of $\mathrm{ZFC}$ with an internal proper class of Woodin cardinals, combines full stationary tower absorption of small poset generics (`ft_absorb_l`), Woodin-height full-tower transitive collapse ([FullWoodin](YesMetaZFC/SetTheory/Stationary/FullWoodin.lean): `fe_woodin_p_l`), and inaccessible rank-cut counterexample reflection to prove that **every set-forcing extension agrees with the ground model on $\Omega$-consequence** ([ForcingTheorem](YesMetaZFC/Model/SetTheory/OmegaLogic/ForcingTheorem.lean): `ol_from_forces_l`, `ol_forcing_l`).
- **Generic Multiverse, Gitman–Hamkins Axioms, Class-Collapse Obstruction, and the Multi-Multiverse** ([YesMetaZFC/Model/SetTheory/Multiverse.lean](YesMetaZFC/Model/SetTheory/Multiverse.lean)):
  - **Generic multiverse & Gitman–Hamkins Model Existence Theorem**: Formalizes the ground-generated generic multiverse with one-step $\mathrm{CH}$ / $\neg\mathrm{CH}$ splitting (`gm_ch_split_l`) and all **eight Gitman–Hamkins multiverse axioms** (`Mv_axioms_d`: realizability, set forcing, $\mathrm{ZFC}$-preserving definable class forcing, countability, $\omega$-ill-foundedness mirage, weak/strong reverse ultrapowers, and reverse elementary embeddings). Assuming `Consistent ZFC`, proves that externally countable computably saturated models of $\mathrm{ZFC}$ in the small-graph ambient background satisfy all eight axioms ([Multiverse/Existence](YesMetaZFC/Model/SetTheory/Multiverse/Existence.lean): `gh_model_exists_l`), via tail-ultrapower elementary hulls, nonstandard $\omega$ chain types, internal truth-table observer saturation, countable transitive rank copies, and pointed back-and-forth isomorphisms over shared standard systems.
  - **Unrestricted class-forcing refutation & Multi-Multiverse existence**: Explicitly constructs the definable class collapse $\mathop{\mathrm{Col}}\nolimits(\omega, V^M)$ over any $\mathrm{ZF}$ world $M$ and proves that omitting $\mathrm{ZFC}$-preservation (as literally stated in Yang Ruizhi's Def. 1.1(4)) destroys $\mathcal{P}(\omega)$ in every generic extension with $\Delta_0$-separation ([ClassForcingObstruction](YesMetaZFC/Model/SetTheory/Multiverse/ClassForcingObstruction.lean): `mv_collapse_bad_poset_l`), leaving no model for the literal axioms; once $\mathrm{ZFC}$-preservation is restored on both layers (`Mm_axioms_d`), compiles all eight axioms into a single first-order observer certificate and uses nonstandard overspill of finite theory fragments inside a pointed observer $N$ to construct a **self-observing multi-multiverse model** ([IteratedExistence](YesMetaZFC/Model/SetTheory/Multiverse/IteratedExistence.lean): `mm_model_exists_l`).

---

### 8. Choice-Free Descriptive Set Theory, Arithmetic & Reverse Mathematics, and Tactics

- **Choice-free Descriptive Set Theory & Infinite Games** ([YesMetaZFC/SetTheory/Descriptive.lean](YesMetaZFC/SetTheory/Descriptive.lean)): Aside from closed-game determinacy (which uses object-theory $\mathrm{ZFC}$), all core theorems are formalized internally in **pure $\mathrm{ZF}$** without $\mathrm{AC}_\omega$ or regularity of $\omega_1$:
  - **Baire & Cantor spaces**: Countable clopen bases, prefix ultrametric completeness, Hausdorff separation, absence of isolated points, compactness of Cantor space, and pruned-tree representations of closed sets (`baire_cantor_complete_compact_l`).
  - **Borel codes & canonical rank**: Well-founded labelled tree codes, transfinite Borel hierarchy $\Sigma^0_\alpha / \Pi^0_\alpha$, and unique internal countable Borel rank (`bsr_exists_l`).
  - **Suslin's theorem & the Perfect Set Theorem**: Explicit Borel separation codes for disjoint analytic sets, **Suslin's theorem ($\Delta^1_1 = \mathrm{Borel}$)** including relative subspaces (`suslin_l`), and the choice-free **Perfect Set Theorem** for analytic and coded Borel sets (`an_perfect_l`, `borel_perfect_l`).
  - **Projective hierarchy & closed determinacy**: Boldface $\Sigma^1_n, \Pi^1_n, \Delta^1_n$ along internal $\omega$ (including nonstandard levels), universal sets, and strict hierarchy growth (`projective_strict_l`); Gale–Stewart closed determinacy over arbitrary set alphabets in $\mathrm{ZFC}$ (`cg_closed_det_l`).
- **Arithmetic, Nonstandard Models & Reverse Mathematics**: Formalizes $\mathrm{Q}$, $\mathrm{I}\Sigma_1$, $\mathrm{PA}$, $\mathrm{RCA}_0$, $\mathrm{WKL}_0$, $\mathrm{ACA}_0$, and $\mathrm{Z}_2$ with Gödel $\beta$ coding and primitive-recursive representation; proves relative first-order conservativity of $\mathrm{RCA}_0 / \mathrm{I}\Sigma_1$ and $\mathrm{ACA}_0 / \mathrm{PA}$, two-sided independence of $\mathrm{WKL}_0$ and injective-range comprehension, Turing-ideal / Scott-set / jump-ideal classifications of $\omega$-models, and **Tennenbaum's theorem** (for both addition and multiplication), **Friedman's proper initial-segment embedding theorem**, and **Scott's standard-system realization theorem** for countable nonstandard models of $\mathrm{PA}$ (`YesMetaZFC.Logic.Arithmetic`, `YesMetaZFC.Model.Arithmetic`; see [ARITHMETIC_STATUS.md](markdown/ARITHMETIC_STATUS.md)).
- **[Mathematical syntax and tactics](YesMetaZFC/Tactic/README.md)** let definitions and theorems share parameter types with `defₛ` and `theoremₛ`. Use `haveₛ` to infer local conclusions from evidence, `letₛ` for nested set constructions and chains of maps inside a model, and `obtainₛ` to name witnesses and their proofs explicitly. Import `YesMetaZFC.Tactic` for the shared entry point.
- **[Diagram chasing and model transfer](YesMetaZFC/Tactic/README.md#交换图与逐点追踪)**　Use `chaseₛ [diag]` to prove that a diagram commutes or that two function graphs agree. Use `transferₛ along [g, f]` to transport a formula first along `f`, then along `g`. Build assignments with `envₛ` and check their coordinates with `rowₛ`.
- **Lightweight derivation tactics** in `YesMetaZFC.Tactic` cover [theorem argument inference](YesMetaZFC/Tactic/Balance.lean) (`balance`), propositional Hilbert derivation (`derive_prop`), free-variable closure verification, theory inclusion, and finite axiom-basis assembly (see [PROVER_SPLIT.md](markdown/PROVER_SPLIT.md)).

---

## Shallow reflection prototype

**Shallow reflection is a prototype tactic for AI agents working in downstream projects that use YesMetaZFC.** It bridges native Lean proofs into first-order models of set theory. For supported theorems from mathlib or your own project, the tactic infers set and function graph interpretations, parameters and sufficient axioms from the theorem name.

After [adding the optional MathlibBridge package](MathlibBridge/README.md#安装与构建), an agent can obtain an internal inverse graph for a bijection under KP.

```lean
import YesMetaZFCMathlib

shallowₛ Function.bijective_iff_has_inverse within KP
#check bijective_iff_has_inverse_model_l
#check bijective_iff_has_inverse_derives_m
```

Use `#shallowₛ` to preview the interpretation and `reflectₛ` to solve a local goal in an existing model. Existential conclusions require a proof that the model can supply the witnesses. See the [tactic guide](YesMetaZFC/Tactic/Shallow/README.md) and [executable examples](MathlibBridge/Examples.lean). The main library builds without mathlib.

## Documentation & Architecture Guide

The [source map](YesMetaZFC/README.md) lists entry points and topic guides. The [`markdown/`](markdown/) directory contains mathematical outlines, proof boundaries and engineering notes.

| Topic / Task | Start Here |
| --- | --- |
| Complete index of formalized theorems, entry points, and exact hypotheses | [TROPHIES.md](markdown/TROPHIES.md) |
| General model theory, Zermelo tree model, small-graph & Boolean-valued models, internal satisfaction | [Model/README.md](YesMetaZFC/Model/README.md) · [Internal/README.md](YesMetaZFC/Model/SetTheory/Internal/README.md) |
| Forcing, CH/AC independence, proper forcing, transfinite iterations, and precipitous ideals | [Forcing/README.md](YesMetaZFC/Model/Forcing/README.md) · [ITERATION.md](YesMetaZFC/Model/Forcing/ITERATION.md) · [Ideal/README.md](YesMetaZFC/SetTheory/Ideal/README.md) |
| Jensen's $J/L$, `setfn!` DSL, $\mathrm{OD}/\mathrm{HOD}$, forcing comparisons, and EM indiscernibles | [InnerModel/README.md](YesMetaZFC/SetTheory/InnerModel/README.md) · [EM/README.md](YesMetaZFC/Model/SetTheory/EM/README.md) |
| Woodin cardinals, iteration trees, and determinacy in $L(A,\mathbb R)$ for universally Baire $A$ | [Large cardinals](YesMetaZFC/SetTheory/LargeCardinal/README.md) · [Proof outline](YesMetaZFC/SetTheory/LargeCardinal/Determinacy/README.md) · [The empty predicate](markdown/LR_AD.md) |
| Full & countable stationary towers, $\mathbb{R}^\#$, and measure-pool tree production in $L(\mathbb{R})$ | [Stationary/README.md](YesMetaZFC/SetTheory/Stationary/README.md) · [PMAX_REPRESENTATION.md](markdown/PMAX_REPRESENTATION.md) |
| Woodin's $\mathbb{P}_{\max}$, $\mathrm{MA}_{\omega_1}$ preparation, $L(\mathcal{P}(\omega_1)) \models \mathrm{ZFC}$, and $\Pi_2$-maximality | [Pmax source guide](YesMetaZFC/SetTheory/Pmax/README.md) · [PMAX_MAXIMALITY.md](markdown/PMAX_MAXIMALITY.md) · [PMAX_DAG.md](markdown/PMAX_DAG.md) · [PMAX_CLOSURE.md](markdown/PMAX_CLOSURE.md) |
| Woodin's $\Omega$-logic, generic multiverse, Gitman–Hamkins multiverse, and multi-multiverse | [OmegaLogic/README.md](YesMetaZFC/Model/SetTheory/OmegaLogic/README.md) · [Multiverse/README.md](YesMetaZFC/Model/SetTheory/Multiverse/README.md) |
| Natural-number proof certificates, AST self-quotation, definitional elimination, and axiom audit | [NAT_DECODING.md](markdown/NAT_DECODING.md) · [ELIMINATION.md](markdown/ELIMINATION.md) · [UNIFIED_VERIFICATION.md](markdown/UNIFIED_VERIFICATION.md) |
| Frontier research notes & design blueprints (ZFL cut-elimination, `TeleKernel`) | [ZFL_DESCENT.md](markdown/ZFL_DESCENT.md) · [TELE_EXTENDER_KERNEL.md](markdown/TELE_EXTENDER_KERNEL.md) |
| Reusable proof interfaces, performance diagnostics, and naming / engineering conventions | [ENGINEERING.md](markdown/ENGINEERING.md) · [AGENTS.md](markdown/AGENTS.md) · [ProofNaming.md](markdown/ProofNaming.md) |

*(Note: Most in-depth technical guides in `markdown/` are currently written in Chinese, with direct links to the corresponding Lean declarations.)*

---

## Build & Prebuilt Caches

The project is pinned to **Lean 4.37.1** (see [lean-toolchain](lean-toolchain)).

### 1. Download Prebuilt Caches (Recommended)

CI publishes per-commit build caches for Linux x86-64 and ARM64 only. On either architecture, install the Lean toolchain and Python 3.11+, then run the following commands from the repository root.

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

# Build every module in the main package (requires Python 3.11+)
python scripts/lean_cache.py build
# Share ordered import prefixes within a build of related modules
python scripts/lean_cache.py build --reuse --scope YesMetaZFC.SetTheory.Pmax.Iteration
```

The full-source build covers `YesMetaZFC.lean` and every Lean source file under `YesMetaZFC/`, including modules outside the root import graph such as Pmax. For the separate `HerbrandCollection` Lake package under `temp/`, see the [standalone build instructions](markdown/RESTORE.md#独立工程).

Standard builds automatically load the shared proof search library. The optional `--reuse` mode shares import prefixes within a single Lake build. Omit `--scope` to cover the main package. The shell wrapper `bash scripts/check-all.sh` also supports these flags.

To also compile and verify native targets and libraries, append `--native` (`python scripts/lean_cache.py build --native` or `bash scripts/check-all.sh --native`).

---

## Get Involved & License

Contributions—such as English documentation, focused entry-point guides, reusable model and coding interfaces, and improvements to proof automation or checking performance—are welcome via [GitHub Issues](https://github.com/lanxinge/YesMetaZFC/issues).

Original project code and accompanying documentation are licensed under the [Apache License 2.0](LICENSE). See [NOTICE](NOTICE) for attribution. Separately identified third-party material retains its original license.
