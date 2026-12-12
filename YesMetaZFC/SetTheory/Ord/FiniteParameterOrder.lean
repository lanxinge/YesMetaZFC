import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.Model.SetTheory.KPInduction
import YesMetaZFC.SetTheory.Ord.OrderType

/-! # 有限序数参数的良序

把降序参数列视作有限序数集。比较由对称差的最大元决定。取最小元时先
最小化首坐标，再删去该坐标，在较低序数上用同一个原公式归纳。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}

set_predicate Op_lt_d / op_lt_m (p q) in M :=
  ⟪∃ b ∈ q, b ∉ p ∧ ∀ a ∈ p, a ∉ q → a ∈ b⟫

theorem Op_lt_d.irrefl_l {p : M.Domain} : ¬ Op_lt_d p p := fun ⟨_, h, no, _⟩ => no h

theorem Op_lt_d.asymm_l (k : M.Models KP) {p q : M.Domain} (ord : ∀ b, M.mem b q → M.IsOrdinal b)
    (h : Op_lt_d p q) : ¬ Op_lt_d q p := by
  rintro ⟨a, ap, aq, g⟩
  obtain_dep ⟨b, bq, bp, f⟩ := h
  exact KP.mem_irrefl_d k b ((ord b bq).transitive a (f a ap aq) b (g b bq bp))

theorem Op_lt_d.trans_l (k : M.Models KP) {δ p q r : M.Domain} (od : M.IsOrdinal δ)
    (sub : M.MemberSubset q δ) (sub' : M.MemberSubset r δ) (h : Op_lt_d p q) (g : Op_lt_d q r) : Op_lt_d p r := by
  classical
  obtain_dep ⟨a, aq, ap, h⟩ := h
  obtain_dep ⟨b, br, bq, g⟩ := g
  have oa := od.mem (sub a aq)
  have ob := od.mem (sub' b br)
  rcases KP.ordinal_trichotomy_l k oa ob with rfl | ab | ba
  · exact (bq aq).elim
  · have bp : ¬ M.mem b p := fun hp => KP.mem_irrefl_d k b (ob.transitive a ab b (h b hp bq))
    exact ⟨b, br, bp, fun t tp tr => (Classical.em (M.mem t q)).elim (fun tq => g t tq tr)
      (fun tq => ob.transitive a ab t (h t tp tq))⟩
  · have ar : M.mem a r := Classical.byContradiction fun hr => KP.mem_irrefl_d k a (oa.transitive b ba a (g a aq hr))
    exact ⟨a, ar, ap, fun t tp tr => (Classical.em (M.mem t q)).elim
      (fun tq => oa.transitive b ba t (g t tq tr)) (fun tq => h t tp tq)⟩

variable (e : Extensional M) in
private set_predicate Op_top_d / op_top_m (p a) in M using e :=
  ⟪a ∈ p ∧ ∀ b ∈ p, b ∈ a ∨ Formula.satisfies_extensionalEq_iff_eq(b, a)⟫

variable (e : Extensional M) in
private set_predicate Op_head_d / op_head_m (B a) in M using e :=
  ⟪∃ p ∈ B, Op_top_d(p, a)⟫

variable (e : Extensional M) in
private set_predicate Op_tail_d / op_tail_m (B a t) in M using e :=
  ⟪∃ p ∈ B, Op_top_d(p, a) ∧ ∀ b, b ∈ t ↔ b ∈ p ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(b, a)⟫

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) in
private set_predicate Op_minimum_d / op_minimum_m (ω δ) in M using I :=
  ⟪KP.ord0_sat_l(δ) → ∀ B, (∃ p, p ∈ B) → (∀ p ∈ B, Finite_d(ω, p) ∧ p ⊆ δ) →
    ∃ p ∈ B, ∀ q ∈ B, Formula.satisfies_extensionalEq_iff_eq(p, q) ∨ Op_lt_d(p, q)⟫

/-- 任意非空实际有限参数族都有降序字典序最小元。 -/
theorem op_least_l (Z : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω δ B : M.Domain} (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (hne : ∃ p, M.mem p B)
    (fam : ∀ p, M.mem p B → Finite_d I ω p ∧ M.MemberSubset p δ) :
    ∃ p, M.mem p B ∧ ∀ q, M.mem q B → p = q ∨ Op_lt_d p q := by
  classical
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let φ : UnarySchema 1 := { code := closedₛ op_minimum_m (𝒞 := 𝒞) (.bound 1) .newest }
  have sat i : φ.denote ρ i ↔ Op_minimum_d I ω i := by
    simp only [φ, schema_read, op_minimum_sat_l I k Z.1]; rfl
  apply (sat δ).mp ((KPi.models_iff_l.mp K).2 φ ρ ?_ δ) od B hne fam
  intro δ ih
  apply (sat δ).mpr
  intro od B hne fam
  by_cases he : ∃ p, M.mem p B ∧ ∀ x, ¬ M.mem x p
  · obtain_dep ⟨p, hp, emp⟩ := he
    refine ⟨p, hp, fun q hq => ?_⟩
    by_cases hn : ∃ x, M.mem x q
    · obtain_dep ⟨b, hb⟩ := hn
      exact .inr ⟨b, hb, emp b, fun a ha => (emp a ha).elim⟩
    · exact .inl (Z.1.eq_of_same_members p q (fun t => iff_of_false (emp t) (fun ht => hn ⟨t, ht⟩)))
  have top p (hp : M.mem p B) : ∃ b, Op_top_d p b :=
    ZF.finite_max_l I Z hw od (fam p hp).1 (fam p hp).2
      (Classical.byContradiction fun no => he ⟨p, hp, fun x hx => no ⟨x, hx⟩⟩)
  let ψ : UnarySchema 1 := { code := closedₛ op_head_m (.bound 1) .newest }
  let η : Env M 1 := ⟨fun _ => B, fun _ => B⟩
  have head i : ψ.denote η i ↔ Op_head_d B i := by
    simp only [ψ, schema_read, op_head_sat_l Z.1]; rfl
  obtain_dep ⟨S, hS⟩ := ZF.separation_exists_d Z ψ η δ
  have memS i := (hS i).trans (and_congr_right fun _ => head i)
  obtain_dep ⟨p₀, hp₀⟩ := hne
  obtain_dep ⟨b₀, t₀⟩ := top p₀ hp₀
  obtain_dep ⟨a, ha, min⟩ := KP.mem_minimal_exists_d k ⟨b₀, (memS b₀).mpr ⟨(fam p₀ hp₀).2 b₀ t₀.1, p₀, hp₀, t₀⟩⟩
  obtain_dep ⟨aδ, p₁, hp₁, t₁⟩ := (memS a).mp ha
  let χ : UnarySchema 2 := { code := closedₛ op_tail_m (.bound 2) (.bound 1) .newest }
  let v := η.push a
  have tail t : χ.denote v t ↔ Op_tail_d B a t := by
    simp only [χ, schema_read, op_tail_sat_l Z.1]; rfl
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet Z a
  obtain_dep ⟨T, hT⟩ := ZF.separation_exists_d Z χ v P
  have memT t : M.mem t T ↔ Op_tail_d B a t := by
    refine ((hT t).trans (and_congr (hP t) (tail t))).trans ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain_dep ⟨p, _, tp, r⟩ := h
    intro b hb
    obtain ⟨bp, ne⟩ := (r b).mp hb
    exact (tp.2 b bp).elim id (fun e => (ne e).elim)
  obtain_dep ⟨t₁', ht₁'⟩ := ZF.erase_set_l Z a p₁
  have tT : ∃ t, M.mem t T := ⟨t₁', (memT t₁').mpr ⟨p₁, hp₁, t₁, ht₁'⟩⟩
  have fT t (ht : M.mem t T) : Finite_d I ω t ∧ M.MemberSubset t a := by
    obtain_dep ⟨p, hp, _, r⟩ := (memT t).mp ht
    exact ⟨ZF.finite_subset_l I Z (fam p hp).1 (fun b hb => ((r b).mp hb).1), (hP t).mp ((hT t).mp ht).1⟩
  obtain_dep ⟨u, hu, least⟩ := (sat a).mp (ih a aδ) (od.mem aδ) T tT fT
  obtain_dep ⟨p, hp, tp, pu⟩ := (memT u).mp hu
  refine ⟨p, hp, fun q hq => ?_⟩
  obtain_dep ⟨b, tq⟩ := top q hq
  have bδ := (fam q hq).2 b tq.1
  rcases od.compare_eq_l Z.1 bδ aδ with e | ba | ab
  · subst b
    obtain_dep ⟨w, qw⟩ := ZF.erase_set_l Z a q
    rcases least w ((memT w).mpr ⟨q, hq, tq, qw⟩) with rfl | ⟨i, iw, iu, low⟩
    · refine .inl (Z.1.eq_of_same_members p q (fun i => ?_))
      by_cases e : i = a
      · exact e.symm ▸ iff_of_true tp.1 tq.1
      · exact ⟨fun h => ((qw i).mp ((pu i).mpr ⟨h, e⟩)).1, fun h => ((pu i).mp ((qw i).mpr ⟨h, e⟩)).1⟩
    · exact .inr ⟨i, ((qw i).mp iw).1, fun hp => iu ((pu i).mpr ⟨hp, ((qw i).mp iw).2⟩),
        fun j jp jq => low j ((pu j).mpr ⟨jp, fun e => jq (e ▸ tq.1)⟩) (fun hw => jq ((qw j).mp hw).1)⟩
  · exact (min b ((memS b).mpr ⟨bδ, q, hq, tq⟩) ba).elim
  · have ob := od.mem bδ
    exact .inr ⟨b, tq.1, fun bp => (tp.2 b bp).elim
      (fun ba => KP.mem_irrefl_d k b (ob.transitive a ab b ba)) (fun eq => KP.mem_irrefl_d k b (eq.symm ▸ ab)),
      fun j jp _ => (tp.2 j jp).elim (ob.transitive a ab j) (fun e => e.symm ▸ ab)⟩

/-- 反向隶属良序的坍塌给出实际的有限降序表。 -/
theorem op_decreasing_l (Z : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω δ P : M.Domain} (hw : M.IsOmega ω) (od : M.IsOrdinal δ) (fin : Finite_d I ω P) (sub : M.MemberSubset P δ) :
    ∃ n f, M.mem n ω ∧ M.IsSetBijectionFromTo I f n P ∧
      ∀ i j a b, M.PairMember I i a f → M.PairMember I j b f → (M.mem i j ↔ M.mem b a) := by
  let k := ZF.modelsKP Z
  let φ : BinarySchema 0 := { code := closedₛ .mem .newest (.bound 1) }
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => P⟩
  obtain_dep ⟨R, rR, hR⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ P
  have read a b : M.PairMember I a b R ↔ M.mem a P ∧ M.mem b P ∧ M.mem b a := by
    refine (hR a b).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
    simp only [φ, schema_read, Formula.satisfies_mem_iff]; rfl
  have order : M.IsSetCodedWellOrder I R P := by
    refine ⟨⟨rR.1, ⟨fun a _ aa => KP.mem_irrefl_d k a ((read a a).mp aa).2.2, ?_⟩, ?_⟩, ?_⟩
    · intro a ha b hb c hc ab bc
      exact (read a c).mpr ⟨ha, hc, (od.mem (sub a ha)).transitive b ((read a b).mp ab).2.2 c ((read b c).mp bc).2.2⟩
    · intro a ha b hb
      rcases od.compare_eq_l Z.1 (sub a ha) (sub b hb) with rfl | ab | ba
      · exact .inl (fun _ => Iff.rfl)
      · exact .inr (.inr ((read b a).mpr ⟨hb, ha, ab⟩))
      · exact .inr (.inl ((read a b).mpr ⟨ha, hb, ba⟩))
    · intro B bP hn
      obtain_dep ⟨a, ha, top⟩ := ZF.finite_max_l I Z hw od (ZF.finite_subset_l I Z fin bP)
        (fun b hb => sub b (bP b hb)) hn
      exact ⟨a, ha, fun b hb => (top b hb).elim (fun ba => .inr ((read a b).mpr ⟨bP a ha, bP b hb, ba⟩))
        (fun e => .inl (e ▸ fun _ => Iff.rfl))⟩
  obtain_dep ⟨n, hn, _⟩ := ZF.wellOrderType_existsUnique Z I order
  have on := hn.isOrdinal Z I order
  obtain_dep ⟨g, hg, ran⟩ := hn
  have funG : M.IsSetFunctionFromTo I g P n := ⟨hg.1, hg.2.1, fun a ha => by
    obtain_dep ⟨b, ab⟩ := (hg.2.1 a).mp ha
    exact ⟨b, (ran b).mpr ⟨a, ab⟩, ab⟩⟩
  have bij : M.IsSetBijectionFromTo I g P n := ⟨⟨funG, hg.isSetInjective Z I order⟩, fun b hb => by
    obtain_dep ⟨a, ab⟩ := (ran b).mp hb
    exact ⟨a, funG.input_mem_of_pairMember ab, ab⟩⟩
  obtain_dep ⟨f, hf, inv⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  obtain_dep ⟨l, hl, p, hp⟩ := fin
  obtain_dep ⟨q, hq⟩ := ZF.exists_compositionInjection Z I hf.1 hp
  have nw : M.mem n ω := by
    rcases KP.ordinal_trichotomy_l k on (hw.isOrdinal k) with eq | lt | gt
    · exact (ZF.omega_not_le_finite_l I Z hw l hl ⟨q, eq ▸ hq⟩).elim
    · exact lt
    · obtain_dep ⟨j, hj⟩ := ZF.exists_inclusionInjection Z I (on.transitive ω gt)
      exact (ZF.omega_not_le_finite_l I Z hw l hl (ZF.exists_compositionInjection Z I hj hq)).elim
  refine ⟨n, f, nw, hf, fun i j a b ia jb => ?_⟩
  have ja := hg.relation_iff_mem Z I order ((inv i a).mp ia) ((inv j b).mp jb)
  exact ja.symm.trans ((read a b).trans ((and_iff_right (hf.1.1.output_mem_of_pairMember ia)).trans
    (and_iff_right (hf.1.1.output_mem_of_pairMember jb))))

end YesMetaZFC.SetTheory
