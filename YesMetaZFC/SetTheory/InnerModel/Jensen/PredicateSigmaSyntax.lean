import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRudimentary

/-! # 带谓词语言的有界式和 Σ₁ 初等性

成员与谓词分别由非对角成员边和对角边解释。`pr_cut_m` 是有界缩写
“两个集合在谓词下取交”。Σ₁ 证书只允许在有界矩阵前加有限个存在量词。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

noncomputable def pr_some_m {n} (s : Term n) (p : Formula 1 (n+1)) : Formula 1 n :=
  .existsE (.conj (pr_mem_m .newest s.weaken) p)

inductive Pr_delta_d : {n : Nat} → Formula 1 n → Prop where
  | pure {n} {p : Formula 1 n} : p.IsDelta0 → Pr_delta_d (pr_base_m p)
  | predicate {n} (x : Term n) : Pr_delta_d (.mem x x)
  | member {n} (x y : Term n) : Pr_delta_d (pr_mem_m x y)
  | neg {n} {p : Formula 1 n} : Pr_delta_d p → Pr_delta_d (.neg p)
  | conj {n} {p q : Formula 1 n} : Pr_delta_d p → Pr_delta_d q → Pr_delta_d (.conj p q)
  | disj {n} {p q : Formula 1 n} : Pr_delta_d p → Pr_delta_d q → Pr_delta_d (.disj p q)
  | imp {n} {p q : Formula 1 n} : Pr_delta_d p → Pr_delta_d q → Pr_delta_d (.imp p q)
  | iff {n} {p q : Formula 1 n} : Pr_delta_d p → Pr_delta_d q → Pr_delta_d (.iff p q)
  | all {n} (s : Term n) {p : Formula 1 (n+1)} : Pr_delta_d p → Pr_delta_d (pr_all_m s p)
  | some {n} (s : Term n) {p : Formula 1 (n+1)} : Pr_delta_d p → Pr_delta_d (pr_some_m s p)

theorem Pr_delta_d.cut {n} (x y : Term n) : Pr_delta_d (pr_cut_m x y) :=
  .conj (.all y (.conj (.member _ _) (.predicate _))) (.all x (.imp (.predicate _) (.member _ _)))

inductive Pr_sigma1_d : {n : Nat} → Formula 1 n → Prop where
  | bounded {n} {p : Formula 1 n} : Pr_delta_d p → Pr_sigma1_d p
  | existsE {n} {p : Formula 1 (n+1)} : Pr_sigma1_d p → Pr_sigma1_d (.existsE p)

structure Spred_s0map_d {X Y : M.Domain} (c R d S j : M.Domain)
    (hx : Smdl_d I c X R) (hy : Smdl_d I d Y S) : Prop where
  inject : M.IsSetInjectionFromTo I j X Y
  source : ∀ {n} (p : Formula 1 n), p.FreeClosed → Pr_delta_d p →
    ∀ (ρ : Env (smdl_structure_l I (R := R) hx.2.1) n)
      (η : Env (smdl_structure_l I (R := S) hy.2.1) n),
      (∀ i, M.PairMember I (ρ.bound i).val (η.bound i).val j) →
      (Formula.satisfies ρ p ↔ Formula.satisfies η p)

structure Spred_s1map_d {X Y : M.Domain} (c R d S j : M.Domain)
    (hx : Smdl_d I c X R) (hy : Smdl_d I d Y S) : Prop where
  inject : M.IsSetInjectionFromTo I j X Y
  source : ∀ {n} (p : Formula 1 n), p.FreeClosed → Pr_sigma1_d p →
    ∀ (ρ : Env (smdl_structure_l I (R := R) hx.2.1) n)
      (η : Env (smdl_structure_l I (R := S) hy.2.1) n),
      (∀ i, M.PairMember I (ρ.bound i).val (η.bound i).val j) →
      (Formula.satisfies ρ p ↔ Formula.satisfies η p)

theorem Spred_s1map_d.s0_l {X Y c R d S j : M.Domain} {hx : Smdl_d I c X R} {hy : Smdl_d I d Y S}
    (h : Spred_s1map_d I c R d S j hx hy) : Spred_s0map_d I c R d S j hx hy :=
  ⟨h.inject,fun p hp hd => h.source p hp (.bounded hd)⟩

/-- 有界初等图把 Σ₁ 式的源见证逐个送到目标。 -/
theorem Spred_s0map_d.sigma1_forward_l {X Y c R d S j : M.Domain}
    {hx : Smdl_d I c X R} {hy : Smdl_d I d Y S} (f : Spred_s0map_d I c R d S j hx hy)
    {n} {p : Formula 1 n} (hp : Pr_sigma1_d p) :
    p.FreeClosed → ∀ (ρ : Env (smdl_structure_l I (R := R) hx.2.1) n)
      (η : Env (smdl_structure_l I (R := S) hy.2.1) n),
      (∀ i, M.PairMember I (ρ.bound i).val (η.bound i).val j) →
      Formula.satisfies ρ p → Formula.satisfies η p := by
  induction hp with
  | bounded hp =>
    intro cp ρ η rep h
    balance [Iff.mp _ h, f.source]
  | existsE _ ih =>
    intro cp ρ η rep h
    obtain_dep ⟨x, hx'⟩ := (Formula.satisfies_exists_iff ..).mp h
    obtain_dep ⟨y, hy', xy⟩ := f.inject.1.2.2 x.val x.property
    exact (Formula.satisfies_exists_iff ..).mpr
      ⟨⟨y, hy'⟩, ih cp (ρ.push x) (η.push ⟨y,hy'⟩) (Fin.cases xy rep) hx'⟩

def Spred_s1_emb_d (X A Y B j : M.Domain) : Prop := ∃ c R d S,
  ∃ hx : Spred_d I c X A R, ∃ hy : Spred_d I d Y B S, Spred_s1map_d I c R d S j hx.1 hy.1

structure Spred_s1sub_d {X R Y S c d : M.Domain} (sub : Ssub_d I c d X R Y S) : Prop where
  source : ∀ {n} (p : Formula 1 n), p.FreeClosed → Pr_sigma1_d p →
    ∀ (ρ : Env (smdl_structure_l I (R := R) sub.source.2.1) n)
      (η : Env (smdl_structure_l I (R := S) sub.target.2.1) n),
      (∀ i, (ρ.bound i).val = (η.bound i).val) →
      (Formula.satisfies ρ p ↔ Formula.satisfies η p)

theorem spred_s1_of_emb_l (Z : M.Models ZF) {ω X A Y B j : M.Domain} (hw : M.IsOmega ω)
    (he : Spred_emb_d I ω X A Y B j) : Spred_s1_emb_d I X A Y B j := by
  obtain_dep ⟨c, R, d, S, hx, hy, hj⟩ := he
  exact ⟨c, R, d, S, hx, hy, hj.1, fun p hp _ ρ η same => smap_source_l I Z hw hx.1 hy.1 hj p hp ρ η same⟩

theorem spred_s1sub_of_selem_l (Z : M.Models ZF) {ω X R Y S c d : M.Domain} (hw : M.IsOmega ω)
    (sub : Ssub_d I c d X R Y S) (he : Selem_d I ω c d) : Spred_s1sub_d I sub :=
  ⟨fun p hp _ ρ η same => selem_source_l I Z hw sub he p hp ρ η same⟩

/-- 遗忘谓词后的 Σ₁ 见证接口。 -/
theorem spred_s1sub_membership_l (h : M.Models KP) {c d U A R X S : M.Domain}
    (hm : Spred_d I c U A R) (hs : Ssub_d I c d U R X S) (he : Spred_s1sub_d I hs) : S1_sub_d X U := by
  obtain ⟨B, hb, _⟩ := spred_sub_l I h hm hs
  refine ⟨hs.subset, hs.target.2.1.elim (fun x hx => ⟨⟨x, hx⟩⟩), ?_⟩
  intro hX hU n φ ρ η eq
  let p : Definitional.ClosedFormula coreSignature 1 n := .existsE φ.code
  let q : Formula 1 n := .existsE (pr_base_m φ.code.erase)
  have heq : q = spred_core_l (source_core_l p.erase) := by
    simp only [q, p, Definitional.ClosedFormula.erase, source_core_l, spred_core_l, pr_base_m]
  have left := (spred_core_sat_l I h hb hX (source_core_l p.erase) ρ).trans (source_core_sat_l p.erase ρ)
  have right := (spred_core_sat_l I h hm hU (source_core_l p.erase) η).trans (source_core_sat_l p.erase η)
  have hq : Pr_sigma1_d q := .existsE (.bounded (.pure φ.delta0))
  have el := he.source q (heq.symm ▸ spred_core_closed_l _ (source_core_closed_l p.erase p.closed)) hq
    ⟨η.bound, η.free⟩ ⟨ρ.bound, ρ.free⟩ (fun i => (eq i).symm)
  rw [heq] at el
  exact (Definitional.ClosedFormula.denote_iff p ρ).trans
    (left.symm.trans (el.symm.trans (right.trans (Definitional.ClosedFormula.denote_iff p η).symm)))

/-- 实际坍塌逆图与 Σ₁ 初等包含复合，得到到原结构的 Σ₁ 初等嵌入。 -/
theorem spred_s1sub_collapse_l (Z : M.Models ZF) {ω c d U A R X S : M.Domain} (hw : M.IsOmega ω)
    (hu : M.TransitiveSet U) (hm : Spred_d (kp_pair_l (ZF.modelsKP Z)) c U A R)
    (hs : Ssub_d (kp_pair_l (ZF.modelsKP Z)) c d U R X S) (he : Spred_s1sub_d (kp_pair_l (ZF.modelsKP Z)) hs) :
    let I := kp_pair_l (ZF.modelsKP Z)
    ∃ B D F j, M.TransitiveSet B ∧ Mc_iso_d X B F ∧ Spred_s1_emb_d I B D U A j ∧
      M.IsSetBijectionFromTo I j B X ∧ (∀ x y, M.PairMember I y x j ↔ Rd_entry_d x y F) ∧
      ∀ y, M.mem y D ↔ ∃ x, M.mem x A ∧ Rd_entry_d x y F := by
  let h := ZF.modelsKP Z
  let I := kp_pair_l h
  obtain_dep ⟨B, F, hb, hf, _⟩ := mc_collapse_l (ZF.models_kpi_l Z)
    ((spred_s1sub_membership_l I h hm hs he).extensional_l Z.1 hu)
  obtain ⟨C, hc, cut⟩ := spred_sub_l I h hm hs
  obtain_dep ⟨D, e, T, j, hd, hj, bij, inv, hD⟩ := mc_spred_inverse_l Z hw hc hf
  have preserve : Spred_s1map_d I e T c R j hd.1 hm.1 := by
    refine ⟨⟨hj.1.1.mono_target_l I hs.subset, hj.1.2⟩, fun p hp qs ρ η same => ?_⟩
    have params i : M.mem (η.bound i).val X := hj.1.1.output_mem_of_pairMember (same i)
    obtain ⟨x, hx⟩ := hs.target.2.1
    let ξ : Env (smdl_structure_l I (R := S) hc.1.2.1) _ := ⟨fun i => ⟨(η.bound i).val, params i⟩, fun _ => ⟨x, hx⟩⟩
    exact (smap_source_l I Z hw hd.1 hc.1 hj p hp ρ ξ same).trans
      ((he.source p hp qs ⟨η.bound, η.free⟩ ⟨ξ.bound, ξ.free⟩ (fun _ => rfl)).symm)
  refine ⟨B, D, F, j, hb, hf, ⟨e, T, c, R, hd, hm, preserve⟩, bij, inv, fun y => ?_⟩
  exact (hD y).trans (exists_congr fun x => ⟨fun ⟨hx, hxy⟩ => ⟨((cut x).mp hx).2, hxy⟩,
    fun ⟨hx, hxy⟩ => ⟨(cut x).mpr ⟨(hf.function.bound_l hxy).1, hx⟩, hxy⟩⟩)

end YesMetaZFC.SetTheory.InnerModel
