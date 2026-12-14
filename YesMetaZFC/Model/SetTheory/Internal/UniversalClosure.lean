import YesMetaZFC.Model.SetTheory.Internal.FiniteSource
import YesMetaZFC.Model.SetTheory.Internal.Support
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 全称闭包的内部赋值规格

量化坐标 b 以下的变量后，只固定其余坐标。全部条件均有实际原公式，
供对象 ω 上的归纳使用；b 不要求是外部标准自然数。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate_rule suc_entry := Formula.satisfies_orderedPairMem_iff
set_predicate_rule suc_sfm := sfm_sat_l
set_predicate_rule suc_space := Formula.satisfies_isFunctionSpace_iff
set_predicate_rule suc_sat := ssat_sat_l

set_predicate Senv_tail_d / senv_tail_m (ω b f g) in M using I :=
  ⟪∀ i ∈ ω, i ∉ b → ∀ x, suc_entry(i, x, f) ↔ suc_entry(i, x, g)⟫

/-- 拼接两张真实赋值图：b 内取 g，b 外取 f。 -/
theoremₛ senv_patch_l (hZF : M.Models ZF) {ω X b f g}
    (hf : M.IsSetFunctionFromTo I f ω X) (hg : M.IsSetFunctionFromTo I g ω X)
    (hb : M.MemberSubset b ω) : ∃ h, M.IsSetFunctionFromTo I h ω X ∧
      Senv_agree_d I b g h ∧ Senv_tail_d I ω b f h := by
  classical
  obtainₛ h, hh, spec := ⟪i ∈ ω ↦ x ∈ X | (i ∈ b ∧ ⟨i, x⟩[_] ∈ g) ∨ (i ∉ b ∧ ⟨i, x⟩[_] ∈ f)⟫ using I
  case total =>
    intro i hi
    by_cases h : M.mem i b
    · obtain_dep ⟨x, _, hx⟩ := hg.2.2 i hi
      exact ⟨x, (Or.inl ⟨h, hx⟩)⟩
    · obtain_dep ⟨x, _, hx⟩ := hf.2.2 i hi
      exact ⟨x, (Or.inr ⟨h, hx⟩)⟩
  case unique =>
    intro i _ x y hx hy
    rcases hx with ⟨hi, hx⟩ | ⟨hi, hx⟩ <;>
      rcases hy with ⟨hj, hy⟩ | ⟨hj, hy⟩
    · balance [hg.1.2]
    · exact (hj hi).elim
    · exact (hi hj).elim
    · balance [hf.1.2]
  case bound =>
    exact fun i x _ hx => hx.elim (fun h => hg.output_mem_of_pairMember h.2) (fun h => hf.output_mem_of_pairMember h.2)
  refine ⟨h, hh, fun i x hi => ?_, fun i hi hn x => ?_⟩
  · exact ⟨fun hx => (spec i x).mpr ⟨hb i hi, (Or.inl ⟨hi, hx⟩)⟩,
      fun hx => (((spec i x).mp hx).2).elim And.right (fun h => (h.1 hi).elim)⟩
  · exact ⟨fun hx => (spec i x).mpr ⟨hi, (Or.inr ⟨hn, hx⟩)⟩,
      fun hx => (((spec i x).mp hx).2).elim (fun h => (hn h.1).elim) And.right⟩

set_predicate Sall_d / sall_m (ω b F n r G m k) in M using I :=
  ⟪suc_sfm(ω, m, G) ∧ k ∈ m ∧ ∀ X R E f,
    suc_space(E, ω, X) → f ∈ E → (suc_sat(X, R, E, G, m, k, f) ↔
      ∀ g ∈ E, Senv_tail_d(ω, b, f, g) → suc_sat(X, R, E, F, n, r, g))⟫

end YesMetaZFC.SetTheory.Internal

/-! ## 非标准内部程序的全称闭包及理论的正向保持

在实际原公式上对 ω 归纳，逐坐标追加全称指令。量化到程序的坐标界后，
得到对所有赋值的有效性；因此初等嵌入的目标也满足源的全部内部理论。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ sall_exists_l (hZF : M.Models ZF) {ω F n r b} (hω : M.IsOmega ω)
    (hF : Sfm_d I ω n F) (hr : M.mem r n) (hb : M.mem b ω) : ∃ m G k, Sall_d I ω b F n r G m k := by
  let ρ := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push F).push n).push r
  let φ : UnarySchema 4 := {
    code := closedₛ .existsE (.existsE (.existsE (sall_m (𝒞 := 𝒞) (.bound 7) (.bound 3)
      (.bound 6) (.bound 5) (.bound 4) (.bound 1) (.bound 2) .newest))) }
  have sat a : φ.denote ρ a ↔ ∃ m G k, Sall_d I ω a F n r G m k := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, sall_sat_l I hZF.1]; rfl
  apply (sat b).mp
  refine_balance [hω.induction, ZF.separation_exists_d]
  · intro z hz
    refine (sat z).mpr ⟨n, F, r, hF, hr, fun X R E f hE hf => ⟨?_, ?_⟩⟩
    · intro ht g hg tail
      have eq : f = g := ((hE f).mp hf).1.1.eq_of_pairMember_iff hZF.1 ((hE g).mp hg).1.1
        (fun i x => ⟨fun hx => (tail i (((hE f).mp hf).input_mem_of_pairMember hx) (hz i) x).mp hx,
          fun hx => (tail i (((hE g).mp hg).input_mem_of_pairMember hx) (hz i) x).mpr hx⟩)
      exact eq ▸ ht
    · exact fun ht => ht f hf (fun _ _ _ _ => Iff.rfl)
  · intro a ha ih s hs
    obtain_dep ⟨m, G, k, hm, hk, old⟩ := (sat a).mp ih
    obtain_dep ⟨l, H, t, build, code⟩ := sfm_all_l I hZF hω hm ha hk
    have successor i : M.mem i s ↔ M.mem i a ∨ i = a := (hs i).trans
      (or_congr Iff.rfl ⟨hZF.1.eq_of_same_members i a, fun eq => eq ▸ fun _ => Iff.rfl⟩)
    refine (sat s).mpr ⟨l, H, t, build.program, build.root, fun X R E f hE hf => ?_⟩
    rw [code X R E f hE hf]
    constructor
    · intro ht g hg tail
      obtain_dep ⟨x, hx, hax⟩ := ((hE g).mp hg).2.2 a ha
      obtain_dep ⟨u, hu, huf⟩ := senv_update_exists_l I hZF ((hE f).mp hf) ha hx
      apply (old X R E u hE ((hE u).mpr huf)).mp (ht x u hx hu) g hg
      intro i hi hn y
      classical
      by_cases eq : i = a
      · subst i
        exact (hu.2 a y).trans ⟨fun h => h.elim (fun h => h.2.symm ▸ hax) (fun h => (h.1 rfl).elim),
          fun h => Or.inl ⟨rfl, ((hE g).mp hg).1.2 a y x h hax⟩⟩
      · have hn' : ¬ M.mem i s := fun h => ((successor i).mp h).elim hn eq
        have update : M.PairMember I i y u ↔ M.PairMember I i y f := (hu.2 i y).trans
          ⟨fun h => h.elim (fun h => (eq h.1).elim) And.right, fun h => Or.inr ⟨eq, h⟩⟩
        balance [update.trans, tail]
    · intro ht x u hx hu
      apply (old X R E u hE ((hE u).mpr (hu.function_l I ((hE f).mp hf) ha hx))).mpr
      intro g hg tail
      apply ht g hg
      intro i hi hn y
      have hia : i ≠ a := fun eq => hn ((successor i).mpr (Or.inr eq))
      exact (⟨fun h => (hu.2 i y).mpr (Or.inr ⟨hia, h⟩),
        fun h => ((hu.2 i y).mp h).elim (fun h => (hia h.1).elim) And.right⟩ :
          M.PairMember I i y f ↔ M.PairMember I i y u).trans
        (tail i hi (fun h => hn ((successor i).mpr (Or.inl h))) y)

/-- 全称闭包的单点真值等价于原程序在全部内部赋值上的有效性。 -/
theoremₛ sfm_close_l (hZF) .. (hω hF hr) : ∃ m G k, Sfm_d I ω m G ∧ M.mem k m ∧
      ∀ X R E f, M.IsFunctionSpace I E ω X → M.mem f E →
        (Ssat_d I X R E G m k f ↔ ∀ g, M.mem g E → Ssat_d I X R E F n r g) := by
  obtain_dep ⟨b, hb, bound⟩ := sbound_exists_l I hZF hω hF
  obtain_dep ⟨m, G, k, hm, hk, code⟩ := sall_exists_l I hZF hω hF hr hb
  refine_pack ⟨m, G, k, hm, hk, fun X R E f hE hf => (code X R E f hE hf).trans ⟨?_, ?_⟩⟩
  · intro ht g hg
    obtain_dep ⟨h, hh, agree, tail⟩ := senv_patch_l I hZF ((hE f).mp hf) ((hE g).mp hg) (hω.transitive (ZF.modelsKP hZF) b hb)
    exact (ssat_agree_l I hZF hF bound hE hr hg ((hE h).mpr hh) agree).mpr (ht h ((hE h).mpr hh) tail)
  · exact fun ht g hg _ => ht g hg

theoremₛ Smap_d.valid_l (hZF) {ω c d X R Y S j F n r E K}
    (hω) (h : Smap_d I ω c d X Y j) (hc : Smdl_d I c X R) (hd : Smdl_d I d Y S)
    (hF hr) (hE : M.IsFunctionSpace I E ω X) (hK : M.IsFunctionSpace I K ω Y) :
    (∀ f, M.mem f E → Ssat_d I X R E F n r f) ↔ ∀ g, M.mem g K → Ssat_d I Y S K F n r g := by
  obtain_dep ⟨x, hx⟩ := hc.2.1
  obtainₛ f, hf, _ := ⟪ω ↦ x⟫ using I via hx
  obtain_dep ⟨g, hg, hfg⟩ := smap_assign_exists_l I hZF h.1.1 hf
  obtain_dep ⟨m, G, k, hm, hk, code⟩ := sfm_close_l I hZF hω hF hr
  exact (code X R E f hE ((hE f).mpr hf)).symm.trans
    ((h.ssat_l I hZF.1 hc hd hm hk hE hK ((hE f).mpr hf) ((hK g).mpr hg) hfg).trans
      (code Y S K g hK ((hK g).mpr hg)))

theoremₛ Smap_d.models_forward_l (hZF) {ω c d X R Y S j T}
    (hω h hc hd)
    (ht : Smodels_d I ω c T) : Smodels_d I ω d T := by
  obtain_dep ⟨X', R', E, A, hc', hE, hA, sub, truth⟩ := ht
  obtain ⟨rfl, rfl⟩ := smdl_unique_l I hc hc'
  obtainₛ K, hK := ⟪ω ⟶ Y⟫ using I
  refine_pack ⟨Y, S, K, A, hd, hK, hA, sub, fun a ha g hg => ?_⟩
  obtain_dep ⟨n, F, r, code⟩ := (hA a).mp (sub a ha)
  apply (satisfies_decode_l I hZF.1 hd code hK).mpr
  exact (h.valid_l I hZF hω hc hd code.2.1 code.2.2 hE hK).mp
    (fun f hf => (satisfies_decode_l I hZF.1 hc' code hE).mp (truth a ha f hf)) g hg

end YesMetaZFC.SetTheory.Internal
