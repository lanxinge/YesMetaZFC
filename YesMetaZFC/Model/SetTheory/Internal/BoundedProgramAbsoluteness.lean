import YesMetaZFC.Model.SetTheory.Internal.BoundedProgram
import YesMetaZFC.SetTheory.CountableChain

/-! # 内部有界真值的绝对性

在两个载体上用同一张赋值图，逐行比较真值。归纳性质本身是原公式，
有界量词的见证由小载体的传递性给出。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Sb_agree_d / sb_agree_m (X R E Y S D F n T r) in M using I :=
  ⟪r ∈ T → ∀ f ∈ E, Ssat_d(X, R, E, F, n, r, f) ↔ Ssat_d(Y, S, D, F, n, r, f)⟫

/-- 给定真实谓词迹，模型内任何有界行在传递小载体与大载体之间绝对。 -/
theorem sb_absolute_l (Z : M.Models ZF) {ω c X A R d Y B S E D n F T r f : M.Domain}
    (hF : Sfm_d I ω n F) (hT : Sb_roots_d I F n T) (hr : M.mem r T)
    (hX : Spred_d I c X A R) (hY : Spred_d I d Y B S)
    (tr : M.TransitiveSet X) (sub : M.MemberSubset X Y)
    (cut : ∀ x, M.mem x X → (M.mem x A ↔ M.mem x B))
    (hE : M.IsFunctionSpace I E ω X) (hD : M.IsFunctionSpace I D ω Y) (hf : M.mem f E) :
    Ssat_d I X R E F n r f ↔ Ssat_d I Y S D F n r f := by
  let K := ZF.modelsKP Z
  obtain_dep ⟨H, hH⟩ := seval_exists_l I Z X R E F hF.2.1.1
  obtain_dep ⟨J, hJ⟩ := seval_exists_l I Z Y S D F hF.2.1.1
  let ρ : Env M 9 := ⟨fun i => [T, n, F, D, S, Y, E, R, X].get i, fun _ => X⟩
  let φ : UnarySchema 9 := {
    code := closedₛ sb_agree_m (𝒞 := 𝒞) (.bound 9) (.bound 8) (.bound 7)
      (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat s : φ.denote ρ s ↔ Sb_agree_d I X R E Y S D F n T s := by
    simp only [φ, schema_read, sb_agree_sat_l I Z.1]; rfl
  have rel x y (hx : M.mem x X) (hy : M.mem y X) : M.PairMember I x y R ↔ M.PairMember I x y S := by
    simp only [hX.2.2 x y, hY.2.2 x y, hx, hy, sub x hx, sub y hy, cut x hx, true_and]
  apply (sat r).mp (sfm_induction_l I Z hF φ ρ ?_ (hT.1 r hr)) hr f hf
  intro s _ ih
  apply (sat s).mpr
  intro hs u hu
  have fu := (hE u).mp hu
  have du := (hD u).mpr (fu.mono_target_l I sub)
  rcases hT.2 s hs with ⟨i, j, h⟩ | ⟨i, j, h⟩ | ⟨i, it, j, jt, h⟩ | ⟨i, j, q, qt, h⟩
  · obtain_dep ⟨hi, hj⟩ := h.refs_l I K hF
    obtain_dep ⟨x, hx, ix⟩ := fu.2.2 i hi
    obtain_dep ⟨y, hy, jy⟩ := fu.2.2 j hj
    exact (sb_at_rel_l I Z hF hH h hE hu ix jy).trans
      ((rel x y hx hy).trans (sb_at_rel_l I Z hF hJ h hD du ix jy).symm)
  · obtain_dep ⟨hi, hj⟩ := h.refs_l I K hF
    obtain_dep ⟨x, _, ix⟩ := fu.2.2 i hi
    obtain_dep ⟨y, _, jy⟩ := fu.2.2 j hj
    exact (sb_at_eq_l I Z hF hH h hE hu ix jy).trans (sb_at_eq_l I Z hF hJ h hD du ix jy).symm
  · obtain_dep ⟨hi, hj⟩ := h.refs_l I K hF
    rw [sb_at_nor_l I Z hF hH h hu, sb_at_nor_l I Z hF hJ h du,
      (sat i).mp (ih i hi) it u hu, (sat j).mp (ih j hj) jt u hu]
  · obtain_dep ⟨hi, hj⟩ := h.vars_l I K hF
    obtain_dep ⟨y, hy, jy⟩ := fu.2.2 j hj
    rw [sb_bex_read_l I Z hF hH h hX hE hu jy (tr y hy),
      sb_bex_read_l I Z hF hJ h hY hD du jy (fun x hx => sub x (tr y hy x hx))]
    refine exists_congr fun x => exists_congr fun g => and_congr_right fun hx => and_congr_right fun hg => ?_
    exact (sat q).mp (ih q h.2.1) qt g ((hE g).mpr (hg.function_l I fu hi (tr y hy x hx)))

/-- 从独立公式码读取同一结论，两个结构使用各自的实际赋值空间。 -/
theorem Sb_formula_d.absolute_l (Z : M.Models ZF) {ω a n F r c X A R d Y B S f : M.Domain}
    (h : Sb_formula_d I ω a n F r) (hX : Spred_d I c X A R) (hY : Spred_d I d Y B S)
    (tr : M.TransitiveSet X) (sub : M.MemberSubset X Y)
    (cut : ∀ x, M.mem x X → (M.mem x A ↔ M.mem x B)) (hf : M.IsSetFunctionFromTo I f ω X) :
    Satisfies_d I ω c a f ↔ Satisfies_d I ω d a f := by
  obtain_dep ⟨E, hE⟩ := ZF.exists_functionSpace Z I ω X
  obtain_dep ⟨D, hD⟩ := ZF.exists_functionSpace Z I ω Y
  obtain_dep ⟨T, hT, hr⟩ := h.2
  rw [satisfies_decode_l I Z.1 hX.1 h.1 hE, satisfies_decode_l I Z.1 hY.1 h.1 hD]
  balance [sb_absolute_l, ((hE f).mpr hf), h.1.2.1]

end YesMetaZFC.SetTheory.Internal
