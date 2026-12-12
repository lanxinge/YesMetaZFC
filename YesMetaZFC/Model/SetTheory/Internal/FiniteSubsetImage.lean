import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # 传递嵌入下内部有限序数的子集

把目标子集的特征函数拉回，再分离取值为一的指标。内部有限序数的大小无需在
外部标准，因而可用于回拉模型自己的有限程序标记集。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem image_finite_subset_pull_l (Z : M.Models ZF) (W : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω n : M.Domain} {B : N.Domain} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (hn : M.mem n ω) (sub : N.MemberSubset B (e n)) : ∃ A, M.MemberSubset A n ∧ e A = B := by
  classical
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  obtain_dep ⟨z, hz⟩ := KP.exists_empty k
  obtain_dep ⟨o, ho⟩ := KP.exists_singleton k z
  obtain_dep ⟨D, hD⟩ := KP.exists_pair k z o
  have cod := image_pair_l e full hD
  have one : e o ≠ e z := fun eq => hz z (ei eq ▸ (ho z).mpr rfl)
  let ρ : Env N 3 := ⟨fun i => [e z, e o, B].get i, fun _ => B⟩
  let φ : BinarySchema 3 := { code := closedₛ (.disj
    (.conj (.mem (.bound 1) (.bound 4)) (Formula.extensionalEq .newest (.bound 3)))
    (.conj (.neg (.mem (.bound 1) (.bound 4))) (Formula.extensionalEq .newest (.bound 2)))) }
  have val a b : φ.denote ρ a b ↔ b = if N.mem a B then e o else e z := by
    have read : φ.denote ρ a b ↔ (N.mem a B ∧ b = e o) ∨ (¬ N.mem a B ∧ b = e z) := by
      simp only [schema_eval, φ, Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_neg_iff, Formula.satisfies_extensionalEq_iff_eq W.1]
      rfl
    by_cases h : N.mem a B <;> simpa only [h, ite_true, ite_false, not_true, not_false_eq_true,
      true_and, false_and, true_or, false_or, or_false] using read
  obtain_dep ⟨f, hf, read⟩ := ZF.exists_setFunctionFromTo_of_denote W (kp_pair_l l) φ ρ
    (source := e n) (target := e D) (fun a _ => ⟨_, (val a _).mpr rfl⟩)
    (fun a _ b c ab ac => ((val a b).mp ab).trans ((val a c).mp ac).symm)
    (fun a b _ ab => (val a b).mp ab ▸ by
      by_cases ha : N.mem a B <;> simp only [ha, ite_true, ite_false]
      · exact (cod _).mpr (.inr rfl)
      · exact (cod _).mpr (.inl rfl))
  obtain_dep ⟨m, g, _, _, em, eg⟩ := image_finite_function_pull_l Z W e ei full hw hw'
    ((image_member_l e ei full).mpr hn) hf
  have eq : m = n := ei em
  subst m
  let η : Env M 2 := ⟨Fin.cases o (fun _ => g), fun _ => g⟩
  let ψ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  have sat a : ψ.toUnarySchema.denote η a ↔ Rd_entry_d a o g := readₛ rd_entry0_sat_l k.1 ..
  obtain_dep ⟨A, hA⟩ := KP.separation_exists_d k ψ η n
  have entry a : Rd_entry_d a o g ↔ N.PairMember (kp_pair_l l) (e a) (e o) f :=
    eg ▸ image_entry_iff_l e ei full (KP.exists_pair k) W.1 a o g
  have read' a : M.mem a A ↔ N.mem (e a) B := by
    rw [hA a, sat, entry, read, val]
    refine ⟨?_, fun hb => ⟨(image_member_l e ei full).mp (sub _ hb), sub _ hb, (ite_eq_left hb).symm⟩⟩
    rintro ⟨_, _, h⟩
    by_cases hb : N.mem (e a) B
    · exact hb
    · exact (one (h.trans (ite_eq_right hb))).elim
  refine ⟨A, fun a ha => ((hA a).mp ha).1, W.1.eq_of_same_members _ _ (fun y => ?_)⟩
  refine (full A y).trans ⟨?_, ?_⟩
  · rintro ⟨a, ha, rfl⟩
    exact (read' a).mp ha
  · intro hy
    obtain_dep ⟨a, _, rfl⟩ := (full n y).mp (sub y hy)
    exact ⟨a, (read' a).mpr hy, rfl⟩

end YesMetaZFC.Model.Forcing.Internal
