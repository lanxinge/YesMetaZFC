import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseFront

/-! # Dodd–Jensen 有界参数凝聚

固定给定集合 x 的传递闭包，把生成界和整个鼠模型参数放进壳。
凝聚后的层高、生成界均小于 μ⁺，层的大小直接由坍塌界控制。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω μ κ θ A x : M.Domain}
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
include hw inf

theoremₛ dj_parameter_hull_l (Φ : List Lr_formula) {T} (tr : M.TransitiveSet T)
    (tm : M.CardinalLessOrEqual I T μ) (θ A : M.Domain) :
    ∃ B j r a, Lr_map_d k ω B j Φ ∧ M.CardinalLessOrEqual I B μ ∧
      Rd_entry_d r θ j ∧ Rd_entry_d a A j ∧ ∀ x, M.mem x T → Rd_entry_d x x j := by
  obtainₛ F, t := ⟪T ∪ ω⟫
  obtainₛ P, p := ⟪F ∪ {ω}⟫
  obtainₛ Q, q := ⟪P ∪ {θ}⟫
  obtainₛ R, r := ⟪Q ∪ {A}⟫
  have fm := ZF.infinite_union_two_l I Z hw inf tm inf.2 t
  have size := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf fm p) q) r
  have pr : M.MemberSubset P R := fun y hy => (r y).mpr (.inl ((q y).mpr (.inl hy)))
  have tt : M.MemberSubset F R := fun y hy => pr y ((p y).mpr (.inl hy))
  obtain_dep ⟨B, j, h, bound, _, cover⟩ := ZFC.lr_small_model_l C hw inf Φ size
    (fun y hy => tt y ((t y).mpr (.inr hy))) (pr ω ((p ω).mpr (.inr rfl)))
  obtain_dep ⟨δ, _, rt⟩ := cover θ ((r θ).mpr (.inl ((q θ).mpr (.inr rfl))))
  obtain_dep ⟨a, _, aa⟩ := cover A ((r A).mpr (.inr rfl))
  obtain_dep ⟨_, fix⟩ := h.fixed_l Z hw tr (fun y hy => (cover y (tt y ((t y).mpr (.inl hy)))).imp fun _ h => h.2)
  exact ⟨B, j, δ, a, h, bound, rt, aa, fix⟩

theoremₛ Dj_core_d.condense_l (hk : M.IsHartogsNumber I κ μ)
    (small : Hmem_d I κ x) (hx : Dj_core_d k ω x) :
    ∃ r A T α Y, M.mem r κ ∧ M.IsLimitOrdinal r ∧ M.mem ω r ∧ Dj_front_d k ω r A ∧ Tc_d A T ∧ M.mem α κ ∧
      Relative.Ja_value_d T α Y ∧ M.mem x Y ∧ M.CardinalLessOrEqual I Y μ ∧
      ∀ s, M.mem s A → Hmem_d I κ s := by
  obtain_dep ⟨θ, P, lim, wθ, basis, hx'⟩ := hx.support_l C hw
  let p : Lr_formula := ⟨4, dj_extract_m .newest (.bound 1) (.bound 2) (.bound 3),
    by simp -implicitDefEqProofs⟩
  obtain_dep ⟨T₀, i, tc₀, ik, _, ti⟩ := small
  obtain_dep ⟨_, im⟩ := (hk.2 i (hk.1.mem ik)).mp ik
  obtain_dep ⟨B, j, r, A, h, size, rt, ap, fix⟩ := dj_parameter_hull_l C hw inf [p] tc₀.1
    (ZF.exists_compositionInjection Z I ti im) θ P
  have xx := fix x tc₀.2.1
  let N := rt_model_l B h.ne_l
  let a : N.Domain := ⟨A, h.src_l ap⟩
  let d : N.Domain := ⟨r, h.src_l rt⟩
  let u : N.Domain := ⟨x, h.src_l xx⟩
  have ex := dj_extract_reflect_l Z hw h (a := a) (r := d) (u := u) ap rt xx (List.mem_cons_self ..)
    (basis.extract_l Z hw lim.1 hx')
  have lr := (h.limit_l Z hw rt).mpr lim
  have front := ex.front_l Z hw h basis lr ap
  obtain_dep ⟨T, α, Y, tc, oa, ly, xy, _, ab, yb⟩ := rt_dj_construct_l Z h (a := a) (u := u) ex.1
  obtain_dep ⟨f, fm⟩ := size
  have small {U} (ub : M.mem U B) : M.CardinalLessOrEqual I U μ := by
    obtainₛ _, inc := ⟪U ↪ B⟫ using I via (h.trans U ub)
    balance [ZF.exists_compositionInjection Z]
  have mk := (hk.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  exact ⟨r, A, T, α, Y, (hk.2 r lr.1).mpr (small d.property), lr,
    (h.mem_l Z hw (h.omega_l Z hw) rt).mpr wθ, front, tc,
    (hk.2 α oa).mpr (small ab), ly, xy, small yb, fun s sa =>
      ZF.hmem_of_transitive_l I Z h.trans (h.trans A a.property s sa) mk ⟨f, fm⟩⟩

end YesMetaZFC.SetTheory.InnerModel
