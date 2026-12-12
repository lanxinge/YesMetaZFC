import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseFront

/-! # Dodd–Jensen 有界参数凝聚

固定 μ 的全部元素和给定的子集 x，只把生成界与整个鼠模型参数放进壳。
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

theorem dj_parameter_hull_l (Φ : List Lr_formula) (sub : M.MemberSubset x μ) (θ A : M.Domain) :
    ∃ B j r a, Lr_map_d k ω B j Φ ∧ M.CardinalLessOrEqual I B μ ∧
      Rd_entry_d r θ j ∧ Rd_entry_d a A j ∧ Rd_entry_d x x j := by
  obtain_dep ⟨T, t⟩ := KP.exists_insert k μ x
  obtain_dep ⟨P, p⟩ := KP.exists_insert k T ω
  obtain_dep ⟨Q, q⟩ := KP.exists_insert k P θ
  obtain_dep ⟨R, r⟩ := KP.exists_insert k Q A
  have tr : M.TransitiveSet T := by
    intro a ha b hb
    refine (t b).mpr (.inl ?_)
    rcases (t a).mp ha with am | rfl
    · balance [inf.1.1.transitive]
    · exact sub b hb
  have self : M.CardinalLessOrEqual I μ μ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  have size := ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf
    (ZF.infinite_insert_l I Z hw inf (ZF.infinite_insert_l I Z hw inf self t) p) q) r
  have wμ : M.MemberSubset ω μ := by
    rcases (ZF.omega_cardinal_l I Z hw).eq_or_mem_of_cardinalLessOrEqual Z I inf.1 inf.2 with eq | lt
    · exact eq ▸ fun _ h => h
    · exact inf.1.1.transitive ω lt
  have pr : M.MemberSubset P R := fun y hy => (r y).mpr (.inl ((q y).mpr (.inl hy)))
  have tt : M.MemberSubset T R := fun y hy => pr y ((p y).mpr (.inl hy))
  obtain_dep ⟨B, j, h, bound, _, cover⟩ := ZFC.lr_small_model_l C hw inf Φ size
    (fun y hy => tt y ((t y).mpr (.inl (wμ y hy)))) (pr ω ((p ω).mpr (.inr rfl)))
  obtain_dep ⟨δ, _, rt⟩ := cover θ ((r θ).mpr (.inl ((q θ).mpr (.inr rfl))))
  obtain_dep ⟨a, _, aa⟩ := cover A ((r A).mpr (.inr rfl))
  obtain_dep ⟨_, fix⟩ := h.fixed_l Z hw tr (fun y hy => (cover y (tt y hy)).imp fun _ h => h.2)
  exact ⟨B, j, δ, a, h, bound, rt, aa, fix x ((t x).mpr (.inr rfl))⟩

theorem Dj_core_d.condense_l (hk : M.IsHartogsNumber I κ μ)
    (sub : M.MemberSubset x μ) (hx : Dj_core_d k ω x) :
    ∃ r A T α Y, M.mem r κ ∧ Dj_front_d k ω r A ∧ Tc_d A T ∧ M.mem α κ ∧
      Relative.Ja_value_d T α Y ∧ M.mem x Y ∧ M.CardinalLessOrEqual I Y μ ∧
      ∀ s, M.mem s A → Hmem_d I κ s := by
  obtain_dep ⟨θ, P, lim, _, basis, hx'⟩ := hx.support_l C hw
  let p : Lr_formula := ⟨4, dj_extract_m .newest (.bound 1) (.bound 2) (.bound 3),
    by simp -implicitDefEqProofs⟩
  obtain_dep ⟨B, j, r, A, h, size, rt, ap, xx⟩ := dj_parameter_hull_l C hw inf [p] sub θ P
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
    obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z I (h.trans U ub)
    balance [ZF.exists_compositionInjection Z]
  have mk := (hk.2 μ inf.1.1).mpr (ZF.exists_inclusionInjection Z I (fun _ h => h))
  exact ⟨r, A, T, α, Y, (hk.2 r lr.1).mpr (small d.property), front, tc,
    (hk.2 α oa).mpr (small ab), ly, xy, small yb, fun s sa =>
      ZF.hmem_of_transitive_l I Z h.trans (h.trans A a.property s sa) mk ⟨f, fm⟩⟩

end YesMetaZFC.SetTheory.InnerModel
