import YesMetaZFC.SetTheory.InnerModel.RankClass
import YesMetaZFC.SetTheory.RankImage
import YesMetaZFC.Model.SetTheory.TransitiveImage
import YesMetaZFC.SetTheory.TransitiveClosure

/-! # 传递内模型的秩绝对性

在源模型内将传递集合的秩函数写成有界证书。成员满嵌入将整个证书送到
目标模型，因而即使序数在外部不良基，也可以在两边用同一个秩值判断层级。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem rk_table_exists_l (Z : M.Models ZF) {T : M.Domain} (tr : M.TransitiveSet T) :
    ∃ D f, Rk_table_d T D f := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D, f, od, fn, _, read⟩ := ZF.rk_image_l I Z tr
  refine ⟨D, f, tr, od, fn0_of_function_l k fn, fun x xt r rd xr => ?_⟩
  have rank := ((read x r).mp xr).2
  refine ⟨fun y yx s _ ys => ZF.rk_member_l I Z ((read y s).mp ys).2 rank yx, ?_⟩
  intro a ar
  obtain_dep ⟨V, hv⟩ := ZF.v_exists_l I Z ((od.mem rd).mem ar)
  -- 若成员秩都低于 a，则 x 的秩至多为 a。
  apply Classical.byContradiction
  intro miss
  have sub : M.MemberSubset x V := by
    intro y yx
    obtain_dep ⟨s, sd, ys⟩ := fn.2.2 y (tr x xt y yx)
    apply (ZF.rk_mem_l I Z ((read y s).mp ys).2 hv).mpr
    rcases KP.ordinal_trichotomy_l k (od.mem sd) ((od.mem rd).mem ar) with eq | lt | gt
    · exact (miss ⟨y, yx, s, sd, ys, .inr eq.symm⟩).elim
    · exact lt
    · exact (miss ⟨y, yx, s, sd, ys, .inl gt⟩).elim
  obtain_dep ⟨_, _, _, least⟩ := rank
  exact KP.mem_irrefl_d k a (least a V hv sub a ar)

theorem rk_image_mem_l (Z : M.Models ZF) (W : N.Models ZF) (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {r X : M.Domain} {Y : N.Domain} (hx : V_d (kp_pair_l (ZF.modelsKP Z)) r X)
    (hy : V_d (kp_pair_l (ZF.modelsKP W)) (e r) Y) (x : M.Domain) :
    M.mem x X ↔ N.mem (e x) Y := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l (kp_pair_l k) Z x
  obtain_dep ⟨D, f, table⟩ := rk_table_exists_l Z tc.1
  obtain_dep ⟨a, _, xa⟩ := table.2.2.1.2.1 x tc.2.1
  let ρ : Env M 3 := ⟨Fin.cases T (Fin.cases D (fun _ => f)), fun _ => T⟩
  let φ := rk_table_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have transfer := delta0_image_l e ei full (φ := φ) (rk_table_delta_l ..) ρ
  have out : Rk_table_d (e T) (e D) (e f) :=
    (rk_table_sat_l l (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mp
      (transfer.mp ((rk_table_sat_l k ρ (.bound 0) (.bound 1) (.bound 2)).mpr table))
  exact (table.rank_mem_l Z xa hx).trans ((KP.kp_mem_image_l e ei full).symm.trans
    (out.rank_mem_l W (KP.kp_edge_image_l k l e ei full xa) hy).symm)

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 传递内模型自己的累积层就是与背景秩层的交。 -/
theorem rc_rank_cut_l {P : M.Domain → Prop} (ord : ∀ x, M.IsOrdinal x → P x)
    (tr : ∀ {x y}, P x → M.mem y x → P y) (W : (rc_model_l Z P ord).Models ZF)
    {r V : M.Domain} (rank : V_d I r V) :
    ∃ D, P D ∧ ∀ x, M.mem x D ↔ M.mem x V ∧ P x := by
  let N := rc_model_l Z P ord
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have full (a : N.Domain) y : M.mem y (e a) ↔ ∃ b, N.mem b a ∧ e b = y :=
    ⟨fun h => ⟨⟨y, tr a.property h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩
  have o := v_ordinal_l I rank
  let a : N.Domain := ⟨r, ord r o⟩
  have oa := (KP.kp_ord_image_l (ZF.modelsKP W) k e ei full (a := a)).mpr o
  obtain_dep ⟨D, hd⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP W)) W oa
  have read := rk_image_mem_l W Z e ei full hd rank
  exact ⟨e D, D.property, fun x =>
    ⟨fun h => ⟨(read ⟨x, tr D.property h⟩).mp h, tr D.property h⟩,
     fun ⟨xv, hx⟩ => (read ⟨x, hx⟩).mpr xv⟩⟩

end
end YesMetaZFC.SetTheory.InnerModel
