import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinal
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverAmenability

/-! # 带测度迹的核心模型遗传片段

取 K 自己计算的 H(κ⁺)。片段的传递性和基本运算闭性向外绝对；
测度在 κ 小集合上的迹仍在 K，就足以使整个片段对带谓词运算封闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω κ U : M.Domain}

theorem im_rd_closed_l {N : Structure} (k : M.Models KP) (l : N.Models KP)
    {e : N.Domain → M.Domain} (im : Im_d (M := M) (N := N) e) {H : N.Domain}
    (cl : Rd_closed_d H) : Rd_closed_d (e H) := by
  intro f a b c ha hb hc y val
  obtain_dep ⟨x, xh, rfl⟩ := (im.full H a).mp ha
  obtain_dep ⟨z, zh, rfl⟩ := (im.full H b).mp hb
  obtain_dep ⟨w, wh, rfl⟩ := (im.full H c).mp hc
  obtain_dep ⟨v, vh, hv⟩ := cl.exists_l l f xh zh wh
  let ρ : Env N 4 := ⟨fun i => [x, z, w, v].get i, fun _ => v⟩
  have abs := delta0_image_l e im.inj im.full
    (rd_graph_delta_l f (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ
  have out : Rd_fun_d f (e x) (e z) (e w) (e v) := (rd_graph_sat_l k _ _ _ _ _ _).mp
    (abs.mp ((rd_graph_sat_l l ρ _ _ _ _ _).mpr hv))
  exact rd_fun_unique_l k.1 out val ▸ im.mem_l.mpr vh

theorem h_rd_closed_l (C : M.Models ZFC) {τ H : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal τ) (wt : M.mem ω τ)
    (hh : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) τ H) : Rd_closed_d H := by
  let Z := ZFC.models_zf_l C
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr := ZF.h_transitive_l I Z hh
  have wh := ZF.h_ordinal_l I Z lim hh wt
  let ne : Nonempty {x // M.mem x H} := ⟨⟨ω, wh⟩⟩
  exact rt_rd_closed_l tr ne (KPi.models_iff_l.mp (rt_h_kpi_l C hw lim wt hh ne)).1 k

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (wk : M.mem ω κ)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
include hw ok wk

theorem Dj_amen_d.closed_l (amen : Dj_amen_d k ω κ U) :
    ∃ H, Dj_core_d k ω H ∧ M.TransitiveSet H ∧ Ra_closed_d U H ∧
      (∀ x, M.mem x H → Dj_small_d k ω κ x) ∧
      ∀ T, M.TransitiveSet T → Dj_small_d k ω κ T → M.mem T H := by
  let d : D.Domain := ⟨κ, dj_core_ordinal_l Z κ ok⟩
  have im := dj_core_inner_l Z ω
  have od := (KP.kp_ord_image_l l k Subtype.val im.inj im.full (a := d)).mpr ok
  obtain_dep ⟨w, wo⟩ := ZF.exists_omega W
  have eq : w.val = ω := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have wd : D.mem w d := Eq.mpr (congrArg (fun a => M.mem a κ) eq) wk
  obtain_dep ⟨τ, ht⟩ := ZF.exists_hartogsNumber W J d
  have card := ht.isCardinal W J
  have dt := (ht.2 d od).mpr (ZF.exists_inclusionInjection W J (fun _ h => h))
  have wt := ht.1.transitive d dt w wd
  have lim := ZF.infiniteCardinal_isLimitOrdinal W J wo (ZF.omega_cardinal_l J W wo)
    (show D.IsInfiniteCardinal J w τ from ⟨card, ZF.exists_inclusionInjection W J (ht.1.transitive w wt)⟩)
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W card
  have tr := ZF.h_transitive_l J W hh
  have small (x : D.Domain) (xh : D.mem x H) : Dj_small_d k ω κ x.val := by
    obtain_dep ⟨α, at', _, f⟩ := ZF.hmem_size_l J W ((hh x).mp xh)
    obtain_dep ⟨_, g⟩ := (ht.2 α (ht.1.mem at')).mp at'
    exact dj_core_small_l Z hw (a := x) (d := d) (ZF.exists_compositionInjection W J f g)
  have trans : M.TransitiveSet H.val := fun x hx y hy =>
    tr ⟨x, H.property.transitive_l Z hx⟩ hx ⟨y, (H.property.transitive_l Z hx).transitive_l Z hy⟩ hy
  refine ⟨H.val, H.property, trans, ⟨im_rd_closed_l k l im
    (h_rd_closed_l (dj_core_zfc_l C hw) wo lim wt hh), ?_⟩,
    fun x hx => small ⟨x, H.property.transitive_l Z hx⟩ hx, ?_⟩
  · intro x xh y cut
    let a : D.Domain := ⟨x, H.property.transitive_l Z xh⟩
    obtain_dep ⟨V, hv, same⟩ := amen x (small a xh)
    have eq := ra_cut_unique_l Z.1 cut same
    subst V
    let b : D.Domain := ⟨y, hv⟩
    exact ZF.h_subsets_l J W lim hh (B := a) xh b (fun t ht => (cut.1 t.val ht).1)
  · intro T trT sm
    let a : D.Domain := ⟨T, sm.1⟩
    have ta : D.TransitiveSet a := fun i hi t ht => trT i.val hi t.val ht
    have size := dj_small_core_l Z hw (a := a) (d := d) sm
    exact (hh a).mpr (ZF.hmem_of_subset_l J W lim ta (fun _ h => h) dt size)

theorem Dj_amen_d.step_l {X Y : M.Domain} (amen : Dj_amen_d k ω κ U) (tx : M.TransitiveSet X)
    (size : Dj_small_d k ω κ X) (step : Ja_step_d U X Y) :
    ∀ R, M.mem R Y → Dj_small_d k ω κ R := by
  obtain_dep ⟨H, _, tr, cl, low, high⟩ := amen.closed_l C hw ok wk
  have xh := high X tx size
  have sub := ja_step_le_l (ZF.models_kpi_l Z) (tr X xh) xh cl step
  exact fun R ry => low R (sub R ry)

end YesMetaZFC.SetTheory.InnerModel
