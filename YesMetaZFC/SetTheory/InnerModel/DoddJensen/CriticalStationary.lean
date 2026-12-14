import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverEvery
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CutoffHomogeneous
import YesMetaZFC.Model.SetTheory.EM.OrdinalColorsImage

/-! # K 中的平稳不可分辨集

终端层是 K 的遗传片段。其测度恰为背景闭无界滤子的迹，因而层内
选出的同时齐次集属于 K，并在背景中包含一条闭无界集。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω U V b Y : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l


open Ideal
namespace Dj_break_d
variable {Q a X : M.Domain} {d : D.Domain} (wk : M.mem ω d.val) (card : D.IsCardinal J d)
  (sq : M.IsCartesianProduct I Q d.val d.val) (bound : ∀ z, M.mem z U → M.MemberSubset z d.val)
  (cut : Dj_cutoff_d k ω d.val U V b Y) (br : Dj_break_d k ω d.val Q U a X V)
  (cc : Dj_cc_d ω d.val V)
include hw wk card sq bound cut br cc

variable {μ : M.Domain} {v o c R B u : D.Domain} (mv : M.mem μ v.val) (wv : M.mem ω v.val)
  (size : M.CardinalLessOrEqual I Y μ) (reg : M.IsRegularCardinal I v.val)
  (ho : D.IsOmega o) (vr : V_d J v R) (bv : D.mem B R)
include mv wv size reg ho vr bv

theoremₛ stationary_l (c u : D.Domain) :
    ∃ H : D.Domain, Oc_stationary_d v H ∧ Mc_indiscernible_d J o c R B u H ∧
      ∃ E, Oc_club_d v.val E ∧ M.MemberSubset E H.val := by
  have im := dj_core_inner_l Z ω
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full ho hw
  have wo : M.IsOmega o.val := eq.symm ▸ hw
  have ov : D.mem o v := Eq.mpr (congrArg (fun w => M.mem w v.val) eq) wv
  obtain_dep ⟨t, next⟩ := ZF.exists_hartogsNumber W J v
  obtain_dep ⟨T, ht⟩ := ZF.h_exists_l J W (next.isCardinal W J)
  obtain_dep ⟨F, club⟩ := oc_club_filter_exists_l Z v.val
  obtain_dep ⟨P, atv, dest, _⟩ := br.tail_l C hw wk card sq bound cut cc mv wv size reg next ht club
  obtain ⟨regular, strong, _⟩ := br.stage_l C hw wk card sq bound cut cc atv next ht
  obtain_dep ⟨_, _, _, _, _, _, _, _, family⟩ := mc_family_exists_l W ho v c R B u
  obtain_dep ⟨α, S, N, E, table⟩ :=
    family.table_l (dj_core_zfc_l C hw) ho ov regular strong vr bv
  obtain_dep ⟨R', rank⟩ := ZF.v_exists_l I Z reg.isCardinal.1
  have low {x : D.Domain} (xr : D.MemberSubset x R) : M.mem x.val T.val := by
    refine br.read_l C hw wk card sq bound cut cc atv rank x.property ?_
    intro y yx
    let z : D.Domain := ⟨y, x.property.transitive_l Z yx⟩
    exact (rk_image_mem_l W Z Subtype.val im.inj im.full vr rank z).mp (xr z yx)
  have arr : Fn0_d α.val o.val N.val := fn0_of_function_l k
    (KP.kp_function_from_to_image_l l k Subtype.val im.inj im.full (fn0_function_l l table.arity))
  have tuples := table.tuples_image_l W Z Subtype.val im.inj im.full ho regular.isCardinal.1 wo
  rw [eq] at arr tuples
  obtain_dep ⟨H, hp, hom⟩ := dest.homogeneous_l C hw wv (dj_club_cc_l C hw wv reg club dest.trace)
    table.length (low table.low.1) (low table.low.2.1) (low table.low.2.2) tuples arr
  obtain ⟨hT, hF⟩ := dest.trace.1 H hp
  let L : D.Domain := ⟨H, T.property.transitive_l Z hT⟩
  obtain_dep ⟨sub, A, ca, al⟩ := (club H).mp hF
  have lv : D.MemberSubset L v := fun x xh => sub x.val xh
  refine ⟨L, ⟨lv, ?_⟩, table.indiscernible_l W Z Subtype.val im.inj im.full regular.isCardinal.1 lv hom,
    A, ca, al⟩
  intro D' cd
  have cm := (oc_club_transfer_l Subtype.val im.inj im.full v D').mpr cd
  obtain_dep ⟨Q', meet, read⟩ := oc_inter_club_l I Z hw wv reg ca cm
  obtain_dep ⟨x, xq, _⟩ := meet.2 ω wv
  have xl := al x ((read x).mp xq).1
  exact ⟨⟨x, L.property.transitive_l Z xl⟩, xl, ((read x).mp xq).2⟩

end Dj_break_d

end YesMetaZFC.SetTheory.InnerModel
