import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreLocalSeed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreRegion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreSeedBound

/-! # K 在自身不可数正则基数处的局部结构

或者整个遗传片段由其中一个参数相对构造，或者 K 含有一个以该基数为临界点、
容纳整个片段的共同可迭代层。后一种可迭代性在背景中仍成立。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω θ A Y U x : M.Domain}

section
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)

/-- T 在 K 中大小至多为 d，整个 H(θ) 都可由这个传递底集构造。 -/
def Dj_local_seed_d (p : M.Models KP) (ω d θ T : M.Domain) : Prop :=
  M.TransitiveSet T ∧ Dj_small_d p ω d T ∧
    ∃ A, Tc_d A T ∧ ∀ x, Dj_hered_d p ω θ x → Dj_mouse_construct_d A x

def Dj_local_stage_d (p : M.Models KP) (ω θ Y U : M.Domain) : Prop :=
  Dj_core_d p ω Y ∧ Dj_core_d p ω U ∧ Dj_iterable_d p θ Y U ∧ ∀ x, Dj_hered_d p ω θ x → M.mem x Y

include hw

theoremₛ dj_local_structure_l {t} (wt : M.mem ω t.val) (reg : D.IsRegularCardinal J t) :
    (∃ i T, M.mem i t.val ∧ Dj_local_seed_d k ω i t.val T) ∨ ∃ Y U, Dj_local_stage_d k ω t.val Y U := by
  have im := dj_core_inner_l Z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq : o.val = ω := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have ot : D.mem o t := Eq.mpr (congrArg (fun x => M.mem x t.val) eq) wt
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W reg.isCardinal
  have abs := dj_region_l Z hw hh
  have enter x (h : Dj_hered_d k ω t.val x) : ∃ y : D.Domain, Hmem_d J t y ∧ y.val = x := by
    have xh := (abs x).mpr h
    let y : D.Domain := ⟨x, H.property.transitive_l Z xh⟩
    exact ⟨y, (hh y).mp xh, rfl⟩
  rcases dj_local_seed_l (dj_core_zfc_l C hw) ho ot reg with ⟨B, low, all⟩ | ⟨P, V, it, cover⟩
  · obtain_dep ⟨T, i, tc, it, size⟩ := low
    have trace := tc.image_l (ZF.models_kpi_l W) K e im.inj im.full
    refine .inl ⟨i.val, T.val, it, trace.1, dj_core_small_l Z hw size, B.val, trace, fun x hx => ?_⟩
    obtain_dep ⟨y, hy, rfl⟩ := enter x hx
    exact (im.dj_construct_l W Z (s := B) (x := y)).mp (all y hy (dj_core_internal_l Z hw ho y))
  · refine .inr ⟨P.val, V.val, P.property, V.property, ?_, fun x hx => ?_⟩
    · intro a oa
      let i : D.Domain := ⟨a, dj_core_ordinal_l Z a oa⟩
      obtain_dep ⟨L, Q, G, N, F, rec⟩ := it i ((KP.kp_ord_image_l l k e im.inj im.full).mpr oa)
      exact ⟨L.val, Q.val, G.val, N.val, F.val,
        (dj_history0_iff_l k).mpr (((dj_history0_iff_l l).mp rec).image_l l k e im.inj im.full)⟩
    · obtain_dep ⟨y, hy, rfl⟩ := enter x hx
      exact cover y hy (dj_core_internal_l Z hw ho y)

/-- 同一个传递底集精确给出每个中间不可数基数处的遗传片段。 -/
theoremₛ Dj_local_seed_d.level_l .. {i T} (wt)
    (ct : D.IsCardinal J t) (it : M.mem i t.val) (sub : M.MemberSubset t.val θ)
    (seed : Dj_local_seed_d k ω i θ T) :
    ∃ H, Dj_region_d k ω t.val H ∧ Relative.Ja_value_d T t.val H := by
  have im := dj_core_inner_l Z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k e im.inj im.full ho hw
  have ot : D.mem o t := Eq.mpr (congrArg (fun x => M.mem x t.val) eq) wt
  obtain_dep ⟨B, tc, all⟩ := seed.2.2
  let a : D.Domain := ⟨B, seed.2.1.1.transitive_l Z tc.2.1⟩
  have low : Dj_hered_d k ω t.val B := ⟨T, i, it, tc.1, tc.2.1, seed.2.1⟩
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W ct
  have abs := dj_region_l Z hw hh
  have small := (hh a).mp ((abs _).mpr low)
  obtain_dep ⟨S, sc⟩ := ZF.tc_exists_l J W a
  have st : S.val = T := tc_unique_l Z.1 (sc.image_l (ZF.models_kpi_l W) K e im.inj im.full) tc
  obtain_dep ⟨X, lx⟩ := Relative.ja_value_exists_l S (ZF.models_kpi_l W) t
  have xh : X = H := by
    apply W.1.eq_of_same_members
    intro y
    refine (dj_seed_bound_l (dj_core_zfc_l C hw) ho ot ct small (x := y) sc lx).trans
      ⟨fun p => (hh y).mpr p.1, fun h => ⟨(hh y).mp h, ?_⟩⟩
    obtain_dep ⟨R, r, rt, rest⟩ := (abs _).mp h
    exact (im.dj_construct_l W Z (s := a) (x := y)).mpr (all _ ⟨R, r, sub r rt, rest⟩)
  subst X
  have raw := Relative.ja_value_image_l e im.inj im.full lx
  exact ⟨H.val, abs, Eq.mp (congrArg (fun z => Relative.Ja_value_d z t.val H.val) st) raw⟩

end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
include hw

/-- 对 K 的基数 θ，遗传片段的元素在背景中的秩也严格低于 θ。 -/
theoremₛ Dj_hered_d.rank_l {t} {R} (ct : D.IsCardinal J t) (rank : V_d I t.val R)
    (hx : Dj_hered_d k ω t.val x) : M.mem x R := by
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨B, rb⟩ := ZF.v_exists_l J W ct.1
  obtain_dep ⟨H, hh⟩ := ZF.h_exists_l J W ct
  have xh := (dj_region_l Z hw hh x).mpr hx
  let y : D.Domain := ⟨x, H.property.transitive_l Z xh⟩
  obtain_dep ⟨T, i, tc, it, sm⟩ := (hh y).mp xh
  exact (rk_image_mem_l W Z e im.inj im.full rb rank y).mp
    (ZF.rk_transitive_bound_l J W tc.1 ct it sm rb y tc.2.1)

theoremₛ Dj_local_stage_d.lower_l .. (ct)
    (stage : Dj_local_stage_d k ω t.val Y U) (hx) : Dj_lower_d k x := by
  obtain_dep ⟨R, rank⟩ := ZF.v_exists_l I Z (stage.2.2.1.stage_l Z).ordinal
  exact .inr ⟨t.val, Y, U, R, stage.2.2.1, rank, stage.2.2.2 x hx, hx.rank_l Z hw ct rank⟩

end YesMetaZFC.SetTheory.InnerModel
