import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreUltrapowerOrder

/-! # K 的任一良基类超幂都等于 K

若一只鼠模型被送到严格更早的位置，在对该类图封闭的秩层中选最早
的降序反例。其像还是降序反例，矛盾。因此每只鼠模型都能从像恢复。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X Y j T W' q V x y z : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
open FilterZF
include hw

variable (p : M.Models KP) in
private set_predicate Dj_backward_d / dj_backward_m (ω κ V s) in M using p :=
  ⟪Dj_mouse_code_d(ω,s) ∧ ∃ t, Dj_jump0_d(ω,κ,V,s,t) ∧ Dj_mouse_lt_d(ω,t,s)⟫

namespace Dj_core_ultra_d
variable (u : Dj_core_ultra_d k ω κ V)
local_alias "L" => u.model_l C hw
local_alias "R" => ZFC.models_zf_l (u.zfc_l C hw)
local_alias "m" => ZF.modelsKP R
include u

theoremₛ forward_l (mx : Dj_mouse_code_d k ω x) (xy : Dj_jump_d k ω κ V x y) :
    ¬ Dj_mouse_lt_d k ω y x := by
  intro lt
  let ρ : Env M 3 := ⟨Fin.cases ω (Fin.cases κ (fun _ => V)), fun _ => ω⟩
  let ψ : UnarySchema 4 := ⟨closedₛ dj_jump_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  have arrow s t : ψ.denote (ρ.push s) t ↔ Dj_jump_d k ω κ V s t :=
    (show ψ.denote (ρ.push s) t ↔ Dj_jump0_d k ω κ V s t from readₛ dj_jump_sat_l k ..).trans (dj_jump_iff_l k)
  obtain_dep ⟨A, all⟩ := kp_finite_cover_l k [ω, κ, V, x]
  obtain_dep ⟨a, B, rank, _, ab, closed⟩ := ZF.lr_closed_layer_l I Z hw [⟨4, ψ⟩] A
  have inB z (hz : z ∈ [ω, κ, V, x]) := v_transitive_l I rank A ab z (all z hz).2
  have par : ∀ i, M.mem (ρ.bound i) B :=
    Fin.cases (inB ω (by simp)) (Fin.cases (inB κ (by simp)) (fun _ => inB V (by simp)))
  obtainₛ T, read := ⟪s ∈ B | Dj_backward_d(ω, κ, V, s)⟫
  obtain_dep ⟨S, order, rel⟩ := dj_mouse_wellorder_l C hw (fun s hs => ((read s).mp hs).2.1)
  have xt := (read x).mpr ⟨inB x (by simp), mx, y, (dj_jump_iff_l k).mpr xy, lt⟩
  obtain_dep ⟨s, st, least⟩ := order.least T (fun _ h => h) ⟨x, xt⟩
  obtain_dep ⟨sb, ms, t, move, ts⟩ := (read s).mp st
  have sj := (dj_jump_iff_l k).mp move
  have mt := (u.mouse_l C hw sj).mp ms
  have bound := closed ⟨4, ψ⟩ (List.mem_cons_self ..)
  obtain_dep ⟨b, bb, h⟩ := bound (ρ.push s) (Fin.cases sb par) ⟨t, (arrow s t).mpr sj⟩
  have bt := u.unique_l C hw ((arrow s b).mp h) sj
  obtain_dep ⟨z, tz⟩ := (u.cofinal_l C hw).total ⟨t, dj_mouse_core_l (Z := Z) mt⟩
  have tt := (read t).mpr ⟨bt ▸ bb, mt, z.val, (dj_jump_iff_l k).mpr tz, u.order_l C hw tz sj mt ms ts⟩
  have edge := (rel t s).mpr ⟨tt, st, ts⟩
  rcases least t tt with eq | earlier
  · exact order.irrefl st ((Z.1.eq_of_same_members s t eq).symm ▸ edge)
  · exact order.irrefl st (order.trans st tt st earlier edge)

theoremₛ all_mice_l (mx) : Dj_ult_d k ω κ V x := by
  obtain_dep ⟨y, xy⟩ := (u.cofinal_l C hw).total ⟨x, dj_mouse_core_l (Z := Z) mx⟩
  have im := u.inner_l C hw
  rcases dj_mouse_compare_l C hw mx ((u.mouse_l C hw xy).mp mx) with eq | lt | gt
  · exact Eq.mpr (congrArg (Dj_ult_d k ω κ V) eq) y.property
  · obtain_dep ⟨t, tx⟩ := (lt.construct_l Z hw).enclosed_l Z R Subtype.val im.inj im.full im.ord (t := y)
    exact tx ▸ t.property
  · exact (u.forward_l C hw mx xy gt).elim

theoremₛ equality_l (x : M.Domain) : Dj_ult_d k ω κ V x ↔ Dj_core_d k ω x := by
  refine ⟨u.inclusion_l C hw, fun cx => ?_⟩
  have im := u.inner_l C hw
  obtainₛ o, wo := ⟪ωₛ[L]⟫ via R
  have eq : o.val = ω := KP.kp_omega_image_eq_l m k Subtype.val im.inj im.full wo hw
  have wh : M.IsOmega o.val := eq.symm ▸ hw
  have mice s (ms : Dj_mouse_code_d k o.val s) : ∃ t : L.Domain, t.val = s :=
    ⟨⟨s, u.all_mice_l C hw (eq ▸ ms)⟩, rfl⟩
  obtain_dep ⟨y, _, yx⟩ := (im.dj_core_l Z R wo wh mice x).mp (eq.symm ▸ cx)
  exact yx ▸ y.property

/-- 以 K 为余域的共尾图，供任意公式的初等转移直接调用。 -/
theoremₛ self_l :
    Gf_map_d (M := D) (N := D) (fun a b => Dj_jump_d k ω κ V a.val b.val) := by
  have map := u.cofinal_l C hw
  have im := u.inner_l C hw
  have core := dj_core_inner_l Z ω
  let f : D.Domain → L.Domain := fun x => ⟨x.val, (u.equality_l C hw _).mpr x.property⟩
  constructor
  · intro a
    obtain_dep ⟨b, ab⟩ := map.total a
    exact ⟨⟨b.val, u.inclusion_l C hw b.property⟩, ab⟩
  · intro b
    obtain_dep ⟨a, c, ac, bc⟩ := map.cofinal (f b)
    exact ⟨a, ⟨c.val, u.inclusion_l C hw c.property⟩, ac, bc⟩
  · intro n φ dp cp ρ σ par
    let τ := image_env_l (M := D) (N := L) f σ
    have one := map.delta dp cp ρ τ par
    exact one.trans ((delta0_image_l Subtype.val im.inj im.full dp τ).trans
      (delta0_image_l e core.inj core.full dp σ).symm)

theoremₛ target_l (part : Dj_piece_d k ω κ V X Y j) : Dj_core_d k ω Y := by
  obtain_dep ⟨T, B, q, high, _, xt⟩ := u.cover_l C hw part.1
  obtain_dep ⟨_, _, _, _, _, _, map⟩ := high.2.2.elementary
  exact u.inclusion_l C hw ⟨T, B, q, high, map.1.1.output_mem_of_pairMember (u.value_l C hw part high xt)⟩

end Dj_core_ultra_d

end YesMetaZFC.SetTheory.InnerModel
