import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseExtract

/-! # 逆坍塌图把有界鼠模型性拉回原像

迭代性由较大模型中真实可迭代的鼠模型复制下来。生成性则由原像模型
本身的生成记录推出，两者分别只用所需的初等性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {ω B j : M.Domain} {Φ : List Lr_formula} (hw : M.IsOmega ω) (h : Lr_map_d k ω B j Φ)
include hw h

theorem dj_lr_iterable_l {D X U b Y V : M.Domain} (sx : Dj_stage_d D X U)
    (ux : M.MemberSubset U X) (it : Dj_iterable_d k b Y V) (vy : M.MemberSubset V Y)
    (db : Rd_entry_d D b j) (xy : Rd_entry_d X Y j) (uv : Rd_entry_d U V j) :
    Dj_iterable_d k D X U := by
  have sy := it.stage_l Z
  obtain_dep ⟨c, R, mx⟩ := spred_exists_l I Z ⟨D, sx.index⟩ ux
  obtain_dep ⟨d, S, my⟩ := spred_exists_l I Z ⟨b, sy.index⟩ vy
  obtain_dep ⟨p, G, q, W, T, tw, src, dst, map, _⟩ := h.graph
  obtain_dep ⟨z, empty⟩ := KP.exists_empty k
  have m : Spred_s0map_d I p G q T j src.1 dst.1 :=
    ⟨map.1, fun φ hc _ => smap_source_l I Z hw src.1 dst.1 map φ hc⟩
  obtain_dep ⟨_, _, lx⟩ := sx.level
  obtain_dep ⟨_, _, ly⟩ := sy.level
  obtain_dep ⟨f, s1, res⟩ := m.restrict_l Z (src.empty_pred_l I empty) (dst.empty_pred_l I empty)
    h.trans tw xy uv mx my (ja_value_trans_l K lx) (ja_value_trans_l K ly)
  have tx : Dj_stage_model_d I X U c U R := ⟨⟨fun x hx => ⟨ux x hx, hx⟩, fun _ _ hx => hx⟩, mx⟩
  have ty : Dj_stage_model_d I Y V d V S := ⟨⟨fun x hx => ⟨vy x hx, hx⟩, fun _ _ hx => hx⟩, my⟩
  balance [it.pullback_l, (s1.s0_l I), ((res.2 D b).mpr ⟨sx.index, db⟩)]

theorem dj_lr_mouse_l {s t D X U : M.Domain} (code : Rd_triple_d s D X U)
    (sx : Dj_stage_d D X U) (ux : M.MemberSubset U X) (st : Rd_entry_d s t j)
    (mouse : Dj_mouse_code_d k ω t) : Dj_iterable_d k D X U := by
  have src := rd_triple_mem_l code h.trans (h.src_l st)
  obtain_dep ⟨b, db⟩ := h.value_l src.1
  obtain_dep ⟨Y, xy⟩ := h.value_l src.2.1
  obtain_dep ⟨V, uv⟩ := h.value_l src.2.2
  let ρ : Env M 4 := ⟨Fin.cases s (Fin.cases D (Fin.cases X (fun _ => U))), fun _ => s⟩
  let η : Env M 4 := ⟨Fin.cases t (Fin.cases b (Fin.cases Y (fun _ => V))), fun _ => t⟩
  let p : Formula 1 4 := rd_triple0_m .newest (.bound 1) (.bound 2) (.bound 3)
  have tr := h.delta_l Z hw p (by simp -implicitDefEqProofs [p]) (rd_triple0_delta_l ..) ρ η
    (Fin.cases st (Fin.cases db (Fin.cases xy (fun _ => uv))))
  have tc : Rd_triple_d t b Y V := (rd_triple0_sat_l Z.1 η _ _ _ _).mp
    (tr.mp ((rd_triple0_sat_l Z.1 ρ _ _ _ _).mpr code))
  obtain_dep ⟨_, _, _, c, m⟩ := mouse
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l tc c
  exact dj_lr_iterable_l Z hw h sx ux m.2.1 m.2.2.1 db xy uv

local_alias "N" => rt_model_l B h.ne_l
local_alias "l" => (KPi.models_iff_l.mp h.native).1
local_alias "e" => (Subtype.val : N.Domain → M.Domain)

theorem Dj_short_run_d.read_l {θ s : N.Domain} {t : M.Domain}
    (run : Dj_short_run_d l ⟨ω, h.omega⟩ θ s) (st : Rd_entry_d s.val t j)
    (mouse : Dj_mouse_code_d k ω t) : Dj_short_d k ω θ.val s.val := by
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l h.trans h.ne_l
  obtain_dep ⟨D, X, U, γ, ρ, p, ⟨z, xu, dz⟩, stg, sub, rt, step, rd, ⟨n, nw, f, inj⟩, op, run⟩ := run
  have code : Rd_triple_d s.val D.val X.val U.val :=
    ⟨z.val, image_kpair_l e full xu, image_kpair_l e full dz⟩
  have stage := dj_stage0_iff_l.mp stg
  obtain_dep ⟨a, oa, lx⟩ := stage.level
  have sx := (dj_stage_image_iff_l l k e ei full oa lx).mp stage
  have ux : M.MemberSubset U.val X.val := fun x hx => sub ⟨x, h.trans U.val U.property x hx⟩ hx
  have it := dj_lr_mouse_l Z hw h code sx ux st mouse
  obtain_dep ⟨β, L, T, ob, ord, seed, hull⟩ := run.read_l Z h.trans h.ne_l l hw
  have fin : Finite_d I ω p.val := ⟨n.val, nw, f.val, KP.kp_injection_image_l l k e ei full inj⟩
  have ords x (hx : M.mem x p.val) : M.IsOrdinal x := by
    let y : N.Domain := ⟨x, h.trans p.val p.property x hx⟩
    exact (rt_ordinal_iff_l h.trans h.ne_l k y).mp (op y hx)
  have cut : Ra_cut_d U.val X.val U.val := ⟨fun x hx => ⟨ux x hx, hx⟩, fun _ _ hx => hx⟩
  have gen : Dj_gen1_d k ω D.val X.val U.val ρ.val p.val := ⟨rd, fin, ords, U.val, β, L, T,
    cut, ob, ord, seed, hull⟩
  have step' := (rt_successor_l h.trans h.ne_l Z.1 ρ γ).mp step
  have m : Dj_mouse1_d k ω D.val X.val U.val :=
    ⟨dj_stage0_iff_l.mpr sx, it, ux, ρ.val, p.val, gen⟩
  exact ⟨D.val, X.val, U.val, γ.val, ρ.val, p.val, code, m, rt, step', gen⟩

end YesMetaZFC.SetTheory.InnerModel
