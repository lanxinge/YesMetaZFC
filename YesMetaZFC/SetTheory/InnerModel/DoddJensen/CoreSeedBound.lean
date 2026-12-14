import YesMetaZFC.SetTheory.InnerModel.DoddJensen.LowerPowersComplete

/-! # 相对构造在不可数基数上的精确截断

同时固定底参数和待判定集合的传递闭包。正向凝聚相对层号，反向把层号
本身作为第二个参数，使整层落入同一个小传递壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω θ A x T Y : M.Domain}
  (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wt : M.mem ω θ)
  (ht : M.IsCardinal I θ) (ha : Hmem_d I θ A)
include hw wt ht ha

private theoremₛ dj_parameter_pair_l (hx : Hmem_d I θ x) (Φ : List Lr_formula) :
    ∃ μ B j, M.mem μ θ ∧ Lr_map_d k ω B j Φ ∧ M.CardinalLessOrEqual I B μ ∧ Rd_entry_d A A j ∧ Rd_entry_d x x j := by
  obtain_dep ⟨R, r, tr, rt, _, f⟩ := ha
  obtain_dep ⟨S, s, ts, st, _, g⟩ := hx
  obtain_dep ⟨μ, mt, inf, ⟨_, rμ⟩, _, sμ⟩ := ZF.common_cardinal_l I Z ht.1 wt rt st
  have rm := ZF.exists_compositionInjection Z I f rμ
  have sm := ZF.exists_compositionInjection Z I g sμ
  obtainₛ U, un := ⟪R ∪ S⟫
  have tu : M.TransitiveSet U := fun a au z za => (un z).mpr
    (((un a).mp au).imp (fun ar => tr.1 a ar z za) (fun as' => ts.1 a as' z za))
  obtain_dep ⟨B, j, _, _, g, small, _, _, fix⟩ := dj_parameter_hull_l C hw inf Φ tu
    (ZF.infinite_union_two_l I Z hw inf rm sm un) θ A
  exact ⟨μ, B, j, mt, g, small, fix A ((un A).mpr (.inl tr.2.1)), fix x ((un x).mpr (.inr ts.2.1))⟩

theoremₛ dj_seed_bound_l (tc : Tc_d A T) (ly : Relative.Ja_value_d T θ Y) :
    M.mem x Y ↔ Hmem_d I θ x ∧ Dj_mouse_construct_d A x := by
  have inf : M.IsInfiniteCardinal I ω θ := ⟨ht, ZF.exists_inclusionInjection Z I (ht.1.transitive _ wt)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  constructor
  · intro xy
    obtain_dep ⟨a, at', X, lx, xx⟩ := (Relative.ja_limit_l T K lim ly x).mp xy
    obtain_dep ⟨H, hh⟩ := ZF.h_exists_l I Z ht
    have small := (hh a).mp (ZF.h_ordinal_l I Z lim hh at')
    obtain_dep ⟨μ, B, j, mt, g, bm, aa, ii⟩ := dj_parameter_pair_l C hw wt ht ha small []
    have xb := rt_relative_layer_l K g.trans g.ne_l g.native (g.src_l aa) (g.src_l ii) tc lx
    exact ⟨ZF.hmem_of_transitive_l I Z g.trans (g.trans X xb x xx) mt bm, T, tc, θ, Y, ⟨ht.1, ly⟩, xy⟩
  · rintro ⟨hx, cx⟩
    let p : Lr_formula := ⟨2, dj_mouse_construct_m .newest (.bound 1), by simp -implicitDefEqProofs⟩
    obtain_dep ⟨μ, B, j, mt, g, ⟨_, bm⟩, aa, xx⟩ := dj_parameter_pair_l C hw wt ht ha hx [p]
    let N := rt_model_l B g.ne_l
    let l := (KPi.models_iff_l.mp g.native).1
    let a : N.Domain := ⟨A, g.src_l aa⟩
    let u : N.Domain := ⟨x, g.src_l xx⟩
    let ρ : Env N 2 := ⟨Fin.cases a (fun _ => u), fun _ => a⟩
    let η : Env M 2 := ⟨Fin.cases A (fun _ => x), fun _ => A⟩
    have mem : (⟨2, dj_mouse_construct_m .newest (.bound 1), by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ [p] := List.mem_cons_self ..
    have reflect := g.sat_l Z hw mem ρ η (Fin.cases aa (fun _ => xx))
    have c : Dj_mouse_construct_d a u := (dj_mouse_construct_sat_l l ρ .newest (.bound 1)).mp
      (reflect.mpr ((dj_mouse_construct_sat_l k η .newest (.bound 1)).mpr cx))
    obtain_dep ⟨R, i, X, tr, oi, lx, xX, _, ib, _⟩ := rt_dj_construct_l Z g (a := a) (u := u) c
    obtain rfl := tc_unique_l Z.1 tc tr
    obtainₛ _, inc := ⟪i ↪ B⟫ using I via (g.trans i ib)
    have small := ZF.exists_compositionInjection Z I inc bm
    have it : M.mem i θ := by
      rcases KP.ordinal_trichotomy_l k oi ht.1 with e | lt | gt
      · exact (ZF.cardinal_not_le_member_l I Z ht mt (e ▸ small)).elim
      · exact lt
      · obtainₛ _, sub := ⟪θ ↪ i⟫ using I via (oi.transitive θ gt)
        obtain_dep ⟨_, f⟩ := small
        exact (ZF.cardinal_not_le_member_l I Z ht mt (ZF.exists_compositionInjection Z I sub f)).elim
    exact Relative.ja_mono_l _ K (ht.1.transitive i it) lx ly x xX

end YesMetaZFC.SetTheory.InnerModel
