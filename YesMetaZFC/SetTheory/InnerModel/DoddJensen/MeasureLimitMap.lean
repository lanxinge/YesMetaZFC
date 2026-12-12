import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLimitRaw

/-! # 从各阶段到极限坍塌的实际嵌入图

一个阶段元素沿标号、商投影、坍塌图得到唯一的目标值。此图保持并反映真实
隶属和测度谓词，沿原过渡图交换，且任意有限组极限元素在同一后续阶段有代表。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Dj_lim_rep_d / dj_lim_rep_m (q F i x y) in M :=
  ⟪∃ u B, kpair_sat_l(u, i, x) ∧ rd_entry_sat_l(u, B, q) ∧ rd_entry_sat_l(B, y, F)⟫

theorem dj_lim_atom_l (k : M.Models KP) {α L Q G A p H R q C S E Y F V D i c X S₀ U x y z t : M.Domain}
    (sys : It_system_d α L Q G A p H R) (lim : Di_limit_d A p H R q C S)
    (mem : Di_mem_d C S E) (iso : Wc_iso_d C E Y F) (mark : Di_mark_d S Y F V)
    (hq : Fn0_d α D Q) (ic : Rd_entry_d i c Q) (stage : Spred_d (kp_pair_l k) c X U S₀)
    (rx : Dj_lim_rep_d q F i x z) (ry : Dj_lim_rep_d q F i y t) :
    (M.mem x y ↔ M.mem z t) ∧ (M.mem x U ↔ M.mem z V) := by
  obtain_dep ⟨u, B, ux, uq, bz⟩ := rx
  obtain_dep ⟨v, K, vy, vq, kt⟩ := ry
  have uA := (lim.projection.bound_l uq).1
  have vA := (lim.projection.bound_l vq).1
  have ui := (sys.tags.index u i x ux).mpr uA
  have vi := (sys.tags.index v i y vy).mpr vA
  have uu := sys.system.identity u uA
  have atStage := di_mem_at_l sys.system lim mem uq vq ui vi uu (sys.system.identity v vA)
  have rel := iso.member B (iso.function.bound_l bz).1 K (iso.function.bound_l kt).1 z (iso.function.bound_l bz).2
    t (iso.function.bound_l kt).2 bz kt
  have diag := ((spred_read_l (kp_pair_l k) k stage x x).1).symm.trans
    (dj_tag_rel_l sys.tags hq ic stage.1.1 ux ux ui ui).symm
  have raw := (lim.relation u u B B uq uq).trans (sys.system.rel_at_l ui ui uu uu)
  exact ⟨(dj_tag_mem_l k sys.tags hq ic stage ux vy ui vi).symm.trans (atStage.symm.trans rel),
    diag.trans (raw.symm.trans (di_mark_read_l iso mark bz).symm)⟩

/-- 对给定阶段，取商后坍塌是一个实际集合单射。 -/
theorem dj_lim_project_l (Z : M.Models ZF) {α L Q G A p H R q C S E Y F D i c X S₀ : M.Domain}
    (sys : It_system_d α L Q G A p H R) (lim : Di_limit_d A p H R q C S) (iso : Wc_iso_d C E Y F)
    (hq : Fn0_d α D Q) (ic : Rd_entry_d i c Q) (stage : Smdl_d (kp_pair_l (ZF.modelsKP Z)) c X S₀) :
    ∃ j, M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) j X Y ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ Dj_lim_rep_d q F i x y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let ρ : Env M 3 := ⟨fun r => [i,F,q].get r, fun _ => i⟩
  let φ : BinarySchema 3 := { code := closedₛ dj_lim_rep_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat x y : φ.denote ρ x y ↔ Dj_lim_rep_d q F i x y := by
    simp only [φ, schema_eval, dj_lim_rep_sat_l Z.1]; rfl
  have one {x y z : M.Domain} (hy : Dj_lim_rep_d q F i x y) (hz : Dj_lim_rep_d q F i x z) : y = z := by
    obtain_dep ⟨u, B, ux, uq, by'⟩ := hy
    obtain_dep ⟨v, D, vx, vq, dz⟩ := hz
    obtain rfl := I.unique ux vx
    have eq := (fn0_function_l k lim.projection).1.2 u B D uq vq
    exact (fn0_function_l k iso.function).1.2 B y z by' (eq.symm ▸ dz)
  obtain_dep ⟨j, jfn, spec⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := Y)
    (fun x hx => by
      obtain ⟨u, ux⟩ := I.total i x
      have uA := (sys.tags.nodes u).mpr ⟨i, x, (hq.bound_l ic).1, ux, c, X, S₀, ic, stage.1, hx⟩
      obtain_dep ⟨B, hB, uq⟩ := lim.projection.2.1 u uA
      obtain_dep ⟨y, _, by'⟩ := iso.function.2.1 B hB
      exact ⟨y, (sat x y).mpr ⟨u, B, ux, uq, by'⟩⟩)
    (fun x _ y z hy hz => one ((sat x y).mp hy) ((sat x z).mp hz))
    (fun x y _ hy => by
      obtain_dep ⟨_, _, _, _, by'⟩ := (sat x y).mp hy
      exact (iso.function.bound_l by').2)
  have read x y : Rd_entry_d x y j ↔ M.mem x X ∧ Dj_lim_rep_d q F i x y :=
    (spec x y).trans (and_congr_right fun _ => sat x y)
  refine ⟨j, ⟨jfn, ?_⟩, read⟩
  intro x y z hx hy
  obtain_dep ⟨u, B, ux, uq, bz⟩ := ((read x z).mp hx).2
  obtain_dep ⟨v, K, vy, vq, kz⟩ := ((read y z).mp hy).2
  have eq := iso.injective B (iso.function.bound_l bz).1 K (iso.function.bound_l kz).1 z (iso.function.bound_l bz).2 bz kz
  have ui := (sys.tags.index u i x ux).mpr (lim.projection.bound_l uq).1
  have vi := (sys.tags.index v i y vy).mpr (lim.projection.bound_l vq).1
  have uv := (sys.system.eq_at_l ui vi).mp ((lim.kernel u v B K uq vq).mp eq)
  exact (kpair_injective_l M (uv ▸ ux) vy).2

theorem dj_lim_rep_comp_l (k : M.Models KP) {α L Q G A p H R q C S F i j f x y z : M.Domain}
    (sys : It_system_d α L Q G A p H R) (lim : Di_limit_d A p H R q C S)
    (hj : M.mem j α) (hf : It_map_d G i j f) (hxy : Rd_entry_d x y f) (hy : Ep_at_d Q j y)
    (rep : Dj_lim_rep_d q F i x z) : Dj_lim_rep_d q F j y z := by
  obtain_dep ⟨u, B, ux, uq, bz⟩ := rep
  obtain ⟨v, vy⟩ := (kp_pair_l k).total j y
  have vA := (sys.tags.nodes v).mpr ⟨j, y, hj, vy, hy⟩
  have uv := (sys.arrows u v i j x y ux vy).mpr ⟨(lim.projection.bound_l uq).1, vA, f, hf, hxy⟩
  obtain_dep ⟨K, _, vq⟩ := lim.projection.2.1 v vA
  exact ⟨v, B, vy, (lim.commute_l sys.system uv uq vq).symm ▸ vq, bz⟩

theorem dj_lim_common_l (k : M.Models KP) {α L Q G A p H R q C S E Y F D i : M.Domain}
    (sys : It_system_d α L Q G A p H R) (lim : Di_limit_d A p H R q C S) (iso : Wc_iso_d C E Y F)
    (hq : Fn0_d α D Q) (hi : M.mem i α)
    (models : ∀ j c, Rd_entry_d j c Q → ∃ X R', Smdl_d (kp_pair_l k) c X R')
    {n} (y : Fin n → M.Domain) (hy : ∀ r, M.mem (y r) Y) :
    ∃ j c X R', Rd_entry_d i j L ∧ Rd_entry_d j c Q ∧ Smdl_d (kp_pair_l k) c X R' ∧
      ∃ x : Fin n → M.Domain, ∀ r, M.mem (x r) X ∧ Dj_lim_rep_d q F j (x r) (y r) := by
  have ex r := iso.onto (y r) (hy r)
  let B r := Classical.choose (ex r)
  have bx r := Classical.choose_spec (ex r)
  have ex' r := (lim.range (B r)).mp (bx r).1
  let u r := Classical.choose (ex' r)
  have uq r := Classical.choose_spec (ex' r)
  obtain_dep ⟨j, hj, ij, v, vv⟩ := sys.system.finite_future_l hi u (fun r => (lim.projection.bound_l (uq r)).1)
  obtain_dep ⟨c, _, jc⟩ := hq.2.1 j hj
  obtain_dep ⟨X, R', stage⟩ := models j c jc
  have label r := sys.tags.label_l (vv r).1
  let x r := Classical.choose (label r)
  have data r := Classical.choose_spec (label r)
  refine ⟨j, c, X, R', ij, jc, stage, x, fun r => ⟨(ep_at_read_l hq jc stage.1).mp (data r).2, ?_⟩⟩
  obtain_dep ⟨K, _, vq⟩ := lim.projection.2.1 (v r) (sys.tags.projection.bound_l (vv r).1).1
  exact ⟨v r, B r, (data r).1, (lim.commute_l sys.system (vv r).2 (uq r) vq).symm ▸ vq, (bx r).2⟩

end YesMetaZFC.SetTheory.InnerModel
