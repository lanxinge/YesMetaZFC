import YesMetaZFC.SetTheory.InnerModel.DoddJensen.TowerMinimum

/-! # 在承载层内沿两列代表统一选取复合关系的中间项
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ L U δ V j X Y H : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Dj_pick_d / dj_pick_m (δ D R S f g z i) in M using e :=
  ⟪∃ x ∈ D, ∃ y ∈ D, rd_entry0_sat_l(i,x,f) ∧ rd_entry0_sat_l(i,y,g) ∧
    ((rd_entry0_sat_l(x,z,R) ∧ rd_entry0_sat_l(z,y,S)) ∨
    (¬ Dj_middle_d(D,R,S,x,y) ∧ Formula.satisfies_extensionalEq_iff_eq(z,δ)))⟫

namespace Dj_tower_d
variable (t : Dj_tower_d k Λ ω κ L U δ V j X Y H)
include t


theoremₛ range_l (a : Dj_node_m ω H) : M.MemberSubset a.A a.D := by
  obtain ⟨p, _, _, _, _, ran⟩ := (t.present_l Z a).base_l Z
  exact fun y ya => ((ran y).mp ya).elim fun _ xy => (p.inject_l Z).1.output_mem_of_pairMember xy

theoremₛ select_l {a : Dj_node_m ω H} {R S f g : M.Domain} (cr : M.mem R Λ) (cs : M.mem S Λ)
    (mins : Dj_minima_d k Λ a.D a.A R S) (fg : M.mem f a.G) (gg : M.mem g a.G) :
    ∃ h, M.mem h a.G ∧ ∀ i x y z, Rd_entry_d i x f → Rd_entry_d i y g → Rd_entry_d i z h →
      Dj_middle_d a.D R S x y → Rd_entry_d x z R ∧ Rd_entry_d z y S := by
  have pool := t.pool_l Z a
  obtain ⟨ff, cf⟩ := (pool.2 _).mp fg
  obtain ⟨gf, cg⟩ := (pool.2 _).mp gg
  have sub := t.range_l Z a
  have da := ((t.present_l Z a).critical_l Z t.limit.1).hit
  have cd := ((t.present_l Z a).base_l Z).2.2.1
  obtain_dep ⟨O, co, wo, min⟩ := mins.order
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ dj_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 1) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.disj (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) (.conj (.neg (dj_middle_delta_l ..)) (.atom ..)))))) }
  let ρ : Env M 6 := ⟨fun i => [δ,a.D,R,S,f,g].get i, fun _ => δ⟩
  have read {i x y} (ix : Rd_entry_d i x f) (iy : Rd_entry_d i y g) z :
      φ.denote ρ z i ↔ (Rd_entry_d x z R ∧ Rd_entry_d z y S) ∨ (¬ Dj_middle_d a.D R S x y ∧ z = δ) := by
    have sat : φ.denote ρ z i ↔ Dj_pick_d δ a.D R S f g z i := readₛ dj_pick_sat_l Z.1 ..
    refine sat.trans ⟨?_, fun h => ⟨x, sub _ (ff.bound_l ix).2, y, sub _ (gf.bound_l iy).2, ix, iy, h⟩⟩
    rintro ⟨_, _, _, _, iu, iv, h⟩
    exact (fn0_function_l k ff).1.2 i _ _ iu ix ▸ (fn0_function_l k gf).1.2 i _ _ iv iy ▸ h
  have ex i (ik : M.mem i κ) : ∃ v, M.mem v a.A ∧ Rw_fiber_min_d (φ.denote ρ) a.D O v i := by
    obtain_dep ⟨x, xa, ix⟩ := ff.2.1 i ik
    obtain_dep ⟨y, ya, iy⟩ := gf.2.1 i ik
    by_cases mid : Dj_middle_d a.D R S x y
    · obtain_dep ⟨v, va, xv, vy, least⟩ := min x y xa ya mid
      refine ⟨v, va, sub _ va, (read ix iy v).mpr (.inl ⟨xv, vy⟩), fun w wd lt h => ?_⟩
      exact (((read ix iy w).mp h).resolve_right fun e => e.1 mid).elim (least w wd lt)
    · refine ⟨δ, da, sub _ da, (read ix iy δ).mpr (.inr ⟨mid, rfl⟩), fun w wd lt h => ?_⟩
      have eq := (((read ix iy w).mp h).resolve_left fun e => mid ⟨w, wd, e⟩).2
      exact wo.linear.2.1.1 δ (sub _ da) (eq ▸ lt)
  have par : ∀ i, M.mem (ρ.bound i) Λ :=
    Fin.cases (t.host.trans_l Z _ cd _ (sub _ da)) (Fin.cases cd (Fin.cases cr (Fin.cases cs
      (Fin.cases cf (Fin.cases cg (fun i => i.elim0))))))
  obtain_dep ⟨_,_,oa,lev⟩ := t.host.2
  obtain_dep ⟨h, ch, fh, sel⟩ := ja_bounded_choice_l Z oa lev t.host.1 cd co wo φ ρ par
    (fun i ik => (ex i ik).imp fun _ e => ⟨e.2.1, e.2.2.1⟩)
  refine ⟨h, (pool.2 h).mpr ⟨fh.retarget_l ?_, ch⟩, fun i x y z ix iy iz mid => ?_⟩
  · intro i v iv
    obtain_dep ⟨w, wa, least⟩ := ex i (fh.bound_l iv).1
    exact rw_fiber_min_unique_l k wo least ((sel i v).mp iv).2 ▸ wa
  · exact ((read ix iy z).mp ((sel i z).mp iz).2.2.1).resolve_right fun e => e.1 mid

end Dj_tower_d

end YesMetaZFC.SetTheory.InnerModel
