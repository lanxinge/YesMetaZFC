import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemHull
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneImage
import YesMetaZFC.Model.SetTheory.TransitiveImage

/-! # 规范 Skolem 壳的传递绝对性

公式码、有限参数和选值记录都能沿成员满嵌入往返。取内模型的实际 ω 链，
在外模型中逐阶段检查最小性，因而外模型的任意闭集也包含同一个壳。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

variable (k : M.Models KP) in
/-- 记录壳内各点实际产生的阶段。这里只需每一步的新点都有一个选值来源。 -/
set_predicate Ra_sw_run_d / ra_sw_run_m (ω A C L T H) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ P Q, Formula.satisfies_isFunctionFromTo_iff(Q,ω,P) ∧
    (∀ z, Formula.satisfies_isEmpty_iff(z) → rd_entry0_sat_l(z,T,Q)) ∧
    (∀ i j B E, KP.succ0_sat_l(j,i) → rd_entry0_sat_l(i,B,Q) → rd_entry0_sat_l(j,E,Q) →
      ∀ y ∈ E, y ∈ B ∨ Ra_sw_value_d(ω,A,C,L,B,y)) ∧ Cc_union_d(Q,H)⟫

theorem Ra_sw_hull_d.run_l (Z : M.Models ZF) {ω A C L T H β : M.Domain} (hw : M.IsOmega ω)
    (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β C L)
    (h : Ra_sw_hull_d (ZF.modelsKP Z) ω A C L T H) :
    Ra_sw_run_d (ZF.modelsKP Z) ω A C L T H := by
  obtain_dep ⟨_, _, P, Q, _, read, hP, hQ, zero, step, un, _⟩ := h.chain_l Z hw ob ord
  refine ⟨P, Q, hQ, zero, ?_, un⟩
  intro i j B E ij ib je y ye
  exact ((step i j B E ij ib je y).mp ye).imp id
    (ra_sw_table_value_l Z hw read ((hP B).mp (hQ.output_mem_of_pairMember ib))).mp

section
variable (k : M.Models KP) (W : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)

local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
include k W ei full

/-- 只由产生记录即可在目标模型中证明最小性；源模型只需 KP。 -/
theorem Ra_sw_run_d.minimal_l {ω A C L T H : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (h : Ra_sw_run_d k ω A C L T H)
    (B : N.Domain) (hTB : N.MemberSubset (e T) B) (hB : Ra_sw_closed_d l (e ω) (e A) (e C) (e L) B) :
    N.MemberSubset (e H) B := by
  obtain_dep ⟨P, Q, hQ, zero, step, un⟩ := h
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  have up {i B : M.Domain} (hi : M.PairMember I i B Q) : N.PairMember J (e i) (e B) (e Q) :=
    KP.kp_edge_image_l k l e ei full hi
  have down {i B : N.Domain} (hi : N.PairMember J i B (e Q)) := (image_entries_l e full hQ.1.1 i B).mp hi
  have un' : Cc_union_d J (e Q) (e H) := by
    intro x
    constructor
    · intro hx
      obtain_dep ⟨y, hy, rfl⟩ := (full H x).mp hx
      obtain_dep ⟨i, B, hi, hyB⟩ := (un y).mp hy
      exact ⟨e i, e B, up hi, mem.mpr hyB⟩
    · rintro ⟨i, B, hi, hx⟩
      obtain_dep ⟨j, D, hj, rfl, rfl⟩ := down hi
      obtain_dep ⟨y, hy, rfl⟩ := (full D x).mp hx
      exact mem.mpr ((un y).mpr ⟨j, D, hj, hy⟩)
  have zero' z (hz : ∀ x, ¬ N.mem x z) : N.PairMember J z (e T) (e Q) := by
    obtain_dep ⟨a, ha⟩ := KP.exists_empty k
    have eq : e a = z := W.1.eq_of_same_members _ _ (fun x =>
      iff_of_false (fun hx => ((full a x).mp hx).elim fun y hy => ha y hy.1) (hz x))
    exact eq ▸ up (zero a ha)
  have succ {i j : M.Domain} (hij : N.SuccessorOf (e j) (e i)) : M.SuccessorOf j i := by
    let ρ : Env M 2 := (⟨fun _ => j, fun _ => j⟩ : Env M 1).push i
    exact (KP.succ0_sat_l k.1 ρ (.bound 1) .newest).mp
      ((delta0_image_l e ei full (KP.succ0_delta_l (.bound 1) .newest) ρ).mpr
        ((KP.succ0_sat_l l.1 (image_env_l e ρ) (.bound 1) .newest).mpr hij))
  refine un'.subset_of_step_l J W hw' (KP.kp_function_from_to_image_l k l e ei full hQ) zero' hTB ?_
  intro i j X Y hij hi hj hXB x hx
  obtain_dep ⟨i₀, X₀, hi₀, rfl, rfl⟩ := down hi
  obtain_dep ⟨j₀, Y₀, hj₀, rfl, rfl⟩ := down hj
  obtain_dep ⟨y, hy, rfl⟩ := (full Y₀ x).mp hx
  rcases step i₀ j₀ X₀ Y₀ (succ hij) hi₀ hj₀ y hy with hyX | v
  · exact hXB _ (mem.mpr hyX)
  · obtain_dep ⟨u, hu, a, n, F, r, hF, i, hi, b, hb, s, fs, hy, val⟩ := v
    exact hB.2 (e u) (hXB _ (mem.mpr hu)) (e a) (e n) (e F) (e r)
      (image_ss1_formula_l k l e ei full hw hw' hF) (e i) (mem.mpr hi) (e b) (mem.mpr hb) (e s)
      ((KP.kp_function_from_to_image_l k l e ei full fs).mono_target_l J hXB) (e y) (mem.mpr hy)
      ((Ra_sw_val_d.image_iff_l k l e ei full).mp val)

end

variable (Z : M.Models ZF) (W : N.Models ZF)
  (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)

local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
local_alias "I" => kp_pair_l k
local_alias "J" => kp_pair_l l
include Z W ei full

theorem ra_sw_value_image_l {ω A C L H : M.Domain} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (x : N.Domain) :
    Ra_sw_value_d l (e ω) (e A) (e C) (e L) (e H) x ↔
    ∃ y, Ra_sw_value_d k ω A C L H y ∧ e y = x := by
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  have val {u a i s y : M.Domain} := Ra_sw_val_d.image_iff_l k l e ei full
    (A := A) (C := C) (L := L) (u := u) (a := a) (i := i) (s := s) (x := y)
  constructor
  · rintro ⟨u, hu, a, n, F, r, hF, i, hi, b, hb, s, fs, hx, hₓ⟩
    obtain_dep ⟨u₀, uH, rfl⟩ := (full H u).mp hu
    obtain_dep ⟨i₀, iw, rfl⟩ := (full ω i).mp hi
    obtain_dep ⟨j, s₀, jw, fs₀, rfl, rfl⟩ := image_finite_function_pull_l Z W e ei full hw hw' hb fs
    obtain_dep ⟨a₀, n₀, F₀, r₀, hF₀, rfl, rfl, rfl, rfl⟩ := image_ss1_formula_pull_l Z W e ei full hw hw' hF
    obtain_dep ⟨y, hy, rfl⟩ := (full C x).mp hx
    exact ⟨y, ⟨u₀, uH, a₀, n₀, F₀, r₀, hF₀, i₀, iw, j, jw, s₀, fs₀, hy, val.mpr hₓ⟩, rfl⟩
  · rintro ⟨y, ⟨u, hu, a, n, F, r, hF, i, hi, b, hb, s, fs, hy, hₓ⟩, rfl⟩
    exact ⟨e u, mem.mpr hu, e a, e n, e F, e r, image_ss1_formula_l k l e ei full hw hw' hF,
      e i, mem.mpr hi, e b, mem.mpr hb, e s, KP.kp_function_from_to_image_l k l e ei full fs, mem.mpr hy, val.mp hₓ⟩

theorem Ra_sw_hull_d.transitive_image_l {ω A β C L T H : M.Domain}
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β C L)
    (h : Ra_sw_hull_d k ω A C L T H) : Ra_sw_hull_d l (e ω) (e A) (e C) (e L) (e T) (e H) := by
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  refine ⟨KP.kp_sub_image_l e full h.1, ⟨KP.kp_sub_image_l e full h.2.1.1, ?_⟩, ?_⟩
  · intro u hu a n F r hF i hi b hb s fs x hx hₓ
    obtain_dep ⟨y, ⟨v, hv, a₀, n₀, F₀, r₀, hF₀, i₀, hi₀, j, hj, s₀, fs₀, hy, hᵧ⟩, rfl⟩ :=
      (ra_sw_value_image_l Z W e ei full hw hw' x).mp ⟨u, hu, a, n, F, r, hF, i, hi, b, hb, s, fs, hx, hₓ⟩
    exact mem.mpr (h.2.1.2 v hv a₀ n₀ F₀ r₀ hF₀ i₀ hi₀ j hj s₀ fs₀ y hy hᵧ)
  · exact (h.run_l Z hw ob ord).minimal_l k W e ei full hw hw'

end YesMetaZFC.SetTheory.InnerModel
