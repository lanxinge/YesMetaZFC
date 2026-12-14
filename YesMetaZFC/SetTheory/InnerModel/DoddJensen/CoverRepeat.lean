import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSequence
import YesMetaZFC.SetTheory.Ideal.CountableSeparation

/-! # 把原像中可数交的失败转化为平稳分离

逐项取像。每个像集包含临界点，而没有更小的公共点。
在目标幂集的指定编号下，这些集合的编号都严格低于临界点，且有共同上界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A P e U V : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF) (hw : M.IsOmega ω)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Ideal
namespace Dj_lift_d
variable (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include h hw

theoremₛ club_mem_l {L D} (club : Oc_club_d δ D) (ld : Rd_entry_d L D j) :
    M.mem κ D := by
  have m := h.toLr_map_d
  let φ := oc_unbounded_m (.newest : Term 2) (.bound 1)
  let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
  have sat a b : Formula.satisfies (ρ a b) φ ↔ Oc_unbounded_d a b := oc_unbounded_sat_l ..
  have eq := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (oc_unbounded_delta_l ..)
    (ρ κ L) (ρ δ D) (Fin.cases h.move (fun _ => ld))
  have un := (sat κ L).mp (eq.mpr ((sat δ D).mpr club.2))
  have hit x (xk : M.mem x κ) : ∃ y, M.mem y κ ∧ M.mem x y ∧ M.mem y D := by
    obtain_dep ⟨y, yl, xy⟩ := un x xk
    obtain_dep ⟨z, yz⟩ := m.value_l (m.trans L (m.src_l ld) y yl)
    have zd := (m.mem_l Z hw yz ld).mp yl
    have yk := (m.mem_l Z hw yz h.move).mpr (club.1.1 z zd)
    exact ⟨y, yk, xy, (m.unique_l yz (h.fixed y yk)) ▸ zd⟩
  obtain_dep ⟨y, yk, _, yd⟩ := hit μ h.lower
  exact club.1.2 κ h.upper ⟨⟨y, yk, yd⟩, hit⟩

private theoremₛ index_low_l {x y f b} (xy : Rd_entry_d x y j) (fe : Rd_entry_d f e j)
    (num : M.IsSetInjectionFromTo I e P δ) (yb : Rd_entry_d y b e) : M.mem b κ := by
  let φ := Formula.existsMem (.newest : Term 3) (rd_entry0_m (.bound 2) .newest (.bound 3))
  let ρ (v a g : M.Domain) : Env M 3 := ⟨fun i => [v,a,g].get i, fun _ => v⟩
  have sat v a g : Formula.satisfies (ρ v a g) φ ↔ ∃ i, M.mem i v ∧ Rd_entry_d a i g := by
    simp only [φ, Formula.satisfies_existsMem_iff, rd_entry0_sat_l Z.1]
    rfl
  have m := h.toLr_map_d
  have eq := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ]) (.existsMem _ (rd_entry0_delta_l ..))
    (ρ κ x f) (ρ δ y e) (Fin.cases h.move (Fin.cases xy (Fin.cases fe (fun i => i.elim0))))
  obtain_dep ⟨i, ik, xi⟩ := (sat κ x f).mp (eq.mpr ((sat δ y e).mpr
    ⟨b, num.1.output_mem_of_pairMember yb, yb⟩))
  exact num.1.1.2 y i b ((m.entry_l Z hw xy (h.fixed i ik) fe).mp xi) yb ▸ ik

theoremₛ repeat_cc_l .. (wide : Lr_wide_d ω κ)
    (pow : Dj_power_d k ω δ P) (num fe)
    (rep : Oc_repeat_d ω P e κ) (u : Ed_filter_d I j κ κ U)
    (vu : M.MemberSubset V U) (va : M.MemberSubset V A) : Dj_cc_d ω κ V := by
  intro F fn
  apply Classical.byContradiction
  intro empty
  have m := h.toLr_map_d
  obtain_dep ⟨_, _, _, _, _, _, _, _, map, _⟩ := m.graph
  have fb := fn.mono_target_l (C := B) fun x xv => h.subLevel x (va x xv)
  obtain_dep ⟨G, fg, comp⟩ := ZF.exists_compositionFunction Z I (fn0_function_l k fb) map.1.1
  have image i y (iy : Rd_entry_d i y G) : M.mem κ y ∧ M.mem y P := by
    obtain_dep ⟨_, x, ix, xy⟩ := (comp i y).mp iy
    have xv := (fn.bound_l ix).2
    obtain_dep ⟨sub, y', xy', ky⟩ := (u x).mp (vu x xv)
    have law := m.delta_l Z hw (Formula.subset (.newest : Term 2) (.bound 1)) (by simp -implicitDefEqProofs)
      (.atom ..) ⟨Fin.cases x (fun _ => κ), fun _ => x⟩ ⟨Fin.cases y (fun _ => δ), fun _ => y⟩
      (Fin.cases xy (fun _ => h.move))
    simp only [Formula.satisfies_subset_iff] at law
    exact ⟨m.unique_l xy' xy ▸ ky, (pow y).mpr ⟨law.mp sub, h.target x y (va x xv) xy⟩⟩
  have fp : Fn0_d ω P G := (fn0_of_function_l k fg).retarget_l fun i y iy => (image i y iy).2
  obtain_dep ⟨g, idx, lift⟩ := ZF.exists_compositionFunction Z I (fn0_function_l k fp) num.1
  have fk : Fn0_d ω κ g := (fn0_of_function_l k idx).retarget_l (by
    intro i b ib
    obtain_dep ⟨_, y, iy, yb⟩ := (lift i b).mp ib
    obtain_dep ⟨_, x, _, xy⟩ := (comp i y).mp iy
    exact h.index_low_l Z hw xy fe num yb)
  obtain_dep ⟨γ, gk, bound⟩ := wide g fk
  apply rep G fp ⟨γ, gk, ?_⟩
  · refine ⟨fun i y iy => (image i y iy).1, ?_⟩
    rintro ⟨z, zk, common⟩
    apply empty
    refine ⟨z, zk, fun i x ix => ?_⟩
    obtain_dep ⟨y, xy⟩ := m.value_l (fb.bound_l ix).2
    exact (m.mem_l Z hw (h.fixed z zk) xy).mpr
      (common i y ((comp i y).mpr ⟨(fn.bound_l ix).1, x, ix, xy⟩))
  · intro i y iy
    obtain_dep ⟨b, _, yb⟩ := num.1.2.2 y (fp.bound_l iy).2
    exact ⟨b, bound i b ((lift i b).mpr ⟨(fp.bound_l iy).1, y, iy, yb⟩), yb⟩

end Dj_lift_d

end YesMetaZFC.SetTheory.InnerModel
