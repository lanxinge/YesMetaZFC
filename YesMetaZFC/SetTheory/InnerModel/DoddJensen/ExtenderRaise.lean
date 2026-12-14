import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderLevel

/-! # 扩张后重新获得带谓词初段的表示
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j A G T F : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_extension_d
variable (s : Dj_extension_d k ω κ X U δ Y V j A G T F)
  {Q L D W p : M.Domain} (pool : Dj_pool_d Λ κ A G) (sq : M.IsCartesianProduct I Q κ κ)
  (full : ∀ R, M.MemberSubset R Q → M.mem R Λ → M.mem R X)
  (choice : Dj_choice_d κ X G) (origin : ∀ a, M.mem a U → M.MemberSubset a κ)
  (target : ∀ a, M.mem a V → M.MemberSubset a δ) (pres : Dj_present_d k Λ κ L U δ D W p A)
include s pool sq full choice origin target pres

theoremₛ principal_cut_l {m a b x y} (main : Dj_principal_d κ δ A G T F m)
    (ax : Rd_entry_d a x m) (by' : Rd_entry_d b y m) (cut : Ra_cut_d W a b) : Ra_cut_d V x y := by
  obtain_dep ⟨_, f, fg, cf, _, _, _⟩ := (main.2 a x).mp ax
  obtain_dep ⟨_, g, gg, cg, _, _, _⟩ := (main.2 b y).mp by'
  obtain_dep ⟨ξ, xd⟩ := s.ne
  refine s.cut_l Z pool sq full choice origin target pres xd fg gg (s.const_at_l Z main xd fg cf ax)
    (s.const_at_l Z main xd gg cg by') ((s.principal_l Z xd).mono_l ?_)
  intro i ik u v iu iv
  exact (fn0_function_l k (s.functions _ fg)).1.2 i a u (cf i ik) iu ▸
    (fn0_function_l k (s.functions _ gg)).1.2 i b v (cg i ik) iv ▸ cut

theoremₛ principal_map_finite_l {m V'} (main)
    (trace : Ra_cut_d V T V') : Ra_fin_map_d k A W T V' m := by
  have abs {n} {φ : Formula 1 n} (d : φ.IsDelta0) (c : φ.FreeClosed) :=
    s.principal_delta_l Z main choice d c
  refine ⟨s.principal_inj_l Z main, ?_, ?_, ?_, ?_⟩
  · intro a b x y ax by'
    let ρ (a b : M.Domain) : Env M 2 := ⟨Fin.cases a (fun _ => b), fun _ => a⟩
    have test := abs (φ := .mem (.newest : Term 2) (.bound 1)) (.mem ..) ⟨rfl, rfl⟩
      (ρ a b) (ρ x y) (Fin.cases ax (fun _ => by'))
    rw [Formula.satisfies_mem_iff, Formula.satisfies_mem_iff] at test
    exact test
  · intro a x ax ta
    let ρ (a : M.Domain) : Env M 1 := ⟨fun _ => a, fun _ => a⟩
    have test := abs (Formula.isTransitive_delta0 (.newest : Term 1))
      (Formula.isTransitive_freeClosed _ rfl) (ρ a) (ρ x) (fun _ => ax)
    exact (Formula.satisfies_isTransitive_iff ..).mp (test.mp ((Formula.satisfies_isTransitive_iff ..).mpr ta))
  · intro a b x y ax by' cut
    have out := s.principal_cut_l Z pool sq full choice origin target pres main ax by' cut
    have sub := s.trans_l Z x (main.1.bound_l ax).2
    exact ra_cut_iff_l.mpr fun i => (ra_cut_iff_l.mp out i).trans (and_congr_right fun ix =>
      ((ra_cut_iff_l.mp trace i).trans (and_iff_right (sub i ix))).symm)
  · intro r a b c d u v w z au bv cw dz val
    let ρ (a b c d : M.Domain) : Env M 4 := ⟨fun i => [a,b,c,d].get i, fun _ => a⟩
    let φ := rd_graph_m r (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
    have read a b c d : Formula.satisfies (ρ a b c d) φ ↔ Rd_fun_d r a b c d := rd_graph_sat_l k ..
    have eq := abs (φ := φ) (rd_graph_delta_l ..) (rd_graph_closed_l _ _ _ _ _ rfl rfl rfl rfl)
      (ρ a b c d) (ρ u v w z) (Fin.cases au (Fin.cases bv (Fin.cases cw (Fin.cases dz (fun i => i.elim0)))))
    exact (read u v w z).mp (eq.mp ((read a b c d).mpr val))

/-- 目标入层后，得到与原模型同源的下一张表示。保留常值图和交换关系，
以便逐层提升能被搬运的公式复杂度。 -/
theoremₛ raise_l (cv : M.mem V Λ) (ct : M.mem T Λ) (fixed : ∀ i, M.mem i κ → Rd_entry_d i i j) :
    ∃ m V' q A', Dj_principal_d κ δ A G T F m ∧ Ra_cut_d V T V' ∧
      Dj_present_d k Λ κ L U δ T V' q A' ∧
      ∀ x y z, Rd_entry_d x y p → Rd_entry_d y z m → Rd_entry_d x z q := by
  obtain ⟨base, _, cd, _, low, ran⟩ := pres.base_l Z
  have sub : M.MemberSubset A D := fun y ya => ((ran y).mp ya).elim fun _ xy =>
    (base.inject_l Z).1.output_mem_of_pairMember xy
  have crit := pres.critical_l Z s.limit.1
  obtain_dep ⟨m, main⟩ := s.principal_map_l Z (fun x xa => (pool.stock_l Z).constant_l Z cd sub (pool.1.trans_l Z _ cd x (sub x xa)) xa)
  obtain_dep ⟨V', cut⟩ := ra_cut_exists_l k V T
  have main' := s.principal_map_finite_l Z pool sq full choice origin target pres main cut
  have small : Ra_fin_map_d k L U A W p := by
    have orig := (ra_fin_map_iff_l k).mp pres.2.2.2.2.2.2.1
    have fn := fn0_of_function_l k orig.inject.1
    have fa := fn.retarget_l (C := A) fun x y xy => (ran y).mpr ⟨x, xy⟩
    exact ⟨⟨fn0_function_l k fa, orig.inject.2⟩, orig.member, orig.transitive, orig.cut, orig.rud⟩
  obtain_dep ⟨q, next, leg⟩ := small.comp_l Z main'
  obtainₛ A', ran' := ⟪ranₛ(q)⟫ via next.inject.1
  obtain_dep ⟨b, ob, lt⟩ := s.level_l Z pool sq full choice origin target pres
  have kt := main.1.2.1 δ crit.hit
  obtain_dep ⟨v, _, dv⟩ := kt
  have eq := s.constant_subset_l Z pool sq full crit s.move (fun _ h => h) (fun _ h => h)
    (fun i ik => iff_of_true ik (crit.above i ik)) ((main.2 _ _).mp dv).2
  refine ⟨m, V', q, A', main, cut, ⟨base.level, ⟨b, ob, ja_value_trace_l K ob lt cut⟩, pres.2.2.1,
    (fun x xv => (cut.1 x xv).1), ct, pool.1.cut_l Z cv ct cut, (ra_fin_map_iff_l k).mpr next,
    leg κ δ δ base.move (eq ▸ dv), ?_, ran'⟩, leg⟩
  intro i ik
  obtain_dep ⟨z, _, iz⟩ := main.1.2.1 i (crit.lower i ik)
  have part := s.limit.1.transitive i ik
  have zi := s.constant_subset_l Z pool sq full crit (fixed i ik) part
    (fun x hx => crit.above x (part x hx)) (fun _ _ => Iff.rfl) ((main.2 _ _).mp iz).2
  exact leg i i i (low i ik) (zi ▸ iz)

end Dj_extension_d

end YesMetaZFC.SetTheory.InnerModel
