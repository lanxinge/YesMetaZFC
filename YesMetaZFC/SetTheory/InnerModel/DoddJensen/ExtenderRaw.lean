import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderTerms
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureCountable
import YesMetaZFC.SetTheory.Collapse.RelationCongruence

/-! # 扩大的代表族的实际坍塌图
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

section
variable (e : Extensional M)

set_predicate Dj_ext_edge_d / dj_ext_edge_m (κ j p q) in M using e :=
  ⟪∃ f ξ g η E F, kpair0_sat_l(p,f,ξ) ∧ kpair0_sat_l(q,g,η) ∧
    rd_entry0_sat_l(E,F,j) ∧ rd_entry0_sat_l(ξ,η,F) ∧
    ∀ x ∈ κ, ∀ y ∈ κ, rd_entry0_sat_l(x,y,E) →
      ∃ u v, rd_entry0_sat_l(x,u,f) ∧ rd_entry0_sat_l(y,v,g) ∧ u ∈ v⟫

set_predicate Dj_realize_d / dj_realize_m (F f ξ x) in M using e :=
  ⟪∃ p, kpair0_sat_l(p,f,ξ) ∧ rd_entry0_sat_l(p,x,F)⟫

end

variable (l : M.Models KP) in
set_predicate Dj_ext_raw_d / dj_ext_raw_m (κ δ j G T F) in M using l.1, (kp_pair_l l) :=
  ⟪∃ D R, Formula.satisfies_isCartesianProduct_iff(D,G,δ) ∧
    (∀ p q, rd_entry0_sat_l(p,q,R) ↔ p ∈ D ∧ q ∈ D ∧ Dj_ext_edge_d(κ,j,p,q)) ∧
    wc_map_sat_l(D,R,T,F)⟫

namespace Dj_history_d
variable {ω κ X U α L Q G K V o c R j b Y W d S f : M.Domain}
  (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x o)
  (so : Dj_at_d Q K V o κ X U c R) (sj : Dj_at_d Q K V j b Y W d S)
  (oj : It_map_d G o j f)
include h hw zero so sj oj

theoremₛ external_map_l {A H}
    (cc : Dj_cc_d ω κ U) (fam : ∀ g, M.mem g H → Fn0_d κ A g) :
    ∃ T F, Dj_ext_raw_d k κ b f H T F := by
  obtainₛ D, prod := ⟪H ×ₖ b⟫
  obtainₛ E, _rel, read := ⟪p, q ∈ D | Dj_ext_edge_d(κ, f, p, q)⟫ using I
  have sample := (h.stages o κ X U c R so).1.sample_l C hw cc
  have wf : Wf_rel_d D E := by
    refine h.external_wf_l C hw zero so sj oj sample prod fam ?_
    intro p q pq g ξ g' η left right
    obtain_dep ⟨pd, qd, _, _, _, _, R, T, tag, tag', rt, xy, all⟩ := (read p q).mp pq
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M left tag
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M right tag'
    have fn {p i u} (hp : M.mem p D) (pair : KPair_d M p u i) : Fn0_d κ A u := by
      obtain_dep ⟨v, vh, _, _, pair'⟩ := (prod p).mp hp
      exact (kpair_injective_l M pair' pair).1 ▸ fam v vh
    have fg := fn pd left
    have fg' := fn qd right
    exact ⟨R, T, rt, xy, fun i a w z iw az ia =>
      (dj_apply_iff_l fg fg' iw az M.mem).mp (all i (fg.bound_l iw).1 a (fg'.bound_l az).1 ia)⟩
  obtain_dep ⟨T, F, col⟩ := wc_map_exists_l Z wf
  exact ⟨T, F, D, E, prod, read, col⟩

end Dj_history_d

theoremₛ Dj_term_m.test_iff_l {κ δ j G p q : M.Domain} {x y : Dj_term_m G δ}
    (px : KPair_d M p x.fn x.pt) (qy : KPair_d M q y.fn y.pt) :
    Dj_ext_edge_d κ j p q ↔ x.test y κ j M.mem := by
  constructor
  · rintro ⟨_, _, _, _, E, F, tag, tag', rest⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M px tag
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M qy tag'
    exact ⟨E, F, rest⟩
  · rintro ⟨E, F, rest⟩
    exact ⟨x.fn, x.pt, y.fn, y.pt, E, F, px, qy, rest⟩

end YesMetaZFC.SetTheory.InnerModel
