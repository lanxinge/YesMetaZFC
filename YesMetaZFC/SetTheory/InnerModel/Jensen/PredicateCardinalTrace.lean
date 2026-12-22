import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalTest

/-! # 可接受层中真基数谓词的截面

在任意给定集合 x 上，先取一个同时界住所有候选基数的内部基数 c。
等于 c 的点直接保留，低于 c 的点只在一份旧层 T 中检查降阶单射。
该判据沿共尾有界图仍然精确，目标层无需另设可接受性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C W' Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
set_predicate Ra_card_set_d / ra_card_set_m (X C) in M using l,l.1 :=
  ⟪∀ a, a ∈ C ↔ Ra_card_d(a,X)⟫

include Z in
theoremₛ ra_card_set_l (X : M.Domain) : ∃ C, Ra_card_set_d X C := by
  obtainₛ C,cut := ⟪a ∈ X | Ra_card_d(a,X)⟫
  exact ⟨C,fun a => (cut a).trans (and_iff_right_of_imp fun h => h.1)⟩

variable (l : M.Models KP) in
set_predicate Ra_card_mark_d / ra_card_mark_m (c T x) in M using l,l.1 :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(x,c) ∨ (x ∈ c ∧ KP.ord0_sat_l(x) ∧ Ra_no_drop_d(x,T))⟫

theoremₛ ra_card_mark_delta_l {n} (c T x : Term n) : (ra_card_mark_m c T x).IsDelta0 :=
  .disj (.atom ..) (.conj (.mem ..) (.conj (KP.ord0_delta_l ..) (ra_no_drop_delta_l ..)))

variable (l : M.Models KP) in
set_predicate Ra_card_marks_d / ra_card_marks_m (c T x P) in M using l,l.1 :=
  ⟪P ⊆ x ∧ ∀ a ∈ x, a ∈ P ↔ Ra_card_mark_d(c,T,a)⟫

theoremₛ ra_card_marks_delta_l {n} (c T x P : Term n) : (ra_card_marks_m c T x P).IsDelta0 :=
  .conj (.atom ..) (.forallMem _ (.iff (.mem ..) (ra_card_mark_delta_l ..)))

include Z in
theoremₛ Ra_card_bound_d.marks_l (lev : Ra_level_d A X) (h : Ra_card_bound_d X x W ξ c)
    (pool : Ra_injection_pool_d c X T) (tx : M.mem T X) (cards : Ra_card_set_d X C) :
    Ra_cut_d C x P ↔ Ra_card_marks_d c T x P := by
  obtain_dep ⟨a₀,oa,lx⟩ := lev
  have tr := ja_value_trans_l K lx
  have test a (ax : M.mem a x) : M.mem a C ↔ Ra_card_mark_d c T a := by
    refine (cards a).trans ⟨fun ca => ?_,?_⟩
    · rcases h.bound_l Z ⟨a₀,oa,lx⟩ ax ca with eq | ac
      · exact .inl eq
      · exact .inr ⟨ac,ca.2.1,(pool.test_l tr tx ac ca.1 ca.2.1).mp ca⟩
    · rintro (rfl | ⟨ac,oa,yes⟩)
      · exact h.card
      · exact (pool.test_l tr tx ac (tr _ h.card.1 _ ac) oa).mpr yes
  exact ⟨fun cut => ⟨fun _ h => (cut.1 _ h).1,fun a ax =>
    ((ra_cut_iff_l.mp cut a).trans (and_iff_right ax)).trans (test _ ax)⟩,
    fun t => ⟨fun a ap => ⟨t.1 _ ap,(test a (t.1 _ ap)).mpr ((t.2 a (t.1 _ ap)).mp ap)⟩,
      fun a ax ac => (t.2 _ ax).mpr ((test _ ax).mp ac)⟩⟩

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (acc : Ra_acceptable_d k A α) (cards : Ra_card_set_d X C)
include hw oa lx acc cards

theoremₛ Ra_card_set_d.closed_l : Ra_closed_d C X := by
  refine ⟨(ja_value_closed_l K oa lx).1,fun x xx P cut => ?_⟩
  obtain_dep ⟨W,ξ,c,_,_,bound⟩ := ja_card_bound_l Z oa lx xx
  obtain_dep ⟨T,tx,pool⟩ := bound.card.pool_exists_l Z hw oa lx acc
  have marks := (bound.marks_l Z ⟨α,oa,lx⟩ pool tx cards).mp cut
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ ra_card_mark_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ ra_card_mark_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases c (fun _ => T),fun _ => x⟩
  have sat a : φ.denote ρ a ↔ Ra_card_mark_d c T a := readₛ ra_card_mark_sat_l k ..
  obtain_dep ⟨D,dx,read⟩ := ja_separation_l Z oa lx xx φ ρ (Fin.cases bound.card.1 (fun _ => tx))
  have eq := Z.1.eq_of_same_members D P fun a => (read a).trans
    ⟨fun ⟨ax,h⟩ => (marks.2 _ ax).mpr ((sat _).mp h),fun ap =>
      ⟨marks.1 _ ap,(sat _).mpr ((marks.2 _ (marks.1 _ ap)).mp ap)⟩⟩
  exact eq ▸ dx

theoremₛ Ra_delta_map_d.card_set_l (tu : M.TransitiveSet U)
    (map : Ra_delta_map_d k X U j) (co : Ra_cofinal_d U j) (next : Ra_card_set_d U D) :
    Ra_fin_map_d k X C U D j := by
  refine ⟨map.inject,?_,?_,?_,?_⟩
  · intro _ _ _ _ xu yv
    transferₛ via map.delta using [xu,yv] reading Formula.satisfies_mem_iff
  · intro _ _ xy tr
    transferₛ from tr via map.delta using [xy] reading Formula.satisfies_isTransitive_iff
  · intro x P y Q xy pq cut
    have xx := map.inject.1.input_mem_of_pairMember xy
    obtain_dep ⟨W,ξ,c,wx,ux,h⟩ := ja_card_bound_l Z oa lx xx
    obtain_dep ⟨T,tx,pool⟩ := h.card.pool_exists_l Z hw oa lx acc
    obtain_dep ⟨W',_,ww⟩ := map.inject.1.2.2 W wx
    obtain_dep ⟨η,_,eq⟩ := map.inject.1.2.2 ξ ux
    obtain_dep ⟨t,_,ct⟩ := map.inject.1.2.2 c h.card.1
    obtain_dep ⟨V,vu,tv⟩ := map.inject.1.2.2 T tx
    have tr := ja_value_trans_l K lx
    have bound := h.image_l Z map co tr xy ww eq ct
    have old := (h.marks_l Z ⟨α,oa,lx⟩ pool tx cards).mp cut
    obtain_dep ⟨_,_,_,_,lev,_⟩ := map.passive_l Z hw oa lx tu co ⟨x,xx⟩
    apply (bound.marks_l Z lev (pool.image_l Z tr map co ct tv) vu next).mpr
    transferₛ from old via map.delta using [ct,tv,xy,pq,k,ra_card_marks_delta_l] reading ra_card_marks_sat_l
  · intro r _ _ _ _ _ _ _ _ au bv cw dz val
    transferₛ from val via map.delta using [au,bv,cw,dz,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l

end YesMetaZFC.SetTheory.InnerModel
