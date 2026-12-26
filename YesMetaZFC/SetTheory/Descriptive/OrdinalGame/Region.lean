import YesMetaZFC.SetTheory.Descriptive.Partition.AnswerTable
open scoped YesMetaZFC.Tactic.Slim

/-! # 标号辅助博弈的获胜区域

每个位置只保留原历史及其截面上的当前标号。原着法之后由标号方
给出新截面的延长标号，轮到哪一方下原着法均如此。若不能延长，
标号方立即负。目标方只选择原着法，不对全部历史选择标号。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate Oa_mark_d / oa_mark_m (Y H R δ s l) in M :=
  ⟪∃ X, Ks_slice_d(Y,H,s,X) ∧ Ko_label_d(X,R,δ,l)⟫

set_predicate Oa_lower_d / oa_lower_m (G i U) in M :=
  ⟪∀ p, p ∈ U ↔ Ac_before_d(G,i,p)⟫

set_predicate Oa_level_d / oa_level_m (α G s l i) in M :=
  ⟪i ∈ α ∧ ∃ p, KPair_d(p,s,l) ∧ Ac_first_d(G,p,i)⟫

variable (J : kpair_convention_l.Interpretation M)

variable (b : Bool) in
set_predicate Oa_turn_d / oa_turn_m (V s) in M using J :=
  ⟪∃ n, Formula.satisfies_isDomain_iff(n,s) ∧ (if b then n ∈ V else n ∉ V)⟫

set_predicate Oa_pass_d / oa_pass_m (ω S Y H R δ s l a U) in M using J :=
  ⟪∀ t ∈ S, fseq_end_sat_l(ω,t,s,a) → ∀ r, Oa_mark_d(Y,H,R,δ,t,r) → l ⊆ r → Rd_entry_d(t,r,U)⟫

variable (b : Bool) in
set_predicate Oa_force_d / oa_force_m (ω C S V Y H R δ s l U) in M using J :=
  ⟪(Oa_turn_d[b] (V,s) → ∃ a ∈ C, Oa_pass_d(ω,S,Y,H,R,δ,s,l,a,U)) ∧
    (¬ Oa_turn_d[b] (V,s) → ∀ a ∈ C, Oa_pass_d(ω,S,Y,H,R,δ,s,l,a,U))⟫

variable (b : Bool) in
set_predicate Oa_add_d / oa_add_m (ω C S V Y H R δ P p) in M using J :=
  ⟪∃ s l U, KPair_d(p,s,l) ∧ Formula.satisfies_isUnion_iff(U,P) ∧
    Oa_force_d[b] (ω,C,S,V,Y,H,R,δ,s,l,U)⟫

set_predicate Oa_move_d / oa_move_m (ω S Y H R δ α G s l a) in M using J :=
  ⟪∃ i U, Oa_level_d(α,G,s,l,i) ∧ Oa_lower_d(G,i,U) ∧ Oa_pass_d(ω,S,Y,H,R,δ,s,l,a,U)⟫

structure Oa_region_d (b : Bool) (ω C S V Y H R δ α G U : M.Domain) : Prop where
  ord : M.IsOrdinal α
  level : ∀ s l, Rd_entry_d s l U → ∃ i, Oa_level_d α G s l i
  lower : ∀ s l i, Oa_level_d α G s l i → ∃ W, Oa_lower_d G i W ∧ Oa_force_d J b ω C S V Y H R δ s l W
  before : ∀ s l i W, M.mem i α → Oa_lower_d G i W → Rd_entry_d s l W →
    ∃ j, M.mem j i ∧ Oa_level_d α G s l j
  closed : ∀ s l, M.mem s S → Oa_mark_d Y H R δ s l → Oa_force_d J b ω C S V Y H R δ s l U → Rd_entry_d s l U

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {ω C S V Y H R δ α G U : M.Domain} {b : Bool}

theoremₛ Oa_turn_d.iff_l {n s} (dom : M.IsDomainOf I n s) :
    Oa_turn_d I b V s ↔ (if b then M.mem n V else ¬ M.mem n V) :=
  ⟨fun ⟨_,dn,h⟩ => dn.eq Z.1 dom ▸ h,fun h => ⟨n,dom,h⟩⟩

theoremₛ Oa_mark_d.sub_l {s l W} (prod : M.IsCartesianProduct I W Y δ)
    (mark : Oa_mark_d Y H R δ s l) : M.MemberSubset l W := by
  obtain ⟨X,slice,label⟩ := mark
  intro p hp
  obtain ⟨y,hy,i,hi,yi⟩ := label.1.1 p hp
  exact (prod p).mpr ⟨y,slice.sub_l y hy,i,hi,yi⟩

theoremₛ Oa_mark_d.weaken_l {s l A : M.Domain} (h : Oa_mark_d Y H R A s l)
    (sub : M.MemberSubset A δ) : Oa_mark_d Y H R δ s l :=
  h.elim fun X hx => ⟨X,hx.1,hx.2.weaken_l sub⟩

theoremₛ oa_region_l (b : Bool) (ω C S V Y H R δ : M.Domain) :
    ∃ α G U, Oa_region_d I b ω C S V Y H R δ α G U := by
  letₛ T := ⟪S × (𝒫((Y × δ as L)) as Q)⟫ using I
  letₛ A := ⟪T ∪ (𝒫((𝒫(T) as F)) as D)⟫
  obtainₛ E,rel,read := ⟪P, p ∈ A | Oa_add_d[b] (ω,C,S,V,Y,H,R,δ,P,p)⟫ using I
  obtain ⟨α,G,U,chain⟩ := ac_chain_l Z T E
  refine ⟨α,G,U,chain.ord,?_,?_,?_,?_⟩
  · rintro s l ⟨p,sl,hp⟩
    obtain ⟨i,hi,h⟩ := chain.first_l Z hp
    exact ⟨i,hi,p,sl,h⟩
  · rintro s l i ⟨_,p,sl,h⟩
    obtain ⟨P,past,add⟩ := chain.new_l h
    obtain ⟨_,_,s',l',W,pair,un,step⟩ := (read P p).mp add
    obtain ⟨rfl,rfl⟩ := I.injective sl pair
    exact ⟨W,fun x => (un x).trans past.before_l,step⟩
  · rintro s l i W hi low ⟨p,sl,hp⟩
    obtain ⟨j,ji,Q,jq,pq⟩ := (low p).mp hp
    have hj := chain.ord.transitive _ hi _ ji
    obtain ⟨a,ha,h⟩ := chain.first_l Z (chain.mono_l jq chain.top hj p pq)
    have ai := (chain.first_le_l Z ha hj h jq pq).elim (fun eq => eq.symm ▸ ji)
      ((chain.ord.mem hi).transitive _ ji a)
    exact ⟨a,ai,ha,p,sl,h⟩
  · intro s l hs mark force
    obtain ⟨p,pair⟩ := I.total s l
    have pt := (hT p).mpr ⟨s,hs,l,(hQ l).mpr (mark.sub_l Z hL),pair⟩
    obtain ⟨P,past,rule⟩ := chain.rule chain.top
    have pd := (hD P).mpr fun T' ht => (hF T').mpr
      (((past T').mp ht).elim fun _ v => chain.sub v.2)
    have un x : M.mem x U ↔ ∃ W, M.mem W P ∧ M.mem x W :=
      (Iff.intro (chain.stop x) (chain.extend_l chain.top)).trans past.before_l.symm
    exact ⟨p,pair,(rule p).mpr ⟨pt,Or.inr ((read P p).mpr
      ⟨(hA P).mpr (Or.inr pd),(hA p).mpr (Or.inl pt),s,l,U,pair,un,force⟩)⟩⟩

variable (reg : Oa_region_d I b ω C S V Y H R δ α G U)
include reg

theoremₛ Oa_region_d.level_unique_l {s l i j} (h : Oa_level_d α G s l i)
    (g : Oa_level_d α G s l j) : i = j := by
  obtain ⟨hi,p,sl,⟨P,ip,hp⟩,no⟩ := h
  obtain ⟨hj,q,pair,⟨Q,jq,hq⟩,bad⟩ := g
  obtain rfl := I.unique sl pair
  rcases reg.ord.compare_eq_l Z.1 hi hj with eq | ij | ji
  · exact eq
  · exact (bad ⟨i,ij,P,ip,hp⟩).elim
  · exact (no ⟨j,ji,Q,jq,hq⟩).elim

theoremₛ Oa_region_d.answer_l {s l} (sl : Rd_entry_d s l U) (turn : Oa_turn_d I b V s) :
    ∃ a, M.mem a C ∧ Oa_move_d I ω S Y H R δ α G s l a := by
  obtain ⟨i,hi⟩ := reg.level s l sl
  obtain ⟨W,low,h⟩ := reg.lower s l i hi
  obtain ⟨a,ha,pass⟩ := h.1 turn
  exact ⟨a,ha,i,W,hi,low,pass⟩

theoremₛ Oa_region_d.descend_l {s l i t r a} (level : Oa_level_d α G s l i)
    (ha : M.mem a C) (chosen : Oa_turn_d I b V s → Oa_move_d I ω S Y H R δ α G s l a)
    (ht : M.mem t S) (end' : Fseq_end_d I ω t s a)
    (mark : Oa_mark_d Y H R δ t r) (extend : M.MemberSubset l r) :
    ∃ j, M.mem j i ∧ Oa_level_d α G t r j := by
  by_cases turn : Oa_turn_d I b V s
  · obtain ⟨j,W,hj,low,pass⟩ := chosen turn
    obtain rfl := reg.level_unique_l Z level hj
    exact reg.before t r i W level.1 low (pass t ht end' r mark extend)
  · obtain ⟨W,low,force⟩ := reg.lower s l i level
    exact reg.before t r i W level.1 low (force.2 turn a ha t ht end' r mark extend)

set_predicate Oa_safe_d / oa_safe_m (Y H R δ U l t) in M :=
  ⟪∃ r, Oa_mark_d(Y,H,R,δ,t,r) ∧ l ⊆ r ∧ ¬ Rd_entry_d(t,r,U)⟫

omit reg in
theoremₛ oa_escape_l {s l a t} (fail : ¬ Oa_pass_d I ω S Y H R δ s l a U)
    (end' : Fseq_end_d I ω t s a) : Oa_safe_d Y H R δ U l t := by
  apply Classical.byContradiction
  intro no
  apply fail
  intro v _ endv r mark extend
  obtain rfl := fseq_end_rebuild_l I Z.1 end' endv
  exact Classical.byContradiction fun h => no ⟨r,mark,extend,h⟩

theoremₛ Oa_region_d.defend_l {s l a t} (hs : M.mem s S) (mark : Oa_mark_d Y H R δ s l)
    (out : ¬ Rd_entry_d s l U) (turn : Oa_turn_d I b V s)
    (ha : M.mem a C) (end' : Fseq_end_d I ω t s a) : Oa_safe_d Y H R δ U l t :=
  oa_escape_l Z (S := S) (fun pass => out (reg.closed s l hs mark
    ⟨fun _ => ⟨a,ha,pass⟩,fun h => (h turn).elim⟩)) end'

theoremₛ Oa_region_d.escape_l {s l} (hs : M.mem s S) (mark : Oa_mark_d Y H R δ s l)
    (out : ¬ Rd_entry_d s l U) (other : ¬ Oa_turn_d I b V s) :
    ∃ a, M.mem a C ∧ ∃ t, M.mem t S ∧ Fseq_end_d I ω t s a ∧ Oa_safe_d Y H R δ U l t := by
  apply Classical.byContradiction
  intro no
  apply out
  apply reg.closed s l hs mark
  refine ⟨fun turn => (other turn).elim,fun _ a ha t ht end' r label extend => ?_⟩
  exact Classical.byContradiction fun h => no ⟨a,ha,t,ht,end',r,label,extend,h⟩

end YesMetaZFC.SetTheory.Descriptive
