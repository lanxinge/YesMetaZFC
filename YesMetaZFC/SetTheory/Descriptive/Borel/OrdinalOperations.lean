import YesMetaZFC.SetTheory.Descriptive.Game.WadgeComparison
import YesMetaZFC.SetTheory.Descriptive.RealPair.Maps
open scoped YesMetaZFC.Tactic.Slim

/-! # 序数地址的 Borel 码运算

各项由原公式唯一决定，故可在没有选择公理时一次处理一族码。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)

set_predicate Ib_meet_d / ib_meet_m (ω c d k) in M using J :=
  ⟪∃ z o H, Formula.satisfies_isEmpty_iff(z) ∧ Formula.satisfies_isSuccessor_iff(o,z) ∧
    Formula.satisfies_isRelation_iff(H) ∧ (∀ i t, Rd_entry_d(i,t,H) ↔ (Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ Formula.satisfies_extensionalEq_iff_eq(t,c)) ∨
      (Formula.satisfies_extensionalEq_iff_eq(i,o) ∧ Formula.satisfies_extensionalEq_iff_eq(t,d))) ∧
    Binf_d(ω,H,k)⟫

set_predicate Ib_segment_d / ib_segment_m (ω G i k) in M using J :=
  ⟪∃ j H, Formula.satisfies_isSuccessor_iff(j,i) ∧ Formula.satisfies_isRestriction_iff(H,G,j) ∧ Bsup_d(ω,H,k)⟫

/-- 取 x 的正侧和 y 的负侧在同一码上的交。 -/
set_predicate Ib_difference_d / ib_difference_m (ω A S E f g c k) in M using J :=
  ⟪∃ d e h, Bpull_d(ω,A,S,E,f,c,d) ∧ Bpull_d(ω,A,S,E,g,c,e) ∧ Bneg_d(ω,e,h) ∧ Ib_meet_d(ω,d,h,k)⟫

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Ib_meet_d.unique_l {ω c d k l} (h : Ib_meet_d I ω c d k) (g : Ib_meet_d I ω c d l) : k = l := by
  obtain ⟨z,o,H,hz,so,rel,code,inf⟩ := h
  obtain ⟨z',o',H',hz',so',rel',code',inf'⟩ := g
  have eq := hZF.1.eq_of_empty_l hz hz'
  subst z'
  have eq := so.eq hZF.1 so'
  subst o'
  have eq := rel.eq_of_pairMember_iff hZF.1 rel' fun i t => (code i t).trans (code' i t).symm
  subst H'
  exact binf_unique_l I hZF.1 inf inf'

theoremₛ Ib_segment_d.unique_l {ω G i k l} (h : Ib_segment_d I ω G i k) (g : Ib_segment_d I ω G i l) :
    k = l := by
  obtain ⟨j,H,s,cut,sup⟩ := h
  obtain ⟨j',H',s',cut',sup'⟩ := g
  have eq := s.eq hZF.1 s'
  subst j'
  have eq := cut.eq hZF.1 cut'
  subst H'
  exact bsup_unique_l I hZF.1 sup sup'

theoremₛ Ib_difference_d.unique_l {ω A S E f g c k l} (h : Ib_difference_d I ω A S E f g c k)
    (k' : Ib_difference_d I ω A S E f g c l) : k = l := by
  obtain ⟨d,t,w,left,right,no,meet⟩ := h
  obtain ⟨d',t',w',left',right',no',meet'⟩ := k'
  have eq := bpull_unique_l I hZF.1 left left'
  subst d'
  have eq := bpull_unique_l I hZF.1 right right'
  subst t'
  have eq := bneg_unique_l I hZF.1 no no'
  subst w'
  exact meet.unique_l hZF meet'

variable {ω ρ A S : M.Domain} (s : Ib_space_d I ω ρ A S)
include s

theoremₛ Ib_space_d.meet_l {c d} (hc : Bcode_d I ω A S c) (hd : Bcode_d I ω A S d) :
    ∃ k, Ib_meet_d I ω c d k ∧ Bcode_d I ω A S k ∧
      ∀ x, Bsat_d I ω A S k x ↔ Bsat_d I ω A S c x ∧ Bsat_d I ω A S d x := by
  obtain ⟨z,hz,hzω⟩ := s.clock.1.1
  obtain ⟨o,so,hoω⟩ := s.clock.1.2 z hzω
  have ne : z ≠ o := fun e => hz z (e.symm ▸ so.predecessor_mem)
  obtainₛ p from (I).total z c
  obtainₛ q from (I).total o d
  letₛ H := ⟪{p,q}⟫
  have graph i t : Rd_entry_d i t H ↔ (i = z ∧ t = c) ∨ (i = o ∧ t = d) := by
    constructor
    · rintro ⟨r,pair,hr⟩
      exact ((hH r).mp hr).elim (fun e => Or.inl ((I).injective (e ▸ pair) hp))
        (fun e => Or.inr ((I).injective (e ▸ pair) hq))
    · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
      · exact ⟨p,hp,(hH p).mpr (Or.inl rfl)⟩
      · exact ⟨q,hq,(hH q).mpr (Or.inr rfl)⟩
  have family : Bfam_d I ω ρ A S H := by
    refine ⟨⟨fun r hr => ((hH r).mp hr).elim (fun e => ⟨z,c,e.symm ▸ hp⟩) (fun e => ⟨o,d,e.symm ▸ hq⟩),?_⟩,?_⟩
    · intro i a b ia ib
      rcases (graph i a).mp ia with a | a <;> rcases (graph i b).mp ib with b | b
      · exact a.2.trans b.2.symm
      · exact (ne (a.1.symm.trans b.1)).elim
      · exact (ne (b.1.symm.trans a.1)).elim
      · exact a.2.trans b.2.symm
    · intro i t it
      exact ((graph i t).mp it).elim (fun h => ⟨h.1.symm ▸ s.inc z hzω,h.2.symm ▸ hc⟩)
        (fun h => ⟨h.1.symm ▸ s.inc o hoω,h.2.symm ▸ hd⟩)
  obtain ⟨k,inf,valid,read⟩ := binf_exists_l I hZF s.clock s.addresses family s.inc
  refine ⟨k,⟨z,o,H,hz,so,family.1.1,graph,inf⟩,valid,fun x => (read x).trans ⟨?_,?_⟩⟩
  · exact fun h => ⟨h z c ((graph _ _).mpr (Or.inl ⟨rfl,rfl⟩)),h o d ((graph _ _).mpr (Or.inr ⟨rfl,rfl⟩))⟩
  · exact fun h i t it => ((graph i t).mp it).elim (fun e => e.2.symm ▸ h.1) (fun e => e.2.symm ▸ h.2)

theoremₛ Ib_space_d.segment_l {G i} (family : Bfam_d I ω ρ A S G) :
    ∃ k, Ib_segment_d I ω G i k ∧ Bcode_d I ω A S k ∧
      ∀ x, Bsat_d I ω A S k x ↔ ∃ j c, (M.mem j i ∨ j = i) ∧ Rd_entry_d j c G ∧ Bsat_d I ω A S c x := by
  letₛ m := ⟪succₛ(i)⟫
  obtainₛ H,cut := ⟪G ↾ m⟫ using I
  have fam : Bfam_d I ω ρ A S H := by
    refine ⟨⟨cut.1,fun a c d ac ad => family.1.2 _ _ _ ((cut.2 a c).mp ac).2 ((cut.2 a d).mp ad).2⟩,
      fun j c jc => family.2 _ _ ((cut.2 j c).mp jc).2⟩
  obtain ⟨k,sup,valid,read⟩ := bsup_exists_l I hZF s.clock s.addresses fam
  refine ⟨k,⟨m,H,hm,cut,sup⟩,valid,fun x => (read x).trans ⟨?_,?_⟩⟩
  · rintro ⟨j,c,jc,hx⟩
    obtain ⟨hj,h⟩ := (cut.2 j c).mp jc
    exact ⟨j,c,((hm j).mp hj).imp_right (hZF.1.eq_of_same_members _ _),h,hx⟩
  · rintro ⟨j,c,hj,jc,hx⟩
    exact ⟨j,c,(cut.2 j c).mpr ⟨(hm j).mpr (hj.imp_right fun e : j = i => by subst j; exact fun _ => Iff.rfl),jc⟩,hx⟩

theoremₛ Ib_space_d.difference_l {B E f g c} (he : M.IsSetInjectionFromTo I E S ρ)
    (left : Cont_d I S B f) (right : Cont_d I S B g) (hc : Bcode_d I ω A S c) :
    ∃ k, Ib_difference_d I ω A S E f g c k ∧ Bcode_d I ω A S k ∧
      ∀ t x y, Rd_entry_d t x f → Rd_entry_d t y g →
        (Bsat_d I ω A S k t ↔ Bsat_d I ω A S c x ∧ ¬ Bsat_d I ω A S c y) := by
  obtain ⟨d,pd,vd⟩ := bpull_exists_l I hZF (f := f) s.clock s.addresses he hc
  obtain ⟨a,pa,va⟩ := bpull_exists_l I hZF (f := g) s.clock s.addresses he hc
  obtain ⟨w,pw,vw,nw⟩ := bneg_exists_l I hZF s.clock s.addresses s.inc va
  obtain ⟨k,meet,vk,hk⟩ := s.meet_l hZF vd vw
  refine ⟨k,⟨d,a,w,pd,pa,pw,meet⟩,vk,fun t x y tx ty => (hk t).trans ?_⟩
  exact and_congr (bpull_correct_l I hZF s.clock s.addresses he left hc pd t x tx)
    ((nw t).trans (not_congr (bpull_correct_l I hZF s.clock s.addresses he right hc pa t y ty)))

end YesMetaZFC.SetTheory.Descriptive

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 配对同胚的第二个投影。 -/
theoremₛ snd_graph_l {ω B S K} (base : Baire_d I ω B)
    (finite : Fseq_space_d I ω ω S) (pair : Npair_d I ω K) :
    ∃ g, Cont_d I S B g ∧ ∀ t y, M.PairMember I t y g ↔
      M.mem t B ∧ M.mem y B ∧ ∃ x, M.mem x B ∧ Rp_d I K x y t := by
  obtainₛ (via [base.2, rp_decode_l I hZF pair]) g, fn, graph :=
    ⟪t ∈ B ↦ y ∈ B | y ∈ B ∧ ∃ x ∈ B, Rp_d(K,x,y,t)⟫ using I
  case unique =>
    rintro t _ y v ⟨hy,x,hx,h⟩ ⟨hv,u,hu,k⟩
    exact (rp_injective_l I hZF.1 pair ((base.2 x).mp hx) ((base.2 y).mp hy)
      ((base.2 u).mp hu) ((base.2 v).mp hv) h k).2
  refine ⟨g,⟨fn,?_⟩,graph⟩
  intro t y a ty ha ay
  obtain ⟨_,_,x,hx,rp⟩ := (graph t y).mp ty
  obtain ⟨n,hn,fa⟩ := (finite a).mp ha
  have fx := (base.2 x).mp hx
  obtain ⟨b,fb,cut,_⟩ := ds_prefix_l I hZF base.1 fx hn
  obtain ⟨w,fw,pw⟩ := rp_exists_l I hZF pair fb fa
  refine ⟨w,(finite w).mpr ⟨n,hn,fw⟩,(rp_subset_l I pair fb fa pw rp).mpr
    ⟨(ds_restrict_iff_l I fb fx.1).mp cut,ay⟩,?_⟩
  intro p v pv wp
  obtain ⟨_,_,u,_,uv⟩ := (graph p v).mp pv
  exact ((rp_subset_l I pair fb fa pw uv).mp wp).2

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Ib_seen_d / ib_seen_m (ω A S G i x) in M using J :=
  ⟪∃ j c, (j ∈ i ∨ Formula.satisfies_extensionalEq_iff_eq(j,i)) ∧ Rd_entry_d(j,c,G) ∧ Bsat_d(ω,A,S,c,x)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Ib_compare_d / ib_compare_m (ω ρ A S G x y) in M using J :=
  ⟪∃ i ∈ ρ, Ib_seen_d(ω,A,S,G,i,x) ∧ ¬ Ib_seen_d(ω,A,S,G,i,y)⟫

variable (J : kpair_convention_l.Interpretation M) in
set_predicate Ib_diff_step_d / ib_diff_step_m (ω A S G E f g i k) in M using J :=
  ⟪∃ c, Ib_segment_d(ω,G,i,c) ∧ Ib_difference_d(ω,A,S,E,f,g,c,k)⟫

theoremₛ Ib_space_d.compare_l {ω ρ A S B K G} (s : Ib_space_d I ω ρ A S)
    (base : Baire_d I ω B) (pair : Npair_d I ω K) (family : Bfam_d I ω ρ A S G) :
    ∃ D, Borel_d I ω A S B D ∧ ∀ x y t, M.mem x B → M.mem y B → Rp_d I K x y t →
      (M.mem t D ↔ Ib_compare_d I ω ρ A S G x y) := by
  obtain ⟨f,left,fg⟩ := fst_graph_l I hZF base s.labels pair
  obtain ⟨g,right,gg⟩ := snd_graph_l hZF base s.labels pair
  obtain ⟨E,he⟩ := s.label_l hZF
  have step (i : M.Domain) : ∃ k, Ib_diff_step_d I ω A S G E f g i k ∧ Bcode_d I ω A S k ∧
      ∀ x y t, M.mem x B → M.mem y B → Rp_d I K x y t →
        (Bsat_d I ω A S k t ↔ Ib_seen_d I ω A S G i x ∧ ¬ Ib_seen_d I ω A S G i y) := by
    obtain ⟨c,seg,valid,read⟩ := s.segment_l hZF (i := i) family
    obtain ⟨k,diff,good,eq⟩ := s.difference_l hZF he left right valid
    refine ⟨k,⟨c,seg,diff⟩,good,fun x y t hx hy rp => ?_⟩
    have ht := (base.2 t).mpr (rp_type_l I hZF pair ((base.2 x).mp hx) ((base.2 y).mp hy) rp)
    exact (eq t x y ((fg t x).mpr ⟨ht,hx,y,hy,rp⟩) ((gg t y).mpr ⟨ht,hy,x,hx,rp⟩)).trans
      (and_congr (read x) (not_congr (read y)))
  have unique i k l (h : Ib_diff_step_d I ω A S G E f g i k) (h' : Ib_diff_step_d I ω A S G E f g i l) :
      k = l := by
    obtain ⟨c,seg,diff⟩ := h
    obtain ⟨d,seg',diff'⟩ := h'
    exact diff.unique_l hZF (seg'.unique_l hZF seg ▸ diff')
  obtainₛ U,range,H,fn,graph := ⟪i ∈ ρ ↦ k | Ib_diff_step_d(ω,A,S,G,E,f,g,i,k)⟫ using I
  have fam : Bfam_d I ω ρ A S H := by
    refine ⟨fn.1,fun i k ik => ?_⟩
    obtain ⟨j,hj,valid,_⟩ := step i
    obtain ⟨hi,hk⟩ := (graph i k).mp ik
    exact ⟨hi,unique i j k hj hk ▸ valid⟩
  obtain ⟨c,code,read⟩ := bcode_union_l I hZF s.clock s.addresses fam
  obtain ⟨D,den,_⟩ := bden_exists_unique_l I hZF ω A S B c
  refine ⟨D,⟨c,code,den⟩,fun x y t hx hy rp => ?_⟩
  have ht := (base.2 t).mpr (rp_type_l I hZF pair ((base.2 x).mp hx) ((base.2 y).mp hy) rp)
  refine (den t).trans ((and_iff_right ht).trans ((read t).trans ⟨?_,?_⟩))
  · rintro ⟨i,k,ik,sat⟩
    obtain ⟨hi,hk⟩ := (graph i k).mp ik
    obtain ⟨j,hj,_,eq⟩ := step i
    exact ⟨i,hi,(eq x y t hx hy rp).mp (unique i k j hk hj ▸ sat)⟩
  · rintro ⟨i,hi,h⟩
    obtain ⟨j,hj,_,eq⟩ := step i
    exact ⟨i,j,(graph i j).mpr ⟨hi,hj⟩,(eq x y t hx hy rp).mpr h⟩

end YesMetaZFC.SetTheory.Descriptive
