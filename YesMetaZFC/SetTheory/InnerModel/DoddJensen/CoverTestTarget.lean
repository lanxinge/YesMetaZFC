import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverTestMatrix
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateImage

/-! # 高阶商的传递坍塌与常值嵌入

先只记录有界初等性、低序数的一致性及谓词。高阶代表的值域未必有原层中的界，
后面将用逐点选择证明更高的保持性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal FilterZF
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r Ξ : M.Domain}

structure Dj_collapse_m (k : M.Models KP) (R η L a X N r Ξ : M.Domain) where
  family : Dj_family_d k R η L a X N r Ξ
  code : M.Domain
  D : M.Domain
  E : M.Domain
  F : M.Domain
  J : M.Domain
  U : M.Domain
  B : M.Domain
  g : M.Domain
  quotient : Dj_gap_quot_d k η X Ξ r code D E F
  main : Dj_gap_principal_d η X Ξ r D F J
  iso : Wc_iso_d D E U B
  map : Ra_delta_map_d k X U g
  read : ∀ x y, Rd_entry_d x y g ↔ M.mem x X ∧ ∃ t, Rd_entry_d x t J ∧ Rd_entry_d t y B
  extend : ∀ ⦃v δ⦄, M.mem v η → Rd_entry_d v δ r → Rd_entry_d v δ g

/-- 固定谓词是常值图的实际固定点。 -/
structure Dj_target_m {k : M.Models KP} (h : Dj_test_m k ω R η L a X Y N r) extends
    Dj_collapse_m k R η L a X N r h.Ξ where
  c : M.Domain
  P : M.Domain
  fixed : Rd_entry_d R R g
  model : Spred_d (kp_pair_l k) c U R P

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ Dj_family_d.collapse_l {A V} (family : Dj_family_d k R η L a X N r Ξ)
    (raw : Dj_gap_raw_d η X Ξ r A V) (wf : Wf_rel_d A V) :
    Nonempty (Dj_collapse_m k R η L a X N r Ξ) := by
  obtain_dep ⟨e,D,E,F,q,good⟩ := family.quotient_l Z raw
  obtain_dep ⟨U,B,iso⟩ := wc_iso_exists_l k (ZF.separates_l Z) (good.mpr wf) (q.ext_l Z family)
  obtain_dep ⟨J,main⟩ := q.principal_l Z family
  obtain_dep ⟨g,map,read,ext⟩ := main.collapse_l Z iso family q
  exact ⟨family,e,D,E,F,J,U,B,g,q,main,iso,map,read,ext⟩

theoremₛ Dj_test_m.target_l {A V i} (h : Dj_test_m k ω R η L a X Y N r)
    (raw : Dj_gap_raw_d η X h.Ξ r A V) (wf : Wf_rel_d A V)
    (ie : M.mem i η) (rel : M.IsSetRelationOn I R i)
    (ii : Rd_entry_d i i r) (fix : ∀ x, M.mem x i → Rd_entry_d x x r) : Nonempty (Dj_target_m h) := by
  obtain ⟨t⟩ := (h.family_l Z).collapse_l Z raw wf
  have rx := (ja_value_closed_l K h.ordinal h.level).relation_l k (h.low_l Z ie) rel
  obtain_dep ⟨Q,qu,rq⟩ := t.map.inject.1.2.2 R rx
  have pr := t.map.fixed_relation_l Z rq (t.extend ie ii)
    (fun x xi => t.extend ((h.limit_l Z).1.transitive i ie x xi) (fix x xi)) rel
  subst Q
  obtain_dep ⟨c,P,mdl⟩ := spred_exists_l I Z ⟨R,qu⟩ (t.iso.transitive R qu)
  exact ⟨t,c,P,rq,mdl⟩

set_predicate Dj_output_d / dj_output_m (F B f ξ y) in M :=
  ⟪∃ t, Dj_realize_d(F,f,ξ,t) ∧ rd_entry0_sat_l(t,y,B)⟫

/-- 一个共同的低极限界和目标坐标。所有实参都在这一个坐标求值。 -/
structure Dj_site_m {k : M.Models KP} (t : Dj_collapse_m k R η L a X N r Ξ) where
  v : M.Domain
  δ : M.Domain
  W : M.Domain
  ξ : M.Domain
  low : M.mem v η
  limit : M.IsLimitOrdinal v
  win : Dj_window_d k v L δ N r X Ξ W
  coord : M.mem ξ δ

variable (t : Dj_collapse_m k R η L a X N r Ξ) (s : Dj_site_m t)
  {f x y : M.Domain}

namespace Dj_collapse_m
include t

theoremₛ constant_l (xy : Rd_entry_d x y t.g) :
    ∃ f, M.mem f s.W ∧ Dj_output_d t.F t.B f s.ξ y ∧ ∀ i, M.mem i s.v → Rd_entry_d i x f := by
  obtain_dep ⟨xx,b,xb,by'⟩ := (t.read x y).mp xy
  obtain_dep ⟨f,fx,fn,read⟩ := source_constant_l k (ja_value_closed_l K t.family.ordinal t.family.level).1
    (t.family.inside _ s.low) xx
  have family := t.family
  have fw := (s.win.pool f).mpr ⟨fn,family.admit s.low fx fn⟩
  let a := s.win.term_l Z (⟨f,s.ξ,fw,s.coord⟩ : Dj_term_m s.W s.δ) s.low
  have val : Rs_const_d s.v x f := fun i iv => (read i x).mpr ⟨iv,rfl⟩
  exact ⟨f,fw,⟨b,t.main.at_l Z family t.quotient (x := a) xb val,by'⟩,val⟩

theoremₛ total_l (fw : M.mem f s.W) : ∃ y, M.mem y t.U ∧ Dj_output_d t.F t.B f s.ξ y := by
  let a := s.win.term_l Z (⟨f,s.ξ,fw,s.coord⟩ : Dj_term_m s.W s.δ) s.low
  obtain_dep ⟨b,bd,fb⟩ := t.quotient.total a
  obtain_dep ⟨y,yu,by'⟩ := t.iso.function.2.1 b bd
  exact ⟨y,yu,b,fb,by'⟩

theoremₛ onto_l (yu : M.mem y t.U) :
    ∃ s : Dj_site_m t, ∃ f, M.mem f s.W ∧ Dj_output_d t.F t.B f s.ξ y := by
  obtain_dep ⟨b,bd,by'⟩ := t.iso.onto y yu
  obtain_dep ⟨x,xb⟩ := t.quotient.onto b bd
  obtain_dep ⟨v,ve,lv,dv⟩ := t.family.raise x.low
  obtain_dep ⟨δ,D,w⟩ := (t.family).window ve lv
  obtain_dep ⟨p,pad⟩ := w.pad_l Z x dv lv
  let s : Dj_site_m t := ⟨v,δ,D,p.pt,ve,lv,w,p.index⟩
  let a := w.term_l Z p ve
  have self : a.pads p := ⟨rfl,fun _ _ h => h⟩
  have eq := (w.test_iff_l Z pad self).mpr ((w.test_iff_l Z self self).mp
    (((t.family).ext_iff_l Z a a).mpr fun _ => Iff.rfl))
  obtain_dep ⟨b',_,ab⟩ := t.quotient.total a
  have bb := (t.quotient.equal xb ab).mpr eq
  exact ⟨s,p.fn,p.member,b,bb.symm ▸ ab,by'⟩

end Dj_collapse_m
end YesMetaZFC.SetTheory.InnerModel
