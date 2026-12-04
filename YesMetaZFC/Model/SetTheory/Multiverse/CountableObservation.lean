import YesMetaZFC.Model.SetTheory.Multiverse.RankTheory
import YesMetaZFC.Model.SmallGraph.ZFC
import YesMetaZFC.SetTheory.ProductConstruction

/-! # 小图背景中的复宇宙可数性公理 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Model.SmallGraph
universe u

def gh_sg_m {w : SG_set.{u}} (hw : sg_structure.IsOmega w) : Mv_bg_m.{u+1} :=
  ⟨sg_structure, ZFC.models_zf_l sg_project_zfc, w, hw⟩

/-- 原世界本身可担任观察者，且小图背景含有读出副本的实际双射图。 -/
theorem gh_sg_countability_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (z : M.zfc_d w) (s : Mv_saturated_d (GhTruth.native_l M))
    (n : ∃ a : Nat → M.native_l.Domain, Function.Surjective a) :
    (gh_sg_m hw).observes_d M M z (fun V N => N.countable_d V.omega) := by
  let B := gh_sg_m hw
  have Z := B.models_l z
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  let V := B.inside_l M z ω hω
  obtain ⟨N,_,count,e,inj,onto,mem⟩ := GhTruth.gh_countable_copy_l V Z s n
  let a (x : N.native_l.Domain) := x.val.val
  have ai : Function.Injective a := fun _ _ h => Subtype.ext (Subtype.ext h)
  obtain ⟨X,sep⟩ := SG_set.separation M.carrier (fun x => ∃ t : N.native_l.Domain, a t = x)
  have carrier x : B.model.mem x X ↔ ∃ t : M.native_l.Domain, t.val = x ∧ M.native_l.mem t N.carrier :=
    (sep x).trans ⟨fun ⟨_,t,eq⟩ => ⟨t.val,eq,t.property⟩,
      fun ⟨t,eq,ht⟩ => ⟨eq ▸ t.property,⟨t,ht⟩,eq⟩⟩
  have ax (t : N.native_l.Domain) : B.model.mem (a t) X := (carrier _).mpr ⟨t.val,rfl,t.property⟩
  obtain ⟨D,prod⟩ := ZF.exists_cartesianProduct B.zf B.pair_l X M.carrier
  obtain ⟨f,graph⟩ := SG_set.separation D (fun p => ∃ t : N.native_l.Domain, B.pair_l.Codes p (a t) (e t).val)
  have read x y : B.model.PairMember B.pair_l x y f ↔
      ∃ t : N.native_l.Domain, a t = x ∧ (e t).val = y := by
    constructor
    · rintro ⟨p,xy,hp⟩
      obtain ⟨t,ht⟩ := ((graph p).mp hp).2
      exact ⟨t, B.pair_l.injective ht xy⟩
    · rintro ⟨t,rfl,rfl⟩
      obtain ⟨p,hp⟩ := B.pair_l.total (a t) (e t).val
      exact ⟨p,hp,(graph p).mpr ⟨(prod p).mpr ⟨a t,ax t,(e t).val,(e t).property,hp⟩,t,hp⟩⟩
  have bij : B.model.IsSetBijectionFromTo B.pair_l f X M.carrier := by
    refine ⟨⟨⟨⟨fun p hp => ?_, fun x y y' h h' => ?_⟩,fun x => ?_,fun x hx => ?_⟩,
      fun x x' y h h' => ?_⟩,fun y hy => ?_⟩
    · obtain ⟨t,ht⟩ := ((graph p).mp hp).2
      exact ⟨_,_,ht⟩
    · obtain ⟨t,rfl,rfl⟩ := (read x y).mp h
      obtain ⟨t',eq,rfl⟩ := (read (a t) y').mp h'
      exact congrArg (fun s => (e s).val) (ai eq).symm
    · exact ⟨fun hx => (carrier x).mp hx |>.elim fun t ht =>
        ⟨(e ⟨t,ht.2⟩).val,(read x _).mpr ⟨⟨t,ht.2⟩,ht.1,rfl⟩⟩,
      fun ⟨y,h⟩ => ((read x y).mp h).elim fun t ht => ht.1 ▸ ax t⟩
    · obtain ⟨t,eq,ht⟩ := (carrier x).mp hx
      exact ⟨(e ⟨t,ht⟩).val,(e ⟨t,ht⟩).property,(read x _).mpr ⟨⟨t,ht⟩,eq,rfl⟩⟩
    · obtain ⟨t,rfl,rfl⟩ := (read x y).mp h
      obtain ⟨t',rfl,eq⟩ := (read x' (e t).val).mp h'
      exact congrArg a (inj (Subtype.ext eq)).symm
    · obtain ⟨t,ht⟩ := onto ⟨y,hy⟩
      exact ⟨a t,ax t,(read _ _).mpr ⟨t,rfl,congrArg Subtype.val ht⟩⟩
  refine ⟨ω,hω,N,⟨X,f,carrier,bij,?_⟩,count⟩
  intro x y p q hx hy
  obtain ⟨t,et,rfl⟩ := (read _ _).mp hx
  obtain ⟨t',et',rfl⟩ := (read _ _).mp hy
  have ex : t.val = x := Subtype.ext et
  have ey : t'.val = y := Subtype.ext et'
  subst x
  subst y
  exact mem t t'

end YesMetaZFC.SetTheory.Multiverse
