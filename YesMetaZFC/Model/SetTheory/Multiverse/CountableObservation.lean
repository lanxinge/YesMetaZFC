import YesMetaZFC.Model.SetTheory.Multiverse.RankTheory
import YesMetaZFC.Model.SetTheory.Multiverse.Ambient

/-! # 小图背景中的复宇宙可数性公理 -/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project Model.SmallGraph
universe u

/-- 观察者内部代码上的实际同构，给出小图背景中的读图。 -/
theorem gh_sg_reads_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M N : (gh_sg_m hw).world_m) {J : kpair_convention_l.Interpretation M.native_l}
    (K : Mv_code_m J) (e : K.native_l.Domain → N.native_l.Domain) (inj : Function.Injective e)
    (onto : Function.Surjective e) (mem : ∀ x y, K.native_l.mem x y ↔ N.native_l.mem (e x) (e y)) :
    M.reads_d J K N := by
  let B := gh_sg_m hw
  obtain ⟨X, sep⟩ := SG_set.separation M.carrier
    (fun x => ∃ a : K.native_l.Domain, a.val.val = x)
  have carrier x : B.model.mem x X ↔ ∃ a : M.native_l.Domain, a.val = x ∧ M.native_l.mem a K.carrier :=
    (sep x).trans ⟨fun ⟨_,t,eq⟩ => ⟨t.val,eq,t.property⟩,
      fun ⟨t,eq,ht⟩ => ⟨eq ▸ t.property,⟨t,ht⟩,eq⟩⟩
  have inside (x : {x // B.model.mem x X}) : B.model.mem x.val M.carrier := ((sep _).mp x.property).1
  have bound (x : {x // B.model.mem x X}) : M.native_l.mem ⟨x.val,inside x⟩ K.carrier := by
    obtain ⟨a,ha,hm⟩ := (carrier _).mp x.property
    exact (show a = ⟨x.val,inside x⟩ from Subtype.ext ha) ▸ hm
  let q (x : {x // B.model.mem x X}) : K.native_l.Domain := ⟨⟨x.val,inside x⟩,bound x⟩
  have qi : Function.Injective q := fun _ _ h => Subtype.ext (congrArg (fun a : K.native_l.Domain => a.val.val) h)
  have qo : Function.Surjective q := fun a =>
    ⟨⟨a.val.val,(carrier _).mpr ⟨a.val,rfl,a.property⟩⟩,Subtype.ext (Subtype.ext rfl)⟩
  obtain ⟨f,bij,read⟩ := gh_sg_bij_l hw (X := X) (Y := N.carrier) (e ∘ q) (inj.comp qi) (onto.comp qo)
  refine ⟨X,f,carrier,bij,fun a b x y p r => ?_⟩
  obtain ⟨s,hs,rfl⟩ := (read a.val x).mp p
  obtain ⟨t,ht,rfl⟩ := (read b.val y).mp r
  have ea : (q s).val = a := Subtype.ext hs
  have eb : (q t).val = b := Subtype.ext ht
  rw [← ea,← eb]
  exact mem (q s) (q t)

/-- 原世界本身担任观察者，读出内部可数副本。 -/
theorem gh_sg_countability_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M : (gh_sg_m hw).world_m) (z : M.zfc_d w) (s : Mv_saturated_d (GhTruth.native_l M))
    (n : ∃ a : Nat → M.native_l.Domain, Function.Surjective a) :
    (gh_sg_m hw).observes_d M M z (fun V N => N.countable_d V.omega) := by
  let B := gh_sg_m hw
  have Z := B.models_l z
  obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
  let V := B.inside_l M z ω hω
  obtain ⟨N,_,count,_,_,e,inj,onto,mem⟩ := GhTruth.gh_countable_copy_l V Z s n
  exact ⟨ω,hω,N,gh_sg_reads_l hw M M N e inj onto mem,count⟩

end YesMetaZFC.SetTheory.Multiverse
