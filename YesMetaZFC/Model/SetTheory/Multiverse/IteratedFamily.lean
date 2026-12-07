import YesMetaZFC.Model.SetTheory.Multiverse.Existence
import YesMetaZFC.Model.SetTheory.Multiverse.ObserverAxioms

/-! # 固定标准系统的复宇宙

可实现类及两种力迫扩张都在原世界的内部副本上构造，因而保留标准系统。
观察证书所需的全部可数饱和世界可用一个集合参数表示，只收集载体位于 ω
中的代码，其余呈现由实际同构读出。
-/

namespace YesMetaZFC.SetTheory.Multiverse
open Definitional.Project InnerModel Internal Model.SmallGraph
universe u

noncomputable def Gh_fixed_d (B : Mv_bg_m.{u}) (A : B.world_m) (c : B.model.Domain) : Prop :=
  Gh_family_d B c ∧ ∃ M : B.world_m, M.code = c ∧ ∀ P, Mv_ssy_d M.native_l P ↔ Mv_ssy_d A.native_l P

theorem gh_fixed_code_l {B : Mv_bg_m.{u}} (A M : B.world_m) (h : Gh_fixed_d B A M.code) :
    ∀ P, Mv_ssy_d M.native_l P ↔ Mv_ssy_d A.native_l P := by
  obtain_dep ⟨_,N,e,s⟩ := h
  cases M with
  | mk c X R k =>
    cases N with
    | mk d Y T l =>
      change d = c at e
      subst d
      obtain ⟨rfl,rfl⟩ := smdl_unique_l B.pair_l k l
      exact s

theorem gh_sg_fixed_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (A : (gh_sg_m hw).world_m) (hA : Gh_family_d (gh_sg_m hw) A.code) :
    Mv_axioms_d (gh_sg_m hw) (Gh_fixed_d (gh_sg_m hw) A) := by
  let B := gh_sg_m hw
  let C := Gh_fixed_d B A
  have closed (M N : B.world_m) (hM : C M.code) (hN : Gh_family_d B N.code)
      (s : ∀ P, Mv_ssy_d M.native_l P ↔ Mv_ssy_d N.native_l P) : C N.code :=
    ⟨hN,N,rfl,fun P => (s P).symm.trans (gh_fixed_code_l A M hM P)⟩
  refine {
    inhabited := ⟨A.code,hA,A,rfl,fun _ => Iff.rfl⟩
    worlds := fun c h => ?_
    realizability := fun M z hM N hN => ?_
    countability := fun M hM => ?_
    reverse_embedding := fun M hM N q a j h => ?_
    forcing := fun M hM D R z O p => ?_
    class_forcing := fun M hM P hP => ?_
    mirage := fun M hM => ?_
    reverse_ultrapower := fun M hM => ?_
    strong_reverse_ultrapower := fun M hM D U hU => ?_
  }
  · obtain_dep ⟨M,h,z,_,_⟩ := h.1
    exact ⟨M,h,z⟩
  · obtain ⟨k,s⟩ := gh_sg_realizes_closed_l hw z hM.1 hN.1 hN.2.1 hN.2.2.1
    exact ⟨N,closed M N hM k s,B.iso_refl_l N⟩
  · obtain_dep ⟨z,s,c⟩ := gh_family_code_l M hM.1
    exact ⟨M,z,hM,gh_sg_countability_l hw M z s c⟩
  · obtain_dep ⟨i,y,k,r,s⟩ := gh_sg_embedding_target_l hw M hM.1 N q a j h
    exact_pack ⟨M,N,a,j,i,y,hM,h,k,r,s⟩
  · obtain_dep ⟨G,N,k,e,s⟩ := gh_sg_forcing_l hw M hM.1 D R z O p
    exact ⟨G,N,closed M N hM k s,e⟩
  · obtain_dep ⟨G,N,k,g,e,s⟩ := gh_sg_class_forcing_l hw M hM.1 P hP
    exact ⟨G,N,closed M N hM k s,g,e⟩
  · have z := (gh_family_code_l M hM.1).1
    exact ⟨M,z,hM,gh_sg_mirage_l hw M z hM.1⟩
  · have z := (gh_family_code_l M hM.1).1
    have Z := B.models_l z
    obtain ⟨ω,hω⟩ := ZF.exists_omega (ZFC.models_zf_l Z)
    obtain_dep ⟨U,hU,_⟩ := FilterZF.uf_omega_l Z hω
    obtain_dep ⟨q,z,h,_⟩ := gh_sg_strong_reverse_ultrapower_l hw M hM.1 ω U hU
    exact_pack ⟨M,z,ω,U,q,hM,hω,h⟩
  · obtain_dep ⟨q,z,h,i⟩ := gh_sg_strong_reverse_ultrapower_l hw M hM.1 D U hU
    exact_pack ⟨M,z,D,U,q,hM,h,i⟩

theorem mv_iso_fun_l {B : Mv_bg_m.{u}} {M N : B.world_m} (h : M.iso_d N) :
    ∃ e : M.native_l.Domain → N.native_l.Domain, Function.Injective e ∧ Function.Surjective e ∧
      ∀ x y, M.native_l.mem x y ↔ N.native_l.mem (e x) (e y) := by
  obtain_dep ⟨j,b,r⟩ := h
  have val (x : M.native_l.Domain) : ∃ y : N.native_l.Domain, B.model.PairMember B.pair_l x.val y.val j := by
    obtain_dep ⟨y,hy,e⟩ := b.1.1.2.2 x.val x.property
    exact ⟨⟨y,hy⟩,e⟩
  obtain ⟨e,he⟩ := Classical.axiomOfChoice val
  refine ⟨e,fun x y eq => Subtype.ext (b.1.2 _ _ _ (eq ▸ he x) (he y)),?_,
    fun x y => r _ _ _ _ (he x) (he y)⟩
  intro y
  obtain_dep ⟨x,hx,xy⟩ := b.2 y.val y.property
  exact ⟨⟨x,hx⟩,Subtype.ext (b.1.1.1.2 _ _ _ (he ⟨x,hx⟩) xy)⟩

theorem gh_sg_iso_code_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (M N : (gh_sg_m hw).world_m) (e : M.native_l.Domain → N.native_l.Domain)
    (i : Function.Injective e) (o : Function.Surjective e)
    (m : ∀ x y, M.native_l.mem x y ↔ N.native_l.mem (e x) (e y)) : M.iso_d N := by
  obtain_dep ⟨j,b,r⟩ := gh_sg_bij_l hw (X := M.carrier) (Y := N.carrier) e i o
  refine ⟨j,b,fun x y a b ha hb => ?_⟩
  obtain ⟨x,rfl,rfl⟩ := (r x a).mp ha
  obtain ⟨y,rfl,rfl⟩ := (r y b).mp hb
  exact m x y

theorem gh_sg_family_image_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    {M N : (gh_sg_m hw).world_m} (hM : Gh_family_d (gh_sg_m hw) M.code)
    (e : M.native_l.Domain → N.native_l.Domain) (i : Function.Injective e) (o : Function.Surjective e)
    (m : ∀ x y, M.native_l.mem x y ↔ N.native_l.mem (e x) (e y)) :
    Gh_family_d (gh_sg_m hw) N.code := by
  obtain_dep ⟨z,s,f,hf⟩ := gh_family_code_l M hM
  exact_pack ⟨N,rfl,gh_zfc_wf_l SG_set.mem_wf N (gh_mem_models_l e o m ((gh_sg_m hw).models_l z)),
    gh_mem_sat_l e i o m s,e ∘ f,o.comp hf⟩

theorem gh_sg_fixed_member_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w)
    (A M : (gh_sg_m hw).world_m) :
    (gh_sg_m hw).member_d (Gh_fixed_d (gh_sg_m hw) A) M ↔ Gh_fixed_d (gh_sg_m hw) A M.code := by
  constructor
  · rintro ⟨N,hN,h⟩
    obtain_dep ⟨e,i,o,m⟩ := mv_iso_fun_l h
    obtain_dep ⟨r,ri,ro,rm⟩ := gh_mem_inv_l e i o m
    exact ⟨gh_sg_family_image_l hw hN.1 r ri ro rm,M,rfl,fun P =>
      (gh_mem_ssy_l e o m P).trans (gh_fixed_code_l A N hN P)⟩
  · intro h
    exact ⟨M,h,(gh_sg_m hw).iso_refl_l M⟩

theorem gh_sg_family_parameter_l {w : SG_set.{u}} (hw : sg_structure.IsOmega w) :
    ∃ p, ∀ c, Mv_family_formula_d (gh_sg_m hw).pair_l p c ↔ Gh_family_d (gh_sg_m hw) c := by
  let B := gh_sg_m hw
  let I := B.pair_l
  obtain ⟨W,hW⟩ := ZF.exists_cartesianProduct B.zf I w w
  obtain ⟨X,hX⟩ := ZF.exists_powerSet B.zf w
  obtain ⟨R,hR⟩ := ZF.exists_powerSet B.zf W
  obtain ⟨L,hL⟩ := ZF.exists_cartesianProduct B.zf I X R
  obtain ⟨p,hp⟩ := SG_set.separation L (Gh_family_d B)
  refine ⟨p,fun c => ⟨?_,?_⟩⟩
  · rintro ⟨A,S,k,d,hd,Y,T,j,l,g⟩
    let M : B.world_m := ⟨c,A,S,k⟩
    let N : B.world_m := ⟨d,Y,T,l⟩
    obtain_dep ⟨e,i,o,m⟩ := mv_iso_fun_l (B := B) (M := M) (N := N) ⟨j,g⟩
    obtain_dep ⟨r,ri,ro,rm⟩ := gh_mem_inv_l e i o m
    exact gh_sg_family_image_l hw (M := N) (N := M) ((hp d).mp hd).2 r ri ro rm
  · rintro ⟨M,rfl,z,s,c⟩
    obtain_dep ⟨N,e,i,o,m,b⟩ := gh_sg_encode_l hw M.native_l c
    have hN := gh_sg_family_image_l hw ⟨M,rfl,z,s,c⟩ e i o m
    have bound : B.model.MemberSubset N.rel W := by
      intro a ha
      obtain_dep ⟨x,y,k⟩ := N.spec.2.2.1 a ha
      obtain ⟨hx,hy⟩ := N.spec.2.2.2 x y ⟨a,k,ha⟩
      exact (hW a).mpr ⟨x,b x hx,y,b y hy,k⟩
    have hn := (hp N.code).mpr ⟨(hL _).mpr
      ⟨N.carrier,(hX _).mpr b,N.rel,(hR _).mpr bound,N.spec.1⟩,hN⟩
    exact (mv_family_read_l I p M).mpr ⟨N,hn,gh_sg_iso_code_l hw M N e i o m⟩

end YesMetaZFC.SetTheory.Multiverse
