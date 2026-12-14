import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryReferences
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! # 同一准备泛型中第一不可数序数的精确比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v w

/-- 两侧共用旧双幂集以下的子集，因而大扩张不能在同一旧序数上新增可数枚举。
    即使幂集在迫后改变，序数上的有序对本身仍是旧集合的检查值。 -/
theoremₛ co_prepared_hartogs_image_l {A : Structure.{u}} {E : Structure.{v}} {F : Structure.{w}}
    (ka : A.Models KP) (wa : _root_.WellFounded A.mem) (kf : F.Models KP) (sep : Sep_schema_d F)
    (ext : Extensional E) (pair : ∀ a b, ∃ p, Pair_d E p a b)
    (e : A.Domain → E.Domain) (ei : Function.Injective e)
    (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, A.mem b a ∧ e b = x)
    (j : E.Domain → F.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, F.mem x (j a) ↔ ∃ b, E.mem b a ∧ j b = x)
    {ω κ T P : A.Domain} (hw : A.IsOmega ω) (sub : A.MemberSubset ω κ)
    (pow : A.IsPowerSetOf T κ) (ppow : A.IsPowerSetOf P T)
    (cover : ∀ X, F.MemberSubset X (j (e P)) → ∃ Y, j Y = X)
    (height : E.IsHartogsNumber (kpair_interpretation_l E ext pair) (e κ) (e ω)) :
    F.IsOmega (j (e ω)) ∧ F.IsHartogsNumber (kp_pair_l kf) (j (e κ)) (j (e ω)) := by
  let I := kp_pair_l ka
  let J := kpair_interpretation_l E ext pair
  let K := kp_pair_l kf
  let h := j ∘ e
  have hi : Function.Injective h := ji.comp ei
  have hf a x : F.mem x (h a) ↔ ∃ b, A.mem b a ∧ h b = x := by
    refine (jf (e a) x).trans ⟨?_,?_⟩
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨c,hc,rfl⟩ := (ef a b).mp hb
      exact ⟨c,hc,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact ⟨e b,(image_member_l e ei ef).mpr hb,rfl⟩
  have reflect (D : E.Domain) (inj : F.IsSetInjectionFromTo K (j D) (j (e κ)) (j (e ω))) :
      E.IsSetInjectionFromTo J D (e κ) (e ω) := by
    have edge x y := image_entry_iff_l j ji jf pair kf.1 x y D
    have rel : E.IsSetRelation J D := by
      intro p hp
      obtain_dep ⟨i,a,ia⟩ := inj.1.1.1 (j p) ((image_member_l j ji jf).mpr hp)
      have z : F.PairMember K i a (j D) := ⟨j p,ia,(image_member_l j ji jf).mpr hp⟩
      obtain ⟨x,_,rfl⟩ := (jf (e κ) i).mp (inj.1.input_mem_of_pairMember z)
      obtain ⟨y,_,rfl⟩ := (jf (e ω) a).mp (inj.1.output_mem_of_pairMember z)
      obtain ⟨q,hq⟩ := J.total x y
      have same := ji (kpair_unique_l F kf.1 (image_kpair_l j jf hq) ia)
      exact ⟨x,y,same ▸ hq⟩
    refine ⟨⟨⟨rel,fun x y z xy xz => ji (inj.1.1.2 _ _ _ ((edge x y).mp xy) ((edge x z).mp xz))⟩,
      fun x => ⟨?_,?_⟩,?_⟩,fun x y z xz yz => ji (inj.2 _ _ _ ((edge x z).mp xz) ((edge y z).mp yz))⟩
    · intro hx
      obtain_dep ⟨y,hy,xy⟩ := inj.1.2.2 (j x) ((image_member_l j ji jf).mpr hx)
      obtain ⟨z,_,rfl⟩ := (jf (e ω) y).mp hy
      exact ⟨z,(edge x z).mpr xy⟩
    · rintro ⟨y,xy⟩
      exact (image_member_l j ji jf).mp (inj.1.input_mem_of_pairMember ((edge x y).mp xy))
    · intro x hx
      obtain_dep ⟨y,hy,xy⟩ := inj.1.2.2 (j x) ((image_member_l j ji jf).mpr hx)
      obtain ⟨z,zh,rfl⟩ := (jf (e ω) y).mp hy
      exact ⟨z,zh,(edge x z).mpr xy⟩
  have uncountable : ¬ F.CardinalLessOrEqual K (h κ) (h ω) := by
    rintro ⟨D,dD⟩
    have bound : F.MemberSubset D (h P) := by
      intro p hp
      obtain_dep ⟨a,b,ab⟩ := dD.1.1.1 p hp
      have edge : F.PairMember K a b D := ⟨p,ab,hp⟩
      obtain ⟨i,iκ,rfl⟩ := (hf κ a).mp (dD.1.input_mem_of_pairMember edge)
      obtain ⟨j₀,jω,rfl⟩ := (hf ω b).mp (dD.1.output_mem_of_pairMember edge)
      obtain ⟨q,hq⟩ := I.total i j₀
      obtain_dep ⟨s,t,si,st,tq⟩ := hq
      have sT := (pow s).mpr (fun x hx => ((si x).mp hx).symm ▸ iκ)
      have tT := (pow t).mpr (fun x hx => ((st x).mp hx).elim (fun eq => eq.symm ▸ iκ)
        (fun eq => eq.symm ▸ sub j₀ jω))
      have qP := (ppow q).mpr (fun x hx => ((tq x).mp hx).elim (fun eq => eq.symm ▸ sT) (fun eq => eq.symm ▸ tT))
      have same := kpair_unique_l F kf.1 (image_kpair_l h hf (show KPair_d A q i j₀ from ⟨s,t,si,st,tq⟩)) ab
      exact same ▸ (image_member_l h hi hf).mpr qP
    obtain ⟨D₀,rfl⟩ := cover D bound
    have bad := (height.2 (e κ) height.1).mpr ⟨D₀,reflect D₀ dD⟩
    exact height.1.wellOrder.linear.irrefl _ bad bad
  have oκ := image_ordinal_l j ji jf ext (fun _ => KP.mem_minimal_exists_d kf) height.1
  refine ⟨il_aux_omega_image_l ka wa kf.1 h hi hf hw,oκ,fun a oa => ⟨?_,?_⟩⟩
  · intro ak
    obtain ⟨a₀,aκ,rfl⟩ := (jf (e κ) a).mp ak
    have oa₀ := image_ordinal_reflect_l j ji jf kf.1 oa
    obtain ⟨D,dD⟩ := (height.2 a₀ oa₀).mp aκ
    exact ⟨j D,image_injection_l j ji jf dD⟩
  · rintro ⟨D,dD⟩
    rcases oa.trichotomy kf.1 oκ (KP.difference_exists_d kf) (KP.intersection_exists_d kf a (h κ)) with eq | ak | ka'
    · exact (uncountable ⟨D,(kf.1.eq_of_same_members a (h κ) eq) ▸ dD⟩).elim
    · exact ak
    · apply False.elim
      let φ := UnarySchema.restrictionMember kpair_convention_l
      let ρ : Env F 1 := ⟨fun _ => h κ,fun _ => h κ⟩
      obtain ⟨C,cC⟩ := sep φ ρ D
      have read p : F.mem p C ↔ F.mem p D ∧ ∃ x y, KPair_d F p x y ∧ F.mem x (h κ) :=
        (cC p).trans (and_congr_right fun _ => Formula.satisfies_restrictionMember_iff K _ _)
      have res : F.IsRestrictionOf K C D (h κ) := by
        refine ⟨fun p hp => ?_,fun x y => ⟨?_,?_⟩⟩
        · obtain_dep ⟨_,x,y,xy,_⟩ := (read p).mp hp
          exact ⟨x,y,xy⟩
        · rintro ⟨p,xy,hp⟩
          obtain_dep ⟨pD,u,v,uv,uk⟩ := (read p).mp hp
          exact ⟨(kpair_injective_l F xy uv).1.symm ▸ uk,p,xy,pD⟩
        · rintro ⟨xk,p,xy,pD⟩
          exact ⟨p,xy,(read p).mpr ⟨pD,x,y,xy,xk⟩⟩
      exact uncountable ⟨C,⟨res.isSetFunctionFromTo dD.1 (oa.transitive (h κ) ka'),fun x y z xz yz =>
        dD.2 _ _ _ ((res.2 x z).mp xz).2 ((res.2 y z).mp yz).2⟩⟩

end YesMetaZFC.SetTheory.Pmax
