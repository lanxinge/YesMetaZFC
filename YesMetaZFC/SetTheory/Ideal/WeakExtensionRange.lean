import YesMetaZFC.SetTheory.Ideal.WeakExtensionImage
import YesMetaZFC.Model.Forcing.Proper.Generic.Hull
import YesMetaZFC.SetTheory.KP.Transitive

/-! # 同一个滤子下小扩张在大扩张中的实际载体 -/
namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing Model.Forcing.Internal
universe u
variable {M N : Structure.{u}}

/-- 地面旧名称的闭支撑可限制到小地面中实际存在的传递容器。 -/
private theoremₛ il_weak_name_down_l (kp : M.Models KP) (kn : N.Models KP)
    (wf : _root_.WellFounded M.mem) (j : M.Domain → N.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, N.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x)
    (subsets : ∀ A X, N.MemberSubset X (j A) → ∃ Y, j Y = X)
    {B t} (named : Name_d N (j B) (j t)) : Name_d M B t := by
  have ki : M.Models KPi := (KPi.models_iff_l).mpr ⟨kp,fun _ _ step x => wf.induction x step⟩
  obtain_dep ⟨T,tr,tT⟩ := KPi.transitive_cover_l ki t
  obtain_dep ⟨S,tS,hS⟩ := named
  letₛ A := ⟪z ∈ S | z ∈ ⌜j T⌝ₛ⟫
  obtain_dep ⟨U,jU⟩ := subsets T A (fun a h => ((hA a).mp h).2)
  have tr' : N.TransitiveSet (j T) := by
    transferₛ from tr via j reading Formula.satisfies_isTransitive_iff
  have sup : Supp_d N (j B) A := by
    intro s sa p ps
    obtain_dep ⟨sS,sT⟩ := (hA s).mp sa
    obtain_dep ⟨a,b,ab,aS,bB⟩ := hS s sS p ps
    obtain_dep ⟨q,qp,aq⟩ := (kpair_union_l N ab a).mpr (.inl rfl)
    exact ⟨a,b,ab,(hA a).mpr ⟨aS,by balance [tr']⟩,bB⟩
  have tj : N.mem (j t) (j U) := jU.symm ▸ (hA (j t)).mpr ⟨tS,(image_member_l j ji jf).mpr tT⟩
  exact ⟨U,(image_member_l j ji jf).mp tj,(image_supp_l kp kn.1 j ji jf).mpr (jU.symm ▸ sup)⟩

section
local_alias "Iₙ" => kp_pair_l kn

/-- 旧小模型是大地面中的集合时，整个小扩张是同一个大泛型下的实际集合值。
    定义域是小模型的名称集合，向下还原由共享子集和传递支撑保证。 -/
theoremₛ il_weak_extension_range_l (kp kn) (sep : Sep_schema_d N)
    (wf) (wn : _root_.WellFounded N.mem)
    (j ji jf subsets)
    (C : N.Domain) (range : ∀ x, N.mem x C ↔ ∃ a, j a = x)
    {B} {b} {G} (bB : N.mem b (j B)) (bG : G b) :
    let E := ext_structure_l (il_weak_names_l kp wf B) (G ∘ j)
    let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
    ∃ t, ∃ D : F.Domain, Ng_name_d N (j B) C t ∧ Val_d N (j B) G t D.val ∧
      ∀ x : F.Domain, F.mem x D ↔ ∃ a : E.Domain, a.val = x.val := by
  let E := ext_structure_l (il_weak_names_l kp wf B) (G ∘ j)
  let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
  have empty {L : Structure.{u}} (k : L.Models KP) (P : L.Domain) : ∃ t, Name_d L P t := by
    letₛ t := ⟪∅[L]⟫
    exact ⟨t,name_empty_l L (KP.exists_pair k) P t ht⟩
  let aeval := ext_iff_l M wf (ground_setlike_l M) B (empty kp B) (G ∘ j)
  let xeval := ext_iff_l N wn (ground_setlike_l N) (j B) (empty kn (j B)) G
  letₛ S := ⟪t ∈ C | Name_d(⌜j B⌝ₛ, t)⟫ via sep with read
  have sup : Supp_d N (j B) S := by
    intro s sS p ps
    obtain_dep ⟨sC,n⟩ := (read s).mp sS
    obtain ⟨s₀,rfl⟩ := (range s).mp sC
    obtain ⟨p₀,_,rfl⟩ := (jf s₀ p).mp ps
    obtain_dep ⟨T,sT,hT⟩ := n
    obtain_dep ⟨a,r,ar,aT,rB⟩ := hT (j s₀) sT (j p₀) ps
    obtain_dep ⟨q,qp,aq⟩ := (kpair_union_l N ar a).mpr (.inl rfl)
    obtain ⟨q₀,_,rfl⟩ := (jf p₀ q).mp qp
    obtain ⟨a₀,_,rfl⟩ := (jf q₀ a).mp aq
    exact ⟨j a₀,r,ar,(read (j a₀)).mpr ⟨(range _).mpr ⟨a₀,rfl⟩,T,aT,hT⟩,rB⟩
  letₛ t := ⟪S ×ₖ (j B)⟫ with prod
  have tn : Name_d N (j B) t := name_adjoin_l N (KP.exists_pair kn) (KP.exists_union kn) sup (fun p hp => by
    obtain_dep ⟨s,sS,r,rB,sr⟩ := (prod p).mp hp
    exact ⟨s,r,sr,sS,rB⟩)
  have canonical : Ng_name_d N (j B) C t := by
    refine ⟨tn,fun s r => ⟨?_,?_⟩⟩
    · rintro ⟨p,sr,pt⟩
      obtain_dep ⟨a,aS,b,bB,c⟩ := (prod p).mp pt
      obtain ⟨rfl,rfl⟩ := kpair_injective_l N sr c
      exact ⟨((read s).mp aS).1,((read s).mp aS).2,bB⟩
    · intro h
      obtain_dep ⟨p,c⟩ := Iₙ.total s r
      exact ⟨p,c,(prod p).mpr ⟨s,(read s).mpr ⟨h.1,h.2.1⟩,r,h.2.2,c⟩⟩
  obtain_dep ⟨D,td,_⟩ := val_exists_unique_l N wn (ground_setlike_l N) (j B) G tn
  have member x : x ∈ D ↔ ∃ s, N.mem s S ∧ Val_d N (j B) G s x := by
    refine (val_mem_l N td).trans ⟨?_,?_⟩
    · rintro ⟨s,r,sr,_,sx⟩
      obtain_dep ⟨sC,ns,_⟩ := (canonical.2 _ _).mp sr
      exact ⟨s,(read s).mpr ⟨sC,ns⟩,sx⟩
    · rintro ⟨s,sS,sx⟩
      obtain_dep ⟨sC,ns⟩ := (read s).mp sS
      exact ⟨s,b,(canonical.2 _ _).mpr ⟨sC,ns,bB⟩,bG,sx⟩
  refine ⟨t,(⟨D,(xeval D).mpr ⟨t,td⟩⟩ : F.Domain),canonical,td,fun x => ?_⟩
  change x.val ∈ D ↔ ∃ a : E.Domain, a.val = x.val
  rw [member]
  constructor
  · rintro ⟨s,sS,sx⟩
    obtain_dep ⟨sC,n⟩ := (read s).mp sS
    obtain ⟨a,rfl⟩ := (range s).mp sC
    obtain_dep ⟨Y,ay,_⟩ := val_exists_unique_l M wf (ground_setlike_l M) B (G ∘ j)
      (il_weak_name_down_l kp kn wf j ji jf subsets n)
    exact ⟨⟨Y,(aeval _).mpr ⟨a,ay⟩⟩,by balance [val_unique_l, weak_val_image_l, kn.1]⟩
  · rintro ⟨a,h⟩
    obtain_dep ⟨s,sx⟩ := (aeval a.val).mp a.property
    have v := weak_val_image_l kp kn.1 wf wn j ji jf sx
    exact ⟨j s,(read _).mpr ⟨(range _).mpr ⟨s,rfl⟩,v.elim fun _ h => h.1.1⟩,h ▸ v⟩

end

end YesMetaZFC.SetTheory.Ideal
