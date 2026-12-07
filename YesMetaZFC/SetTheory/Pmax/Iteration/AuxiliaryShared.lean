import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryDescent
import YesMetaZFC.SetTheory.Descriptive.Analytic.ForbiddenPrefix
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryReferences
import YesMetaZFC.SetTheory.Ideal.WeakExtensionImage
import YesMetaZFC.Model.Forcing.Ground.CheckPool

section _merged_0_AuxiliaryTree
/-! # 共同有限数字词上的分支绝对性 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive Ideal Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u v
variable {M : Structure.{u}}

/-- 弱辅助扩张中任意实际有限禁止词集给出两侧共用的检验树。
    外层通过检验的数字表可能不在弱扩张中，但弱扩张已有自己通过同一检验的表。 -/
theorem il_aux_tree_absolute_l {F : Structure.{v}} (extF : Extensional F)
    (sepF : Sep0_schema_d F) (pairF : ∀ x y, ∃ p, Pair_d F p x y)
    (foundF : ∀ X, (∃ x, F.mem x X) → ∃ x, F.mem x X ∧ ∀ y, F.mem y X → ¬ F.mem y x)
    (kp : M.Models KP) (sep : Sep_schema_d M) (power : ∀ A, ∃ P, M.IsPowerSetOf P A)
    (enum : ∀ A, ∃ ν A', M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) A' ν A ∧
      M.IsSetSurjectiveOnto (kp_pair_l kp) A' ν A)
    (wf : _root_.WellFounded M.mem) {ω B R L : M.Domain} (hw : M.IsOmega ω)
    (space : Fseq_space_d (kp_pair_l kp) ω ω L)
    (O : Cond_order_d M B R B) {U : M.Domain → Prop} (g : Generic_d M B R B U) :
    let E := ext_structure_l (il_weak_names_l kp wf B) U
    ∀ (e : M.Domain → E.Domain), (∀ a, (e a).val = ground_map_l M wf a) →
      (∀ a x, E.mem x (e a) ↔ ∃ y, M.mem y a ∧ e y = x) →
    ∀ (k : E.Domain → F.Domain), Function.Injective k →
      (∀ a x, F.mem x (k a) ↔ ∃ y, E.mem y a ∧ k y = x) →
    ∀ K : E.Domain, E.MemberSubset K (e L) →
      ((∃ f : E.Domain, Fn0_d (e ω) (e ω) f ∧ Af_avoid_d K f) ↔
        ∃ f : F.Domain, Fn0_d (k (e ω)) (k (e ω)) f ∧ Af_avoid_d (k K) f) := by
  let Q := il_weak_names_l kp wf B
  let E := ext_structure_l Q U
  dsimp only
  intro e emap full k ki kfull
  obtain_dep ⟨b,gb⟩ := g.inhabited
  have extE := ext_extensional_l Q U
  have empty : ∃ t, Name_d M B t := by
    obtain_dep ⟨z,hz⟩ := KP.exists_empty kp
    exact ⟨z,name_empty_l M (KP.exists_pair kp) B z hz⟩
  have pairE := val_pair_l kp wf (ground_setlike_l M) empty g
  have sepE : Sep0_schema_d E :=
    Sep_schema_d.bounded_l (val_separation_l kp sep wf (ground_setlike_l M) empty O g)
  have ei : Function.Injective e := fun a c h => ground_map_injective_l M wf kp.1
    ((emap a).symm.trans ((congrArg (fun x : E.Domain => x.val) h).trans (emap c)))
  have fullF a x : F.mem x (k (e a)) ↔ ∃ y, M.mem y a ∧ k (e y) = x := by
    refine (kfull (e a) x).trans ⟨?_,?_⟩
    · rintro ⟨z,zE,rfl⟩
      obtain ⟨y,ya,rfl⟩ := (full a z).mp zE
      exact ⟨y,ya,rfl⟩
    · rintro ⟨y,ya,rfl⟩
      exact ⟨e y,(full a (e y)).mpr ⟨y,ya,rfl⟩,rfl⟩
  have ωE := il_aux_omega_image_l kp wf extE e ei full hw
  have ωF := il_aux_omega_image_l kp wf extF (k ∘ e) (ki.comp ei) fullF hw
  have ordE := image_ordinal_l e ei full kp.1 (ext_foundation_l Q U) (hw.isOrdinal kp)
  have ordF := image_ordinal_l (k ∘ e) (ki.comp ei) fullF kp.1 foundF (hw.isOrdinal kp)
  have wordsE := image_fseq_weak_l kp extE wf e ei full hw space
  have wordsF := image_fseq_weak_l kp extF wf (k ∘ e) (ki.comp ei) fullF hw space
  obtain_dep ⟨A,prodA⟩ := KP.kprod_exists_l kp ω ω
  obtain_dep ⟨C,prodC⟩ := KP.kprod_exists_l kp ω L
  obtain_dep ⟨D,prodD⟩ := KP.kprod_exists_l kp L L
  have prodE {P X Y} (p : M.IsCartesianProduct (kp_pair_l kp) P X Y) :=
    image_product_l (hEN := extE) (hPN := pairE) e ei full p
  have prodF {P X Y} (p : M.IsCartesianProduct (kp_pair_l kp) P X Y) :=
    image_product_l (hEN := extF) (hPN := pairF) (k ∘ e) (ki.comp ei) fullF p
  have pair0E := (kpair_interpretation_l E extE pairE).total
  have pair0F := (kpair_interpretation_l F extF pairF).total
  intro K KL
  have kl : F.MemberSubset (k K) (k (e L)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (kfull K x).mp hx
    exact (kfull (e L) (k y)).mpr ⟨y,KL y hy,rfl⟩
  obtain_dep ⟨T,S,tree,_,edge⟩ := af_tree_exists_l (ω := e ω) (X := e ω) extE sepE (B := K) (prodE prodD)
  obtain_dep ⟨treeF,edgeF⟩ := af_tree_image_l extE extF pair0E k ki kfull tree edge
  exact (af_desc_iff_l extE sepE pair0E ωE ordE wordsE (prodE prodA) (prodE prodC) KL tree
    (fun _ _ => af_edge_entry_l pair0E edge)).trans
      ((il_aux_descent_absolute_l extF kp sep power enum wf hw (C := L) O g gb e emap full k ki kfull ωF S).trans
        (af_desc_iff_l extF sepF pair0F ωF ordF wordsF (prodF prodA) (prodF prodC) kl treeF
          (fun _ _ => af_edge_entry_l pair0F edgeF)).symm)

end YesMetaZFC.SetTheory.Pmax
end _merged_0_AuxiliaryTree

section _merged_1_AuxiliaryShared
/-! # 两侧实际辅助扩张共用原数字副本 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive Ideal Model.Forcing Model.Forcing.Internal Model.SmallGraph
universe u
variable {M N : Structure.{u}}

/-- 外层原滤子拉回弱地面。每个弱扩张中的值由同一个实际名字的像进入外层扩张，
    因此两份数字关系、两张回译图和全部有限数字词在同一成员宇宙中保持原值。 -/
theorem il_aux_shared_l (kp : M.Models KP) (kn : N.Models KP) (sep : Sep_schema_d M)
    (power : ∀ A, ∃ P, M.IsPowerSetOf P A) (wf : _root_.WellFounded M.mem)
    (wn : _root_.WellFounded N.mem) (j : M.Domain → N.Domain) (ji : Function.Injective j)
    (jf : ∀ a x, N.mem x (j a) ↔ ∃ y, M.mem y a ∧ j y = x)
    {ω θ A X B R : M.Domain} (hw : M.IsOmega ω) (oθ : M.IsOrdinal θ) (trA : M.TransitiveSet A)
    (θX : M.MemberSubset θ X) (aX : M.MemberSubset A X) (inh : ∃ x, M.mem x X)
    (space : Fseq_space_d (kp_pair_l kp) ω X B) (O : Cond_order_d M B R B)
    (order : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    {G : N.Domain → Prop} (g : Generic_d N (j B) (j R) (j B) G) :
    let E := ext_structure_l (il_weak_names_l kp wf B) (G ∘ j)
    let F := ext_structure_l (il_weak_names_l kn wn (j B)) G
    ∃ (e : M.Domain → E.Domain) (k : E.Domain → F.Domain) (L : M.Domain) (D S h D' S' h' : E.Domain),
      (∀ a, (e a).val = ground_map_l M wf a) ∧ (∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x) ∧
      Function.Injective k ∧ (∀ a x, F.mem x (k a) ↔ ∃ b, E.mem b a ∧ k b = x) ∧
      (∀ a, (k a).val = a.val) ∧ (∀ a, (k (e a)).val = ground_map_l N wn (j a)) ∧
      E.IsOmega (e ω) ∧ F.IsOmega (k (e ω)) ∧ F.IsOrdinal (k (e θ)) ∧
      E.MemberSubset D (e ω) ∧ Wc_iso_d D S (e θ) h ∧
      E.MemberSubset D' (e ω) ∧ Wc_iso_d D' S' (e A) h' ∧
      F.MemberSubset (k D) (k (e ω)) ∧ Wc_iso_d (k D) (k S) (k (e θ)) (k h) ∧
      F.MemberSubset (k D') (k (e ω)) ∧ Wc_iso_d (k D') (k S') (k (e A)) (k h') ∧
      (∀ s, E.mem s (e L) ↔ ∃ n, E.mem n (e ω) ∧ Fn0_d n (e ω) s) ∧
      (∀ s, F.mem s (k (e L)) ↔ ∃ n, F.mem n (k (e ω)) ∧ Fn0_d n (k (e ω)) s) ∧
      ((∀ X, ∃ ν Y, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) Y ν X ∧
        M.IsSetSurjectiveOnto (kp_pair_l kp) Y ν X) →
        Sep_schema_d N → (∀ X, ∃ P, N.IsPowerSetOf P X) →
        ∀ K : E.Domain, E.MemberSubset K (e L) →
        ((∃ f : E.Domain, Fn0_d (e ω) (e ω) f ∧ Af_avoid_d K f) ↔
          ∃ f : F.Domain, Fn0_d (k (e ω)) (k (e ω)) f ∧ Af_avoid_d (k K) f)) := by
  let U := G ∘ j
  let Q := il_weak_names_l kp wf B
  let T := il_weak_names_l kn wn (j B)
  let E := ext_structure_l Q U
  let F := ext_structure_l T G
  have small := g.ground_pull_l kp kn.1 j ji jf
  obtain_dep ⟨e,D,S,h,D',S',h',emap,ei,ef,ωE,θE,dω,iso,dω',iso'⟩ :=
    il_aux_references_l kp sep wf hw oθ trA θX aX inh space O order small
  have empty {L : Structure.{u}} (k : L.Models KP) (P : L.Domain) : ∃ t, Name_d L P t := by
    obtain_dep ⟨o,ho⟩ := KP.exists_empty k
    exact ⟨o,name_empty_l L (KP.exists_pair k) P o ho⟩
  obtain_dep ⟨k,ki,kf,kval⟩ := il_weak_extension_image_l kp kn wf wn j ji jf B G
  have full (a : M.Domain) (x : F.Domain) : F.mem x (k (e a)) ↔ ∃ b, M.mem b a ∧ k (e b) = x := by
    constructor
    · intro h
      obtain ⟨y,ya,rfl⟩ := (kf (e a) x).mp h
      obtain ⟨b,ba,rfl⟩ := (ef a y).mp ya
      exact ⟨b,ba,rfl⟩
    · rintro ⟨b,ba,rfl⟩
      exact (kf (e a) _).mpr ⟨e b,(ef a _).mpr ⟨b,ba,rfl⟩,rfl⟩
  have ωF := il_aux_omega_image_l kp wf (ext_extensional_l T G) (k ∘ e) (ki.comp ei) full hw
  have θF := image_ordinal_l k ki kf (ext_extensional_l Q U) (ext_foundation_l T G) θE
  have sub {d : E.Domain} (h : E.MemberSubset d (e ω)) : F.MemberSubset (k d) (k (e ω)) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (kf d x).mp hx
    exact (kf (e ω) _).mpr ⟨y,h y hy,rfl⟩
  have image {d r a b : E.Domain} (h : Wc_iso_d d r a b) : Wc_iso_d (k d) (k r) (k a) (k b) := by
    let ρ : Env E 4 := ⟨fun i => [d,r,a,b].get i,fun _ => a⟩
    let φ := wc_iso_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
    exact (wc_iso_sat_l (ext_extensional_l T G) (image_env_l k ρ) ..).mp
      ((delta0_image_l k ki kf (wc_iso_delta_l ..) ρ (φ := φ)).mp
        ((wc_iso_sat_l (ext_extensional_l Q U) ρ ..).mpr h))
  obtain_dep ⟨L,_,words,_,_⟩ := wfc_order_l kp (X := ω) power hw
  have wordsE := image_fseq_weak_l kp (ext_extensional_l Q U) wf e ei ef hw words
  have wordsF := image_fseq_weak_l kp (ext_extensional_l T G) wf (k ∘ e) (ki.comp ei) full hw words
  refine_pack ⟨e,k,L,D,S,h,D',S',h',emap,ef,ki,kf,kval,fun a => ?_,ωE,ωF,θF,dω,iso,dω',iso',
    sub dω,image iso,sub dω',image iso',wordsE,wordsF,?_⟩
  · exact (kval (e a)).trans ((emap a).trans (weak_ground_value_image_l wf wn j jf a))
  · intro enum sepN powerN
    have emptyN := empty kn (j B)
    have orderN := image_cond_order_l kp kn.1 j ji jf O
    have sepF : Sep0_schema_d F :=
      Sep_schema_d.bounded_l (val_separation_l kn sepN wn (ground_setlike_l N) emptyN orderN g)
    exact il_aux_tree_absolute_l (ext_extensional_l T G) sepF
      (val_pair_l kn wn (ground_setlike_l N) emptyN g) (ext_foundation_l T G)
      kp sep power enum wf hw words O small e emap ef k ki kf

end YesMetaZFC.SetTheory.Pmax
end _merged_1_AuxiliaryShared
