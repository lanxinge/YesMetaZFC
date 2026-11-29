import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryDescent
import YesMetaZFC.SetTheory.Descriptive.Analytic.ForbiddenPrefix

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
  obtain ⟨b,gb⟩ := g.inhabited
  have extE := ext_extensional_l Q U
  have empty : ∃ t, Name_d M B t := by
    obtain ⟨z,hz⟩ := KP.exists_empty kp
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
  obtain ⟨A,prodA⟩ := KP.kprod_exists_l kp ω ω
  obtain ⟨C,prodC⟩ := KP.kprod_exists_l kp ω L
  obtain ⟨D,prodD⟩ := KP.kprod_exists_l kp L L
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
  obtain ⟨T,S,tree,_,edge⟩ := af_tree_exists_l (ω := e ω) (X := e ω) extE sepE (B := K) (prodE prodD)
  obtain ⟨treeF,edgeF⟩ := af_tree_image_l extE extF pair0E k ki kfull tree edge
  exact (af_desc_iff_l extE sepE pair0E ωE ordE wordsE (prodE prodA) (prodE prodC) KL tree
    (fun _ _ => af_edge_entry_l pair0E edge)).trans
      ((il_aux_descent_absolute_l extF kp sep power enum wf hw (C := L) O g gb e emap full k ki kfull ωF S).trans
        (af_desc_iff_l extF sepF pair0F ωF ordF wordsF (prodF prodA) (prodF prodC) kl treeF
          (fun _ _ => af_edge_entry_l pair0F edgeF)).symm)

end YesMetaZFC.SetTheory.Pmax
