import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TreeUnion
import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.ContinuousStage
open scoped YesMetaZFC.Tactic.Slim

/-! # 逐坍缩点类的布尔运算 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Stationary Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {ω δ B X Y A : M.Domain} (base : Baire_d I ω B)

include base in
theoremₛ Tc_stage_d.complement_l (x : Tc_stage_d I ω δ X)
    (neg : ∀ w, M.mem w Y ↔ M.mem w B ∧ ¬ M.mem w X)
    (s : Nat → M.Domain) (onto : Function.Surjective s) : Tc_stage_d I ω δ Y := by
  obtain ⟨Γ,Q,F,T,S,trees,pos,no,forced⟩ := x
  obtain ⟨P,R,dom,order,O⟩ := td_collapse_order_l CM (δ := δ) base.1
  refine ⟨Γ,Q,F,S,T,⟨trees.letters,trees.sequences,trees.neg,trees.pos⟩,?_,?_,
    tc_force_generic_l CM s onto dom order ?_⟩
  · intro w h
    exact (neg _).mpr ⟨(base.2 _).mpr (h.elim fun _ hc => hc.2.2.1),no _ h⟩
  · exact fun w h hw => ((neg _).mp hw).2 (pos _ h)
  intro G gen e _ _ ground
  exact fun w fw => (forced.generic_l CM dom order O gen e ground w fw).symm

variable (s : Nat → M.Domain) (onto : Function.Surjective s)
include onto

/-- 正侧用同步交树，负侧用两棵原负树的并。三种支撑在同一字母表中使用。 -/
theoremₛ Tc_stage_d.inter_l (hw : M.IsOmega ω) (x : Tc_stage_d I ω δ X)
    (y : Tc_stage_d I ω δ Y) (both : ∀ w, M.mem w A ↔ M.mem w X ∧ M.mem w Y) :
    Tc_stage_d I ω δ A := by
  obtain ⟨Γ,Q,F,T,S,trees,pos,no,forced⟩ := x
  obtain ⟨Λ,Q',F',T',S',trees',pos',no',forced'⟩ := y
  obtain ⟨D,L,H,W,pr,space,tree,hit,lift⟩ := tp_projection_inter_l.{u,u} Z hw trees.letters trees'.letters
    trees.sequences trees'.sequences trees.pos trees'.pos
  obtainₛ C, un := ⟪Γ ∪ Λ⟫
  obtainₛ B, total := ⟪D ∪ C⟫
  have subD : M.MemberSubset D B := fun x h => (total _).mpr (.inl h)
  have sub₀ : M.MemberSubset Γ B := fun x h => (total _).mpr (.inr ((un _).mpr (.inl h)))
  have sub₁ : M.MemberSubset Λ B := fun x h => (total _).mpr (.inr ((un _).mpr (.inr h)))
  obtainₛ Z₀, pair := ⟪ω × B⟫ using I
  obtain ⟨K,words⟩ := ZF.fseq_space_exists_l I Z hw Z₀
  obtain ⟨pw,old⟩ := tc_widen_l Z hw subD pr pair space words tree
  obtain ⟨ns,old₀⟩ := tc_widen_l Z hw sub₀ trees.letters pair trees.sequences words trees.neg
  obtain ⟨ns',old₁⟩ := tc_widen_l Z hw sub₁ trees'.letters pair trees'.sequences words trees'.neg
  obtainₛ V, sides := ⟪S ∪ S'⟫
  obtain ⟨nv,either⟩ := tc_union_l Z hw words ns ns' sides
  obtain ⟨P,R,dom,order,O⟩ := td_collapse_order_l CM (δ := δ) hw
  refine ⟨B,Z₀,K,W,V,⟨pair,words,pw,nv⟩,?_,?_,tc_force_generic_l CM s onto dom order ?_⟩
  · intro w h
    obtain ⟨a,b⟩ := (hit _).mp ((old _).mp h)
    exact (both _).mpr ⟨pos _ a,pos' _ b⟩
  · intro w h hw
    obtain ⟨hx,hy⟩ := (both _).mp hw
    exact ((either _).mp h).elim (fun a => no _ ((old₀ _).mp a) hx)
      (fun b => no' _ ((old₁ _).mp b) hy)
  intro G gen e ei ef ground
  let E := extension_l M Z P R P G
  let ZE := preserves_zf_l O Z gen
  let ke := ZF.modelsKP ZE
  let J := kp_pair_l ke
  have wn := image_omega_kp_l e ei ef Z ke hw
  have prod {A B C} (p : M.IsCartesianProduct I A B C) : E.IsCartesianProduct J (e A) (e B) (e C) :=
    image_product_l (hEN := ZE.1) (hPN := KP.exists_pair ke) e ei ef p
  have seq {A V} (p : Fseq_space_d I ω A V) := image_fseq_l Z ZE e ei ef hw wn p
  have widen {A D H T} (ab : M.MemberSubset A B) (ad : M.IsCartesianProduct I D ω A)
      (h : Fseq_space_d I ω D H) (tr : Tree_d H T) :=
    tc_widen_l ZE wn ((image_subset_iff_l e ei ef).mpr ab) (prod ad) (prod pair) (seq h) (seq words)
      (image_tree_l e ei ef tr)
  have main := (widen subD pr space tree).2
  have alt₀ := (widen sub₀ trees.letters trees.sequences trees.neg).2
  have alt₁ := (widen sub₁ trees'.letters trees'.sequences trees'.neg).2
  have join w : E.mem w (e V) ↔ E.mem w (e S) ∨ E.mem w (e S') := by
    rw [ef,ef,ef]
    constructor
    · rintro ⟨v,hv,rfl⟩
      exact ((sides _).mp hv).imp (fun h => ⟨v,h,rfl⟩) (fun h => ⟨v,h,rfl⟩)
    · rintro (⟨v,hv,rfl⟩ | ⟨v,hv,rfl⟩)
      · exact ⟨v,(sides _).mpr (.inl hv),rfl⟩
      · exact ⟨v,(sides _).mpr (.inr hv),rfl⟩
  have split := (tc_union_l ZE wn (seq words) (image_tree_l e ei ef ns) (image_tree_l e ei ef ns') join).2
  intro w fw
  rcases forced.generic_l CM dom order O gen e ground w fw with ht | hs
  · rcases forced'.generic_l CM dom order O gen e ground w fw with ht' | hs'
    · exact .inl ((main _).mpr ((lift E ZE e ei ef wn _).mpr ⟨ht,ht'⟩))
    · exact .inr ((split _).mpr (.inr ((alt₁ _).mpr hs')))
  · exact .inr ((split _).mpr (.inl ((alt₀ _).mpr hs)))

end YesMetaZFC.SetTheory.LargeCardinal
