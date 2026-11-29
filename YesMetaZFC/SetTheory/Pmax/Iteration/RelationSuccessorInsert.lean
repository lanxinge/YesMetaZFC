import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step

/-! # 由一对实际后继箭头同时延长大小迭代图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 把已构造的一对后继和精确比较图写入迭代史。到新行的任意旧箭头继承末边的交换方程。 -/
theorem il_pair_successor_insert_l {ω α ξ T Q G Q' G' A F
    c X R d Y S c' X' R' d' Y' S' a b f f' u v : M.Domain}
    (hw : M.IsOmega ω) (hα : M.SuccessorOf α ξ)
    (small : It_diagram_d I ω α T Q G) (large : It_diagram_d I ω α T Q' G')
    (h : Il_pair_rows_d I α Q G Q' G' A F)
    (ic : Rd_entry_d ξ c Q) (iD : Rd_entry_d ξ d Q') (ia : Rd_entry_d ξ a A) (if₀ : Rd_entry_d ξ f F)
    (src : Smdl_d I c X R) (big : Smdl_d I d Y S) (dst : Smdl_d I c' X' R') (big' : Smdl_d I d' Y' S')
    (su : Smap_d I ω c c' X X' u) (sv : Smap_d I ω d d' Y Y' v) (ab : Rd_entry_d a b v)
    (inject : M.IsSetInjectionFromTo I f' X' Y')
    (onto : ∀ y, Rd_entry_d y b S' ↔ ∃ x, Rd_entry_d x y f')
    (atomic : ∀ x y a b, Rd_entry_d x a f' → Rd_entry_d y b f' → (Rd_entry_d x y R' ↔ Rd_entry_d a b S'))
    (square : ∀ x y a b, Rd_entry_d x y u → Rd_entry_d x a f → Rd_entry_d a b v → Rd_entry_d y b f') :
    ∃ β U Q₁ G₁ Q₂ G₂ A' F' e₁ e₂,
      M.SuccessorOf β α ∧ It_diagram_d I ω β U Q₁ G₁ ∧ It_diagram_d I ω β U Q₂ G₂ ∧
      Il_pair_rows_d I β Q₁ G₁ Q₂ G₂ A' F' ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ Rd_entry_d i ξ T)) ∧
      (∀ i t, Rd_entry_d i t Q₁ ↔ Rd_entry_d i t Q ∨ i = α ∧ t = c') ∧
      (∀ i t, Rd_entry_d i t Q₂ ↔ Rd_entry_d i t Q' ∨ i = α ∧ t = d') ∧
      (∀ i j g, It_map_d G₁ i j g ↔ It_next_d α ξ G e₁ u i j g) ∧
      (∀ i j g, It_map_d G₂ i j g ↔ It_next_d α ξ G' e₂ v i j g) ∧
      (∀ i t, Rd_entry_d i t A' ↔ Rd_entry_d i t A ∨ i = α ∧ t = b) ∧
      (∀ i t, Rd_entry_d i t F' ↔ Rd_entry_d i t F ∨ i = α ∧ t = f') ∧
      It_map_d G₁ ξ α u ∧ It_map_d G₂ ξ α v := by
  obtain ⟨β,U,Q₁,G₁,e₁,hβ,p,order,qs,gs,edge⟩ := it_diagram_extend_l Z hw small hα ic src dst su
  obtain ⟨β',U',Q₂,G₂,e₂,hβ',q,order',qt,gt,edge'⟩ := it_diagram_extend_l Z hw large hα iD big big' sv
  have βeq : β' = β := Z.1.eq_of_same_members _ _ fun i => (hβ' i).trans (hβ i).symm
  have Ueq : U' = U := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) Z.1 q.order.relation p.order.relation
    (fun i j => (order' i j).trans (order i j).symm)
  subst β' U'
  obtain ⟨A',a',as⟩ := Structure.IsSequenceOfLength.exists_append (value := b) (ZF.modelsKP Z) I
    ⟨small.order.ordinal,h.marker,h.marker_domain⟩ p.order.ordinal hβ
  obtain ⟨F',j',fs⟩ := Structure.IsSequenceOfLength.exists_append (value := f') (ZF.modelsKP Z) I
    ⟨small.order.ordinal,h.factor,h.factor_domain⟩ p.order.ordinal hβ
  have no : ¬ M.mem α α := KP.mem_irrefl_d (ZF.modelsKP Z) α
  have split i (hi : M.mem i β) : M.mem i α ∨ i = α := ((hβ i).mp hi).imp id (Z.1.eq_of_same_members i α)
  have old {K K' z i x : M.Domain} (hi : M.mem i α)
      (spec : ∀ i x, Rd_entry_d i x K' ↔ Rd_entry_d i x K ∨ i = α ∧ x = z) :
      Rd_entry_d i x K' → Rd_entry_d i x K := fun a => ((spec i x).mp a).elim id (fun a => (no (a.1 ▸ hi)).elim)
  have tip {K K' z x : M.Domain} (dom : M.IsDomainOf I α K)
      (spec : ∀ i x, Rd_entry_d i x K' ↔ Rd_entry_d i x K ∨ i = α ∧ x = z) :
      Rd_entry_d α x K' → x = z := fun a => ((spec α x).mp a).elim (fun a => (no ((dom α).mpr ⟨x,a⟩)).elim) And.right
  have old_map {H H' e t i j g : M.Domain} (hj : M.mem j α)
      (spec : ∀ i j g, It_map_d H' i j g ↔ It_next_d α ξ H e t i j g) :
      It_map_d H' i j g → It_map_d H i j g := fun a => ((spec i j g).mp a).elim id (fun a => (no (a.1 ▸ hj)).elim)
  have tip_map {K H H' e t i g : M.Domain} (hi : M.mem i α)
      (base : It_diagram_d I ω α T K H)
      (spec : ∀ i j g, It_map_d H' i j g ↔ It_next_d α ξ H e t i j g) :
      It_map_d H' i α g → ∃ g₀, It_map_d H i ξ g₀ ∧ It_comp_d g₀ t g := by
    intro a
    rcases (spec i α g).mp a with a | ⟨_,⟨eq,_⟩ | a⟩
    · exact (no (base.order.bound i α (base.map_bound_l Z a)).2).elim
    · exact (no (eq ▸ hi)).elim
    · exact a
  have paired : Il_pair_rows_d I β Q₁ G₁ Q₂ G₂ A' F' := by
    refine ⟨a'.2.1,a'.2.2,j'.2.1,j'.2.2,?_,?_,?_⟩
    · intro i m k c₀ X₀ R₀ d₀ Y₀ S₀ im ik ic id xc yd
      rcases split i ((a'.2.2 i).mpr ⟨m,im⟩) with hi | hi
      · exact h.row i m k c₀ X₀ R₀ d₀ Y₀ S₀ (old hi as im) (old hi fs ik) (old hi qs ic) (old hi qt id) xc yd
      · subst i
        have em := tip h.marker_domain as im
        have ek := tip h.factor_domain fs ik
        have ec := tip small.model_domain qs ic
        have ed := tip large.model_domain qt id
        subst m k c₀ d₀
        obtain ⟨rfl,rfl⟩ := smdl_unique_l I xc dst
        obtain ⟨rfl,rfl⟩ := smdl_unique_l I yd big'
        exact ⟨sv.1.1.output_mem_of_pairMember ab,inject,onto,atomic⟩
    · intro i j g m n ig im jn
      rcases split j ((a'.2.2 j).mpr ⟨n,jn⟩) with hj | hj
      · have g₀ := old_map hj gt ig
        have hi := (large.order.bound i j (large.map_bound_l Z g₀)).1
        exact h.marker_move i j g m n g₀ (old hi as im) (old hj as jn)
      · subst j
        have en := tip h.marker_domain as jn
        subst n
        rcases split i ((a'.2.2 i).mpr ⟨m,im⟩) with hi | hi
        · obtain ⟨k,ik,comp⟩ := tip_map hi large gt ig
          exact (comp.2 m b).mpr ⟨a,h.marker_move i ξ k m a ik (old hi as im) ia,ab⟩
        · subst i
          have em := tip h.marker_domain as im
          subst m
          have nd := (qt α d').mpr (.inr ⟨rfl,rfl⟩)
          have fg := q.elementary α α g d' Y' S' d' Y' S' ig nd nd big' big'
          obtain ⟨n,_,bn⟩ := fg.1.1.2.2 b (sv.1.1.output_mem_of_pairMember ab)
          exact (q.identity α g ig b n bn).symm ▸ bn
    · intro i j g k m n ig ik im jn x y z w xy xz zw
      rcases split j ((j'.2.2 j).mpr ⟨n,jn⟩) with hj | hj
      · have g₀ := old_map hj gs ig
        have hi := (small.order.bound i j (small.map_bound_l Z g₀)).1
        exact h.commute i j g k m n g₀ (old_map hj gt ik) (old hi fs im) (old hj fs jn) x y z w xy xz zw
      · subst j
        have en := tip h.factor_domain fs jn
        subst n
        rcases split i ((j'.2.2 i).mpr ⟨m,im⟩) with hi | hi
        · obtain ⟨g₀,ig₀,cg⟩ := tip_map hi small gs ig
          obtain ⟨k₀,ik₀,ck⟩ := tip_map hi large gt ik
          obtain ⟨x₀,xx₀,x₀y⟩ := (cg.2 x y).mp xy
          obtain ⟨z₀,zz₀,z₀w⟩ := (ck.2 z w).mp zw
          exact square x₀ y z₀ w x₀y (h.commute i ξ g₀ k₀ m f ig₀ ik₀ (old hi fs im) if₀ x x₀ z z₀ xx₀ xz zz₀) z₀w
        · subst i
          have em := tip h.factor_domain fs im
          subst m
          exact (p.identity α g ig x y xy) ▸ (q.identity α k ik z w zw) ▸ xz
  exact ⟨β,U,Q₁,G₁,Q₂,G₂,A',F',e₁,e₂,hβ,p,q,paired,order,qs,qt,gs,gt,as,fs,edge,edge'⟩

end YesMetaZFC.SetTheory.Pmax
