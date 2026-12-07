import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Step
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistorySequence

section _merged_0_RelationSuccessorInsert
/-! # 由一对实际后继箭头同时延长大小迭代图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨β,U,Q₁,G₁,e₁,hβ,p,order,qs,gs,edge⟩ := it_diagram_extend_l Z hw small hα ic src dst su
  obtain_dep ⟨β',U',Q₂,G₂,e₂,hβ',q,order',qt,gt,edge'⟩ := it_diagram_extend_l Z hw large hα iD big big' sv
  have βeq : β' = β := Z.1.eq_of_same_members _ _ fun i => (hβ' i).trans (hβ i).symm
  have Ueq : U' = U := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) Z.1 q.order.relation p.order.relation
    (fun i j => (order' i j).trans (order i j).symm)
  subst β' U'
  obtain_dep ⟨A',a',as⟩ := Structure.IsSequenceOfLength.exists_append (value := b) (ZF.modelsKP Z) I
    ⟨small.order.ordinal,h.marker,h.marker_domain⟩ p.order.ordinal hβ
  obtain_dep ⟨F',j',fs⟩ := Structure.IsSequenceOfLength.exists_append (value := f') (ZF.modelsKP Z) I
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
    refine_pack ⟨a'.2.1,a'.2.2,j'.2.1,j'.2.2,?_,?_,?_⟩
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
        · obtain_dep ⟨k,ik,comp⟩ := tip_map hi large gt ig
          exact (comp.2 m b).mpr ⟨a,h.marker_move i ξ k m a ik (old hi as im) ia,ab⟩
        · subst i
          have em := tip h.marker_domain as im
          subst m
          have nd := (qt α d').mpr (.inr ⟨rfl,rfl⟩)
          have fg := q.elementary α α g d' Y' S' d' Y' S' ig nd nd big' big'
          obtain_dep ⟨n,_,bn⟩ := fg.1.1.2.2 b (sv.1.1.output_mem_of_pairMember ab)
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
        · obtain_dep ⟨g₀,ig₀,cg⟩ := tip_map hi small gs ig
          obtain_dep ⟨k₀,ik₀,ck⟩ := tip_map hi large gt ik
          obtain_dep ⟨x₀,xx₀,x₀y⟩ := (cg.2 x y).mp xy
          obtain_dep ⟨z₀,zz₀,z₀w⟩ := (ck.2 z w).mp zw
          exact square x₀ y z₀ w x₀y (h.commute i ξ g₀ k₀ m f ig₀ ik₀ (old hi fs im) if₀ x x₀ z z₀ xx₀ xz zz₀) z₀w
        · subst i
          have em := tip h.factor_domain fs im
          subst m
          exact (p.identity α g ig x y xy) ▸ (q.identity α k ik z w zw) ▸ xz
  exact_pack ⟨β,U,Q₁,G₁,Q₂,G₂,A',F',e₁,e₂,hβ,p,q,paired,order,qs,qt,gs,gt,as,fs,edge,edge'⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationSuccessorInsert

section _merged_1_RelationHistorySuccessor
/-! # 在实际历史序列上追加成对后继 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 从给定末项及两条实际后继箭头生成下一份历史记录。换码比较逐箭头保持，旧历史逐列进入新记录。 -/
theorem il_history_append_successor_l {ω α ξ T Q G H r Q' G' A F
    c X R d Y S c' X' R' d' Y' S' a b f f' u v : M.Domain}
    (hw : M.IsOmega ω) (hs : M.SuccessorOf α ξ) (small : It_diagram_d I ω α T Q G)
    (seq : Il_history_sequence_d Z (ω := ω) (α := α) (T := T) (Q := Q) (G := G) H)
    (last : Rd_entry_d ξ r H) (code : Rt_tuple_d (fun i : Fin 8 => [α,T,Q,G,Q',G',A,F].get i) r)
    (ic : Rd_entry_d ξ c Q) (iD : Rd_entry_d ξ d Q') (ia : Rd_entry_d ξ a A) (if₀ : Rd_entry_d ξ f F)
    (src : Smdl_d I c X R) (big : Smdl_d I d Y S) (dst : Smdl_d I c' X' R') (big' : Smdl_d I d' Y' S')
    (su : Smap_d I ω c c' X X' u) (sv : Smap_d I ω d d' Y Y' v) (ab : Rd_entry_d a b v)
    (inject : M.IsSetInjectionFromTo I f' X' Y')
    (onto : ∀ y, Rd_entry_d y b S' ↔ ∃ x, Rd_entry_d x y f')
    (atomic : ∀ x y a b, Rd_entry_d x a f' → Rd_entry_d y b f' → (Rd_entry_d x y R' ↔ Rd_entry_d a b S'))
    (square : ∀ x y a b, Rd_entry_d x y u → Rd_entry_d x a f → Rd_entry_d a b v → Rd_entry_d y b f') :
    ∃ H' s, ∃ w : Fin 8 → M.Domain, Rt_tuple_d w s ∧ M.SuccessorOf (w 0) α ∧ Il_frame_d I ω (w 0) (w 1) w ∧
      Il_history_sequence_d Z (ω := ω) (α := w 0) (T := w 1) (Q := w 2) (G := w 3) H' ∧
      (∀ i j, Rd_entry_d i j (w 1) ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ Rd_entry_d i ξ T)) ∧
      (∀ i x, Rd_entry_d i x (w 2) ↔ Rd_entry_d i x Q ∨ i = α ∧ x = c') ∧
      (∃ e, ∀ i j g, It_map_d (w 3) i j g ↔ It_next_d α ξ G e u i j g) ∧
      Rd_entry_d α d' (w 4) ∧ Rd_entry_d α b (w 6) ∧ Rd_entry_d α f' (w 7) ∧
      It_map_d (w 3) ξ α u ∧ It_map_d (w 5) ξ α v ∧
      ∀ i t, Rd_entry_d i t H' ↔ Rd_entry_d i t H ∨ i = α ∧ t = s := by
  obtain_dep ⟨r₀,z,lr,zc,e₀,e₁,e₂,e₃,frame,contains⟩ := seq.last_l Z small hs
  have eq := seq.function.2 ξ r₀ r lr last
  subst r₀
  have ez := rt_tuple_inj_l zc code
  subst z
  obtain_dep ⟨β,U,Q₁,G₁,Q₂,G₂,A',F',e₁,e₂,hβ,p,q,paired,order,qs,qt,gs,gt,as,fs,edge,edge'⟩ :=
    il_pair_successor_insert_l Z hw hs small frame.large frame.pair ic iD ia if₀ src big dst big' su sv ab inject onto atomic square
  let w : Fin 8 → M.Domain := fun i => [β,U,Q₁,G₁,Q₂,G₂,A',F'].get i
  have nf : Il_frame_d I ω β U w := ⟨fun _ h => h,fun i j => ⟨fun h => ⟨h,(p.order.bound i j h).2⟩,And.left⟩,p,q,paired⟩
  obtain_dep ⟨s,sc⟩ := rt_tuple_exists_l (ZF.modelsKP Z) w
  have no : ¬ M.mem α α := KP.mem_irrefl_d (ZF.modelsKP Z) α
  have oldcmp i j (hj : M.mem j α) : Rd_entry_d i j U ↔ Rd_entry_d i j T :=
    (order i j).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hj)).elim),Or.inl⟩
  have oldmodel i x (hi : M.mem i α) : Rd_entry_d i x Q₁ ↔ Rd_entry_d i x Q :=
    (qs i x).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hi)).elim),Or.inl⟩
  have oldarrow i j g (hj : M.mem j α) : It_map_d G₁ i j g ↔ It_map_d G i j g :=
    (gs i j g).trans ⟨fun h => h.elim id (fun h => (no (h.1 ▸ hj)).elim),Or.inl⟩
  have inc : ∀ a : Fin 6, M.MemberSubset ([α,T,Q,G,Q',G',A,F].get (Fin.natAdd 2 a)) (w (Fin.natAdd 2 a)) := by
    have hq := il_table_subset_l Z small.model_function.1 (fun i a ia => (qs i a).mpr (.inl ia))
    have hg := il_arrow_table_subset_l Z small.order small.map_function small.map_domain (fun i j a ia => (gs i j a).mpr (.inl ia))
    have hQ := il_table_subset_l Z frame.large.model_function.1 (fun i a ia => (qt i a).mpr (.inl ia))
    have hG := il_arrow_table_subset_l Z small.order frame.large.map_function frame.large.map_domain (fun i j a ia => (gt i j a).mpr (.inl ia))
    have hA := il_table_subset_l Z frame.pair.marker.1 (fun i a ia => (as i a).mpr (.inl ia))
    have hF := il_table_subset_l Z frame.pair.factor.1 (fun i a ia => (fs i a).mpr (.inl ia))
    exact Fin.cases hq (Fin.cases hg (Fin.cases hQ (Fin.cases hG (Fin.cases hA (Fin.cases hF (fun i => Fin.elim0 i))))))
  obtain_dep ⟨H',seq',entries⟩ := seq.append_l Z small.order.ordinal sc hβ nf oldcmp oldmodel oldarrow
    (fun i t m it mc a x hx => inc a x (contains i t m it mc a x hx))
  exact_pack ⟨H',s,w,sc,hβ,nf,seq',order,qs,⟨e₁,gs⟩,(qt α d').mpr (.inr ⟨rfl,rfl⟩),(as α b).mpr (.inr ⟨rfl,rfl⟩),
    (fs α f').mpr (.inr ⟨rfl,rfl⟩),edge,edge',entries⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistorySuccessor
