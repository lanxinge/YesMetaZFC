import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.LimitDiagram
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryUnion

section _merged_0_RelationLimitInsert
/-! # 把精确成员截面接到两行迭代史的极限位置 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在全序数枝上保留给定的小极限，同时追加大极限。旧图逐项保留，比较图与全部新箭头交换。 -/
theorem il_pair_limit_insert_l {ω α T Q G Q' G' A F c X R P : M.Domain}
    (hw : M.IsOmega ω) (hl : M.IsLimitOrdinal α)
    (small : It_diagram_d I ω α T Q G) (large : It_diagram_d I ω α T Q' G')
    (linear : It_branch_d α T α) (h : Il_pair_rows_d I α Q G Q' G' A F)
    (cp : It_cone_d I ω α Q G c X R P) :
    ∃ β U Q₁ G₁ Q₂ G₂ A' F' d Y S P' m D e V f u v,
      M.SuccessorOf β α ∧ It_diagram_d I ω β U Q₁ G₁ ∧ It_diagram_d I ω β U Q₂ G₂ ∧
      Il_pair_rows_d I β Q₁ G₁ Q₂ G₂ A' F' ∧
      It_cone_d I ω α Q' G' d Y S P' ∧
      (∀ i j, Rd_entry_d i j U ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i α)) ∧
      (∀ i b, Rd_entry_d i b Q₁ ↔ Rd_entry_d i b Q ∨ i = α ∧ b = c) ∧
      (∀ i b, Rd_entry_d i b Q₂ ↔ Rd_entry_d i b Q' ∨ i = α ∧ b = d) ∧
      (∀ i j g, It_map_d G₁ i j g ↔ It_finish_d α G P u i j g) ∧
      (∀ i j g, It_map_d G₂ i j g ↔ It_finish_d α G' P' v i j g) ∧
      (∀ i b, Rd_entry_d i b A' ↔ Rd_entry_d i b A ∨ i = α ∧ b = m) ∧
      (∀ i b, Rd_entry_d i b F' ↔ Rd_entry_d i b F ∨ i = α ∧ b = f) ∧
      (∀ i a g, Rd_entry_d i a A → Rd_entry_d i g P' → Rd_entry_d a m g) ∧
      (∀ y, M.mem y D ↔ Rd_entry_d y m S) ∧ Ssub_d I d e Y S D V ∧
      M.IsSetBijectionFromTo I f X D ∧ Smap_d I ω c e X D f ∧
      (∀ x y, Rd_entry_d x y f ↔ ∃ i, Il_limit_row_d P P' F i x y) := by
  obtain_dep ⟨d,Y,S,P',m,D,e,V,f,cq,hm,marks,cut,sub,bij,iso,vals⟩ :=
    il_given_limit_l Z hw small large linear h cp
  obtain_dep ⟨β,U,Q₁,G₁,u,hβ,p,order,models₁,maps₁⟩ := it_limit_diagram_l Z hw small hl linear cp
  obtain_dep ⟨β',U',Q₂,G₂,v,hβ',q,order',models₂,maps₂⟩ := it_limit_diagram_l Z hw large hl linear cq
  have βeq : β' = β := Z.1.eq_of_same_members _ _ fun i => (hβ' i).trans (hβ i).symm
  have Ueq : U' = U := Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) Z.1 q.order.relation p.order.relation
    (fun i j => (order' i j).trans (order i j).symm)
  subst β' U'
  obtain_dep ⟨A',a',as⟩ := Structure.IsSequenceOfLength.exists_append (value := m) (ZF.modelsKP Z) I
    ⟨small.order.ordinal,h.marker,h.marker_domain⟩ p.order.ordinal hβ
  obtain_dep ⟨F',f',fs⟩ := Structure.IsSequenceOfLength.exists_append (value := f) (ZF.modelsKP Z) I
    ⟨small.order.ordinal,h.factor,h.factor_domain⟩ p.order.ordinal hβ
  have no : ¬ M.mem α α := KP.mem_irrefl_d (ZF.modelsKP Z) α
  have split i (hi : M.mem i β) : M.mem i α ∨ i = α := ((hβ i).mp hi).imp id (Z.1.eq_of_same_members i α)
  have old {K K' z i x : M.Domain} (hi : M.mem i α)
      (spec : ∀ i x, Rd_entry_d i x K' ↔ Rd_entry_d i x K ∨ i = α ∧ x = z) :
      Rd_entry_d i x K' → Rd_entry_d i x K := fun a => ((spec i x).mp a).elim id (fun a => (no (a.1 ▸ hi)).elim)
  have tip {K K' z x : M.Domain} (dom : M.IsDomainOf I α K)
      (spec : ∀ i x, Rd_entry_d i x K' ↔ Rd_entry_d i x K ∨ i = α ∧ x = z) :
      Rd_entry_d α x K' → x = z := fun a => ((spec α x).mp a).elim (fun a => (no ((dom α).mpr ⟨x,a⟩)).elim) And.right
  have old_map {H H' C w i j g : M.Domain} (hj : M.mem j α)
      (spec : ∀ i j g, It_map_d H' i j g ↔ It_finish_d α H C w i j g) :
      It_map_d H' i j g → It_map_d H i j g := fun a => ((spec i j g).mp a).elim id (fun a => (no (a.1 ▸ hj)).elim)
  have tip_map {K H H' C w i g : M.Domain} (hi : M.mem i α)
      (base : It_diagram_d I ω α T K H)
      (spec : ∀ i j g, It_map_d H' i j g ↔ It_finish_d α H C w i j g) :
      It_map_d H' i α g → Rd_entry_d i g C := by
    intro a
    rcases (spec i α g).mp a with a | ⟨_,⟨e,_⟩ | a⟩
    · exact (no (base.order.bound i α (base.map_bound_l Z a)).2).elim
    · exact (no (e ▸ hi)).elim
    · exact a
  have limit_mem y : Rd_entry_d y m S ↔ ∃ x, Rd_entry_d x y f :=
    (cut y).symm.trans ⟨fun hy => by obtain_dep ⟨x,_,xy⟩ := bij.2 y hy; exact ⟨x,xy⟩,
      fun ⟨x,xy⟩ => bij.1.1.output_mem_of_pairMember xy⟩
  have new_row : M.mem m Y ∧ M.IsSetInjectionFromTo I f X Y ∧
      (∀ y, Rd_entry_d y m S ↔ ∃ x, Rd_entry_d x y f) ∧
      ∀ x y a b, Rd_entry_d x a f → Rd_entry_d y b f → (Rd_entry_d x y R ↔ Rd_entry_d a b S) := by
    refine ⟨hm,⟨bij.1.1.mono_target_l I sub.subset,bij.1.2⟩,limit_mem,?_⟩
    intro x y a b xa yb
    exact (iso.relation_l I Z hw cp.model sub.target xa yb).trans ((sub.relation a b).trans
      ((and_iff_right (bij.1.1.output_mem_of_pairMember xa)).trans (and_iff_right (bij.1.1.output_mem_of_pairMember yb))))
  have paired : Il_pair_rows_d I β Q₁ G₁ Q₂ G₂ A' F' := by
    refine_pack ⟨a'.2.1,a'.2.2,f'.2.1,f'.2.2,?_,?_,?_⟩
    · intro i n k c₀ X₀ R₀ d₀ Y₀ S₀ ia ik ic id xc yd
      rcases split i ((a'.2.2 i).mpr ⟨n,ia⟩) with hi | rfl
      · exact h.row i n k c₀ X₀ R₀ d₀ Y₀ S₀ (old hi as ia) (old hi fs ik) (old hi models₁ ic) (old hi models₂ id) xc yd
      · have en := tip h.marker_domain as ia
        have ek := tip h.factor_domain fs ik
        have ec := tip small.model_domain models₁ ic
        have ed := tip large.model_domain models₂ id
        subst n k c₀ d₀
        obtain ⟨rfl,rfl⟩ := smdl_unique_l I xc cp.model
        obtain ⟨rfl,rfl⟩ := smdl_unique_l I yd cq.model
        exact new_row
    · intro i j g a b ig ia jb
      rcases split j ((a'.2.2 j).mpr ⟨b,jb⟩) with hj | hj
      · have g₀ := old_map hj maps₂ ig
        have hi := (large.order.bound i j (large.map_bound_l Z g₀)).1
        exact h.marker_move i j g a b g₀ (old hi as ia) (old hj as jb)
      · subst j
        have eb := tip h.marker_domain as jb
        subst b
        rcases split i ((a'.2.2 i).mpr ⟨a,ia⟩) with hi | hi
        · exact marks i a g (old hi as ia) (tip_map hi large maps₂ ig)
        · subst i
          have ea := tip h.marker_domain as ia
          subst a
          have nd := (models₂ α d).mpr (.inr ⟨rfl,rfl⟩)
          have fg := q.elementary α α g d Y S d Y S ig nd nd cq.model cq.model
          obtain_dep ⟨n,_,mn⟩ := fg.1.1.2.2 m hm
          exact (q.identity α g ig m n mn).symm ▸ mn
    · intro i j g k a b ig ik ia jb x y z w xy xz zw
      rcases split j ((f'.2.2 j).mpr ⟨b,jb⟩) with hj | hj
      · have g₀ := old_map hj maps₁ ig
        have hi := (small.order.bound i j (small.map_bound_l Z g₀)).1
        exact h.commute i j g k a b g₀ (old_map hj maps₂ ik) (old hi fs ia) (old hj fs jb) x y z w xy xz zw
      · subst j
        have eb := tip h.factor_domain fs jb
        subst b
        rcases split i ((f'.2.2 i).mpr ⟨a,ia⟩) with hi | hi
        · exact (vals y w).mpr ⟨i,g,k,a,x,z,tip_map hi small maps₁ ig,tip_map hi large maps₂ ik,old hi fs ia,xy,xz,zw⟩
        · subst i
          have ea := tip h.factor_domain fs ia
          subst a
          exact (p.identity α g ig x y xy) ▸ (q.identity α k ik z w zw) ▸ xz
  exact_pack ⟨β,U,Q₁,G₁,Q₂,G₂,A',F',d,Y,S,P',m,D,e,V,f,u,v,hβ,p,q,paired,cq,order,models₁,models₂,
    maps₁,maps₂,as,fs,marks,cut,sub,bij,iso,vals⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationLimitInsert

section _merged_1_RelationHistoryLimit
/-! # 从实际前缀集生成给定极限处的下一份历史记录 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 合并任意共尾相容前缀后追加给定的小极限。小行与输入史逐图相等，
    大行极限及它的比较图进入同一个实际历史记录。 -/
theorem il_history_limit_l {ω α T Q G C c X R P : M.Domain}
    (hw : M.IsOmega ω) (hl : M.IsLimitOrdinal α) (small : It_diagram_d I ω α T Q G)
    (br : It_branch_d α T α) (h : Il_frames_d I ω α T C)
    (input : ∀ s (v : Fin 8 → M.Domain), M.mem s C → Rt_tuple_d v s →
      (∀ i x, Rd_entry_d i x (v 2) ↔ M.mem i (v 0) ∧ Rd_entry_d i x Q) ∧
      ∀ i j f, It_map_d (v 3) i j f ↔ M.mem j (v 0) ∧ It_map_d G i j f)
    (cp : It_cone_d I ω α Q G c X R P) :
    ∃ r, ∃ v : Fin 8 → M.Domain, Rt_tuple_d v r ∧ M.SuccessorOf (v 0) α ∧ Il_frame_d I ω (v 0) (v 1) v ∧
      (∀ i j, Rd_entry_d i j (v 1) ↔ Rd_entry_d i j T ∨ j = α ∧ (i = α ∨ M.mem i α)) ∧
      (∀ i a, Rd_entry_d i a (v 2) ↔ Rd_entry_d i a Q ∨ i = α ∧ a = c) ∧
      (∃ e, ∀ i j g, It_map_d (v 3) i j g ↔ It_finish_d α G P e i j g) ∧
      (∀ s (w : Fin 8 → M.Domain), M.mem s C → Rt_tuple_d w s → ∀ a : Fin 6,
        M.MemberSubset (w (Fin.natAdd 2 a)) (v (Fin.natAdd 2 a))) ∧
      ∃ d Y W P' m D e S f, Rd_entry_d α d (v 4) ∧ Rd_entry_d α m (v 6) ∧ Rd_entry_d α f (v 7) ∧
        Smdl_d I d Y W ∧ Ssub_d I d e Y W D S ∧ (∀ y, M.mem y D ↔ Rd_entry_d y m W) ∧
        M.IsSetBijectionFromTo I f X D ∧ Smap_d I ω c e X D f ∧
        (∀ i g, M.mem i α → (Rd_entry_d i g P' ↔ It_map_d (v 5) i α g)) ∧
        (∀ y, M.mem y Y → ∃ i g x, M.mem i α ∧ It_map_d (v 5) i α g ∧ Rd_entry_d x y g) ∧
        ∀ i a b k x y z w, Rd_entry_d i a P → Rd_entry_d i b P' → Rd_entry_d i k (v 7) →
          Rd_entry_d x y a → Rd_entry_d x z k → Rd_entry_d z w b → Rd_entry_d y w f := by
  obtain_dep ⟨U,sm,lg,pp,_,old⟩ := il_frames_union_l Z small.order h
  have qm i a (hi : M.mem i α) : Rd_entry_d i a (U 0) ↔ Rd_entry_d i a Q := by
    obtain_dep ⟨r,v,hr,code,iv⟩ := h.cofinal i hi
    exact (((old r v hr code).2.1 i a iv).1.trans (((input r v hr code).1 i a).trans (and_iff_right iv)))
  have eqQ : U 0 = Q := sm.model_function.1.eq_of_pairMember_iff Z.1 small.model_function.1 (fun i a =>
    ⟨fun a => (qm i _ ((sm.model_domain i).mpr ⟨_,a⟩)).mp a,
      fun a => (qm i _ ((small.model_domain i).mpr ⟨_,a⟩)).mpr a⟩)
  have gm i j a (hj : M.mem j α) : It_map_d (U 1) i j a ↔ It_map_d G i j a := by
    obtain_dep ⟨r,v,hr,code,jv⟩ := h.cofinal j hj
    exact (((old r v hr code).2.2 i j a jv).1.trans (((input r v hr code).2 i j a).trans (and_iff_right jv)))
  have eqG : U 1 = G := sm.map_function.1.eq_of_pairMember_iff Z.1 small.map_function.1 (fun p f => by
    constructor
    · intro pf
      have pt := (sm.map_domain p).mpr ⟨f,pf⟩
      obtain_dep ⟨i,j,ij⟩ := small.order.relation p pt
      obtain_dep ⟨q,qj,qf⟩ := (gm i j f (small.order.bound i j ⟨p,ij,pt⟩).2).mp ⟨p,ij,pf⟩
      exact kpair_unique_l M Z.1 qj ij ▸ qf
    · intro pf
      have pt := (small.map_domain p).mpr ⟨f,pf⟩
      obtain_dep ⟨i,j,ij⟩ := small.order.relation p pt
      obtain_dep ⟨q,qj,qf⟩ := (gm i j f (small.order.bound i j ⟨p,ij,pt⟩).2).mpr ⟨p,ij,pf⟩
      exact kpair_unique_l M Z.1 qj ij ▸ qf)
  have paired : Il_pair_rows_d I α Q G (U 2) (U 3) (U 4) (U 5) := by
    simpa only [eqQ,eqG] using pp
  obtain_dep ⟨β,T',Q₁,G₁,Q₂,G₂,A',F',d,Y,W,P',m,D,e,S,f,u,v,hβ,sm',lg',pair',cq,ord,qs,qt,
    gs,gt,as,fs,_marks,cut,sub,fb,fe,vals⟩ := il_pair_limit_insert_l Z hw hl small lg br paired cp
  let w : Fin 8 → M.Domain := fun i => [β,T',Q₁,G₁,Q₂,G₂,A',F'].get i
  obtain_dep ⟨r,code⟩ := rt_tuple_exists_l (ZF.modelsKP Z) w
  have inc : ∀ a : Fin 6, M.MemberSubset (U a) (w (Fin.natAdd 2 a)) := by
    have hq : M.MemberSubset (U 0) Q₁ := eqQ ▸ il_table_subset_l Z small.model_function.1 (fun i a ia => (qs i a).mpr (.inl ia))
    have hg : M.MemberSubset (U 1) G₁ := eqG ▸ il_arrow_table_subset_l Z small.order small.map_function small.map_domain (fun i j a ia => (gs i j a).mpr (.inl ia))
    have hQ : M.MemberSubset (U 2) Q₂ := il_table_subset_l Z lg.model_function.1 (fun i a ia => (qt i a).mpr (.inl ia))
    have hG : M.MemberSubset (U 3) G₂ := il_arrow_table_subset_l Z small.order lg.map_function lg.map_domain (fun i j a ia => (gt i j a).mpr (.inl ia))
    have hA : M.MemberSubset (U 4) A' := il_table_subset_l Z paired.marker.1 (fun i a ia => (as i a).mpr (.inl ia))
    have hF : M.MemberSubset (U 5) F' := il_table_subset_l Z paired.factor.1 (fun i a ia => (fs i a).mpr (.inl ia))
    exact Fin.cases hq (Fin.cases hg (Fin.cases hQ (Fin.cases hG (Fin.cases hA (Fin.cases hF (fun i => Fin.elim0 i))))))
  refine_pack ⟨r,w,code,hβ,⟨fun _ h => h,fun i j => ⟨fun h => ⟨h,(sm'.order.bound i j h).2⟩,And.left⟩,sm',lg',pair'⟩,
    ord,qs,⟨u,gs⟩,fun s v hs code a x hx => inc a x ((old s v hs code).1 a x hx),
    d,Y,W,P',m,D,e,S,f,(qt α d).mpr (.inr ⟨rfl,rfl⟩),(as α m).mpr (.inr ⟨rfl,rfl⟩),
    (fs α f).mpr (.inr ⟨rfl,rfl⟩),cq.model,sub,cut,fb,fe,?_,?_,?_⟩
  · intro i g hi
    refine ⟨fun ig => (gt i α g).mpr (.inr ⟨rfl,.inr ig⟩),fun ig => ?_⟩
    rcases (gt i α g).mp ig with ig | ⟨_, ⟨e,_⟩ | ig⟩
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) α (small.order.bound i α (lg.map_bound_l Z ig)).2).elim
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) α (e ▸ hi)).elim
    · exact ig
  · intro y hy
    obtain_dep ⟨i,g,x,ig,xy⟩ := cq.cover y hy
    exact_pack ⟨i,g,x,(cq.domain i).mpr ⟨g,ig⟩,(gt i α g).mpr (.inr ⟨rfl,.inr ig⟩),xy⟩
  · intro i a b k x y z w ia ib ik xy xz zw
    have hi := (cp.domain i).mpr ⟨a,ia⟩
    have ik₀ : Rd_entry_d i k (U 5) := ((fs i k).mp ik).elim id (fun h =>
      (KP.mem_irrefl_d (ZF.modelsKP Z) α (h.1 ▸ hi)).elim)
    exact (vals y w).mpr ⟨i,a,b,k,x,z,ia,ib,ik₀,xy,xz,zw⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryLimit
