import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryUnion
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimitInsert

/-! # 从实际前缀集生成给定极限处的下一份历史记录 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨U,sm,lg,pp,_,old⟩ := il_frames_union_l Z small.order h
  have qm i a (hi : M.mem i α) : Rd_entry_d i a (U 0) ↔ Rd_entry_d i a Q := by
    obtain ⟨r,v,hr,code,iv⟩ := h.cofinal i hi
    exact (((old r v hr code).2.1 i a iv).1.trans (((input r v hr code).1 i a).trans (and_iff_right iv)))
  have eqQ : U 0 = Q := sm.model_function.1.eq_of_pairMember_iff Z.1 small.model_function.1 (fun i a =>
    ⟨fun a => (qm i _ ((sm.model_domain i).mpr ⟨_,a⟩)).mp a,
      fun a => (qm i _ ((small.model_domain i).mpr ⟨_,a⟩)).mpr a⟩)
  have gm i j a (hj : M.mem j α) : It_map_d (U 1) i j a ↔ It_map_d G i j a := by
    obtain ⟨r,v,hr,code,jv⟩ := h.cofinal j hj
    exact (((old r v hr code).2.2 i j a jv).1.trans (((input r v hr code).2 i j a).trans (and_iff_right jv)))
  have eqG : U 1 = G := sm.map_function.1.eq_of_pairMember_iff Z.1 small.map_function.1 (fun p f => by
    constructor
    · intro pf
      have pt := (sm.map_domain p).mpr ⟨f,pf⟩
      obtain ⟨i,j,ij⟩ := small.order.relation p pt
      obtain ⟨q,qj,qf⟩ := (gm i j f (small.order.bound i j ⟨p,ij,pt⟩).2).mp ⟨p,ij,pf⟩
      exact kpair_unique_l M Z.1 qj ij ▸ qf
    · intro pf
      have pt := (small.map_domain p).mpr ⟨f,pf⟩
      obtain ⟨i,j,ij⟩ := small.order.relation p pt
      obtain ⟨q,qj,qf⟩ := (gm i j f (small.order.bound i j ⟨p,ij,pt⟩).2).mpr ⟨p,ij,pf⟩
      exact kpair_unique_l M Z.1 qj ij ▸ qf)
  have paired : Il_pair_rows_d I α Q G (U 2) (U 3) (U 4) (U 5) := by
    simpa only [eqQ,eqG] using pp
  obtain ⟨β,T',Q₁,G₁,Q₂,G₂,A',F',d,Y,W,P',m,D,e,S,f,u,v,hβ,sm',lg',pair',cq,ord,qs,qt,
    gs,gt,as,fs,_marks,cut,sub,fb,fe,vals⟩ := il_pair_limit_insert_l Z hw hl small lg br paired cp
  let w : Fin 8 → M.Domain := fun i => [β,T',Q₁,G₁,Q₂,G₂,A',F'].get i
  obtain ⟨r,code⟩ := rt_tuple_exists_l (ZF.modelsKP Z) w
  have inc : ∀ a : Fin 6, M.MemberSubset (U a) (w (Fin.natAdd 2 a)) := by
    have hq : M.MemberSubset (U 0) Q₁ := eqQ ▸ il_table_subset_l Z small.model_function.1 (fun i a ia => (qs i a).mpr (.inl ia))
    have hg : M.MemberSubset (U 1) G₁ := eqG ▸ il_arrow_table_subset_l Z small.order small.map_function small.map_domain (fun i j a ia => (gs i j a).mpr (.inl ia))
    have hQ : M.MemberSubset (U 2) Q₂ := il_table_subset_l Z lg.model_function.1 (fun i a ia => (qt i a).mpr (.inl ia))
    have hG : M.MemberSubset (U 3) G₂ := il_arrow_table_subset_l Z small.order lg.map_function lg.map_domain (fun i j a ia => (gt i j a).mpr (.inl ia))
    have hA : M.MemberSubset (U 4) A' := il_table_subset_l Z paired.marker.1 (fun i a ia => (as i a).mpr (.inl ia))
    have hF : M.MemberSubset (U 5) F' := il_table_subset_l Z paired.factor.1 (fun i a ia => (fs i a).mpr (.inl ia))
    exact Fin.cases hq (Fin.cases hg (Fin.cases hQ (Fin.cases hG (Fin.cases hA (Fin.cases hF (fun i => Fin.elim0 i))))))
  refine ⟨r,w,code,hβ,⟨fun _ h => h,fun i j => ⟨fun h => ⟨h,(sm'.order.bound i j h).2⟩,And.left⟩,sm',lg',pair'⟩,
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
    obtain ⟨i,g,x,ig,xy⟩ := cq.cover y hy
    exact ⟨i,g,x,(cq.domain i).mpr ⟨g,ig⟩,(gt i α g).mpr (.inr ⟨rfl,.inr ig⟩),xy⟩
  · intro i a b k x y z w ia ib ik xy xz zw
    have hi := (cp.domain i).mpr ⟨a,ia⟩
    have ik₀ : Rd_entry_d i k (U 5) := ((fs i k).mp ik).elim id (fun h =>
      (KP.mem_irrefl_d (ZF.modelsKP Z) α (h.1 ▸ hi)).elim)
    exact (vals y w).mpr ⟨i,a,b,k,x,z,ia,ib,ik₀,xy,xz,zw⟩

end YesMetaZFC.SetTheory.Pmax
