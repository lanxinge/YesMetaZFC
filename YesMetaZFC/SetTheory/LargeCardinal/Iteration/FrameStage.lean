import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameUnion
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.Tactic.Witness.Let

/-! # 共尾有限框架中的首次出现阶段

阶段集合由原坐标公式分离，取内部最小阶段。零轮之外的首次出现必有真实前一阶段；
这只使用模型内部的ω良序，不假定该ω在外部标准或良基。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

theoremₛ It_frames_d.first_l (hZF : M.Models ZF) {n} {idx}
    {ω c D f e s₀ y} (h : It_frames_d hZF idx ω c D f)
    (v₀ : Fin (n+1) → M.Domain) (empty : ∀ x, ¬ M.mem x e)
    (first : Rd_entry_d e s₀ f) (code₀ : Rt_tuple_d v₀ s₀) (hy : M.mem y ω)
    (outside : ¬ M.mem y (v₀ (idx 6))) :
    ∃ i j s t, ∃ v w : Fin (n+1) → M.Domain, M.SuccessorOf j i ∧
      Rd_entry_d i s f ∧ Rt_tuple_d v s ∧ Rd_entry_d j t f ∧ Rt_tuple_d w t ∧
      ¬ M.mem y (v (idx 6)) ∧ M.mem y (w (idx 6)) := by
  classical
  have hw := (h.read_l hZF v₀ first code₀).tree.omega
  letₛ S := ⟪k ∈ ω |
    ∃ s m, rd_entry0_sat_l(k, s, f) ∧ rt_coord_sat_l[n, (idx 6)] (s, m) ∧ y ∈ m⟫ with ss
  have stages k : M.mem k S ↔ ∃ s m, Rd_entry_d k s f ∧ Rt_coord_d (idx 6) s m ∧ M.mem y m :=
    (ss k).trans (⟨And.right,fun ⟨s,m,hs,rest⟩ =>
      ⟨(h.function.bound_l hs).1,s,m,hs,rest⟩⟩)
  obtain_dep ⟨s₁,_,h₁⟩ := h.function.2.1 y hy
  obtain_dep ⟨v₁,p₁,frame⟩ := h.rows y s₁ h₁
  obtain_dep ⟨j,hj,least⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF)
    ⟨y,(stages y).mpr ⟨s₁,v₁ (idx 6),h₁,⟨v₁,p₁,rfl⟩,frame.span⟩⟩
  obtain_dep ⟨t,m,ht,coord,hym⟩ := (stages j).mp hj
  obtain_dep ⟨w,pt,_⟩ := h.rows j t ht
  have hyw : M.mem y (w (idx 6)) := (coord.read_l w pt).symm ▸ hym
  have nonempty : ∃ x, M.mem x j := by
    apply Classical.byContradiction
    intro no
    have eq := hZF.1.eq_of_same_members j e (fun x => iff_of_false (fun hx => no ⟨x,hx⟩) (empty x))
    subst j
    have eq := (fn0_function_l (ZF.modelsKP hZF) h.function).1.2 e t s₀ ht first
    subst t
    exact outside (congrFun (rt_tuple_inj_l pt code₀) (idx 6) ▸ hyw)
  obtain_dep ⟨i,hi,succ⟩ := hw.exists_predecessor_of_mem_of_nonempty hZF (h.function.bound_l ht).1 nonempty
  obtain_dep ⟨s,_,hs⟩ := h.function.2.1 i hi
  obtain_dep ⟨v,ps,_⟩ := h.rows i s hs
  exact_pack ⟨i,j,s,t,v,w,succ,hs,ps,ht,pt,fun hyv =>
    least i ((stages i).mpr ⟨s,v (idx 6),hs,⟨v,ps,rfl⟩,hyv⟩) succ.predecessor_mem,hyw⟩

/-- 首次出现落在两次后继之间。若不是第二个新节点，便是第一次附加的
节点；看它和父节点各自所在阶段的限制，就能读回并树中的直接前驱。 -/
theorem It_extension_d.odd_stage_l (hE : Extensional M)
    {α ξ k T Q G E β U Q₁ G₁ E₁ ζ l γ V Q₂ G₂ E₂ S L y : M.Domain}
    (first : It_extension_d α ξ k T Q G E β U Q₁ G₁ E₁)
    (second : It_extension_d β ζ l U Q₁ G₁ E₁ γ V Q₂ G₂ E₂)
    (order : It_order_d α T) (hk : M.mem k α)
    (old : ¬ M.mem y α) (new : M.mem y γ) (ne : y ≠ β)
    (prev : ∀ i, Rd_entry_d i k S ↔ Rd_entry_d i k T)
    (last : ∀ i, M.mem α γ → (Rd_entry_d i α S ↔ Rd_entry_d i α V))
    (maps : ∀ {p j}, Rd_entry_d p j G₂ → Rd_entry_d p j L) :
    y = α ∧ It_pred_d S k α ∧ ∀ {i j}, It_map_d G₁ i α j → It_map_d L i α j := by
  have eq : y = α := by
    rcases (second.1 y).mp new with hy | hy
    · exact ((first.1 y).mp hy).elim (fun h => (old h).elim) (hE.eq_of_same_members y α)
    · exact (ne (hE.eq_of_same_members y β hy)).elim
  subst y
  have hα := first.1.predecessor_mem
  refine ⟨rfl, ⟨hk, fun i => ?_⟩, ?_⟩
  · have absent : ¬ Rd_entry_d i α T := fun h => old (order.bound i α h).2
    rw [last i new, second.2.1, first.2.1, prev]
    simp only [ne, absent, false_and, or_false, false_or, true_and]
  · intro i j edge
    obtain_dep ⟨p, pair, entry⟩ := (second.2.2.2.1 i α j hα).mpr edge
    exact ⟨p, pair, maps entry⟩

/-- 一条共尾枝从 z 起的每个节点都有奇数档案，则这些档案本身共尾。 -/
theorem It_branch_d.cofinal_of_tail_l (hE : Extensional M) {ω T b D z : M.Domain}
    (ord : M.IsOrdinal ω) (branch : It_branch_d ω T b) (hz : M.mem z b)
    (node : Tg_odd_node_d D z) (later : ∀ y, M.mem y b → M.mem z y → Tg_odd_node_d D y) :
    Tg_odd_cofinal_d ω b D := by
  intro i hi
  obtain_dep ⟨y, hy, iy⟩ := branch.cofinal i hi
  rcases ord.wellOrder.linear.compare z (branch.subset z hz) y (branch.subset y hy) with eq | zy | yz
  · have eq := hE.eq_of_same_members z y eq
    exact ⟨y, hy, iy, eq ▸ node⟩
  · exact ⟨y, hy, iy, later y hy zy⟩
  · exact ⟨z, hz, Or.inr (iy.elim (fun eq => eq.symm ▸ yz)
      (fun lt => (ord.mem (branch.subset z hz)).transitive y yz i lt)), node⟩

/-- 与偶数枝分离一次即可。更晚的节点连同它的直接前驱都留在分离后的尾段。 -/
theorem It_branch_d.odd_segment_l (hE : Extensional M) {ω T b B D α : M.Domain}
    (order : It_order_d ω T) (branch : It_branch_d ω T b) (even : It_branch_d ω T B)
    (ne : b ≠ B) (ha : M.mem α ω) {P : M.Domain → Prop}
    (late : ∀ y, M.mem y ω → ¬ M.mem y α → ¬ M.mem y B → P y)
    (node : ∀ y, P y → Tg_odd_node_d D y) :
    Tg_odd_cofinal_d ω b D ∧ ∃ z, M.mem z b ∧ ¬ M.mem z B ∧ Tg_odd_node_d D z ∧
      ∀ y, M.mem y b → M.mem z y → P y ∧
        ∀ k, It_pred_d T k y → M.mem k b ∧ ¬ M.mem k B ∧ (z = k ∨ M.mem z k) := by
  obtain_dep ⟨z, hz, _, zn, out⟩ := branch.separate_l hE order even ne ha α ha
  have ord := order.ordinal
  have start := node z (late z (branch.subset z hz) out zn)
  have rest y (hy : M.mem y b) (zy : M.mem z y) : P y :=
    late y (branch.subset y hy) (fun h => out ((ord.mem ha).transitive y h z zy))
      (fun h => zn (even.down z y (branch.forward_l order hz hy (.inr zy)) h))
  refine ⟨branch.cofinal_of_tail_l hE ord hz start (fun y hy zy => node y (rest y hy zy)),
    z, hz, zn, start, fun y hy zy => ⟨rest y hy zy, ?_⟩⟩
  intro k pred
  have hyω := branch.subset y hy
  have zk : Rd_entry_d z k T := ((pred.2 z).mp (branch.forward_l order hz hy (.inr zy))).elim
    (fun eq => (ord.wellOrder.linear.irrefl y hyω (eq ▸ zy)).elim) id
  have ky := (pred.2 k).mpr (.inr (order.refl k (ord.transitive y hyω k pred.1)))
  exact ⟨branch.down k y ky hy, fun h => zn (even.down z k zk h), order.forward z k zk⟩

/-- 控制列的相邻项若相同，则内部 ω 上处处等于首项。
只对函数图中以首值为终点的那些下标作内部归纳。 -/
theorem it_constant_values_l (hKP : M.Models KP) {ω N F : M.Domain}
    (hw : M.IsOmega ω) (ff : Fn0_d ω N F)
    (step : ∀ i j x y, M.SuccessorOf j i → Rd_entry_d i x F → Rd_entry_d j y F → x = y) :
    ∃ z, M.mem z N ∧ ∀ i x, Rd_entry_d i x F → x = z := by
  obtain_dep ⟨e, he, heω⟩ := hw.1.1
  obtain_dep ⟨z, hz, first⟩ := ff.2.1 e heω
  have all : ∀ i, M.mem i ω → Rd_entry_d i z F := by
    apply hw.induction
    · obtainₛ A, ha := ⟪i ∈ ω | rd_entry0_sat_l(i, z, F)⟫
      exact ⟨A, ha⟩
    · intro i hi
      exact hKP.1.eq_of_same_members e i (fun t => iff_of_false (he t) (hi t)) ▸ first
    · intro i hi ih j succ
      obtain_dep ⟨j', succ', hj'⟩ := hw.1.2 i hi
      obtain_dep ⟨x, _, hx⟩ := ff.2.1 j (succ'.eq hKP.1 succ ▸ hj')
      exact (step i j z x succ ih hx).symm ▸ hx
  exact ⟨z, hz, fun i x hx => (fn0_function_l hKP ff).1.2 i x z hx (all i (ff.bound_l hx).1)⟩

end YesMetaZFC.SetTheory.LargeCardinal
