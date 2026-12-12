import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopy
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopyUnion

/-! # 任意序数长度的单测度复制

在两条实际历史上构造同长的复制列。后继用规范超幂或直极限，极限长度
由替代收集；对象语言中的最短缺失长度法把这些步骤接成一条内部递归。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private theorem dj_copy_record_empty_l (k : M.Models KP) {z Q₀ G₀ K₀ U₀ Q G K U init : M.Domain}
    (zero : ∀ i, ¬ M.mem i z) : Dj_copy_record_d k z Q₀ G₀ K₀ U₀ Q G K U init z := by
  let I := kp_pair_l k
  have no {i f} : ¬ Rd_entry_d i f z := fun ⟨p,_,hp⟩ => zero p hp
  have fn : M.IsSetFunction I z := ⟨fun p hp => (zero p hp).elim,fun _ _ _ h _ => (no h).elim⟩
  have dom : M.IsDomainOf I z z := fun i => ⟨fun hi => (zero i hi).elim,fun ⟨_,h⟩ => (no h).elim⟩
  exact ⟨⟨fn,dom,fun _ _ _ _ _ _ _ _ _ _ h => (no h).elim,fun _ _ _ _ _ _ h => (no h).elim,
    fun _ _ _ _ h => (no h).elim⟩,fun _ _ h => (no h).elim,fun _ _ _ _ h => (no h).elim,fun _ _ h => (no h).elim⟩

private theorem dj_copy_record_root_l (k : M.Models KP) {z β Q₀ G₀ K₀ U₀ Q G K U J init : M.Domain}
    (zero : ∀ i, ¬ M.mem i z) (hβ : M.SuccessorOf β z)
    (h : Dj_copy_check_d k β Q₀ G₀ K₀ Q G K J) (hf : Rd_entry_d z init J) :
    Dj_copy_record_d k β Q₀ G₀ K₀ U₀ Q G K U init J := by
  have root {i f} (if' : Rd_entry_d i f J) : i = z :=
    ((hβ i).mp ((h.2.1 i).mpr ⟨f,if'⟩)).elim (fun hi => (zero i hi).elim) (k.1.eq_of_same_members i z)
  exact ⟨h,fun _ f if' _ => h.1.2 z f init (root if' ▸ if') hf,
    fun i j _ _ _ jg pre => (zero i (root jg ▸ pre.predecessor_mem)).elim,
    fun i f if' lim => (lim.2.1.elim fun x hx => zero x (root if' ▸ hx)).elim⟩

/-- 使用新末阶段的代表方程，保留前缀中的全部递归方程。 -/
private theorem dj_copy_record_append_l (k : M.Models KP)
    {α β Q₀ G₀ K₀ U₀ Q G K U init J J' f : M.Domain}
    (oa : M.IsOrdinal α) (hβ : M.SuccessorOf β α)
    (r : Dj_copy_record_d k α Q₀ G₀ K₀ U₀ Q G K U init J)
    (h : Dj_copy_check_d k β Q₀ G₀ K₀ Q G K J') (p : Dj_restr_d J' α J) (tip : Rd_entry_d α f J')
    (next : (∃ i e, M.SuccessorOf α i ∧ Rd_entry_d i e J ∧ Dj_copy_step_d Q₀ K₀ U₀ Q K U i α e f) ∨
      (M.IsLimitOrdinal α ∧ Dj_copy_limit_d α G₀ G J' f)) :
    Dj_copy_record_d k β Q₀ G₀ K₀ U₀ Q G K U init J' := by
  have bound {i g} (ig : Rd_entry_d i g J') : M.mem i α ∨ i = α :=
    ((hβ i).mp ((h.2.1 i).mpr ⟨g,ig⟩)).imp_right (k.1.eq_of_same_members i α)
  have old {i g} (hi : M.mem i α) (ig : Rd_entry_d i g J') : Rd_entry_d i g J := (p.2 i g).mpr ⟨hi,ig⟩
  refine ⟨h,?_,?_,?_⟩
  · intro i g ig empty
    rcases bound ig with hi | rfl
    · exact r.2.1 i g (old hi ig) empty
    · rcases next with ⟨j,_,pre,_,_⟩ | ⟨lim,_⟩
      · exact (empty j pre.predecessor_mem).elim
      · exact (lim.2.1.elim fun x hx => empty x hx).elim
  · intro i j e g ie jg pre
    rcases bound jg with hj | eq
    · exact r.2.2.1 i j e g (old (oa.transitive j hj i pre.predecessor_mem) ie) (old hj jg) pre
    · subst j
      rcases next with ⟨ξ,e₀,pre₀,ie₀,hs⟩ | ⟨lim,_⟩
      · have eq := pre.predecessor_eq k.1 (oa.mem pre.predecessor_mem) pre₀
        subst ξ
        exact (h.1.2 α f g tip jg) ▸ (r.1.1.2 i e₀ e ie₀ (old pre.predecessor_mem ie)) ▸ hs
      · exact (it_successor_not_limit_l k.1 (oa.mem pre.predecessor_mem) pre lim).elim
  · intro i g ig lim
    rcases bound ig with hi | eq
    · obtain_dep ⟨C,P₀,P,hC,hs,ht,copy⟩ := r.2.2.2 i g (old hi ig) lim
      exact ⟨C,P₀,P,⟨hC.1,fun x e => (hC.2 x e).trans (and_congr_right fun hx =>
        (p.2 x e).trans (and_iff_right (oa.transitive i hi x hx)))⟩,hs,ht,copy⟩
    · subst i
      rcases next with ⟨ξ,_,pre,_,_⟩ | ⟨_,copy⟩
      · exact (it_successor_not_limit_l k.1 (oa.mem pre.predecessor_mem) pre lim).elim
      · exact h.1.2 α f g tip ig ▸ copy

/-- 两条已完成的历史在一个新阶段提供可追加的规范复制值。 -/
private theorem dj_copy_record_successor_l (Z : M.Models ZF)
    {a X W c A R b Y V d B S α L Q₀ G₀ K₀ U₀ Q G K U init γ β J : M.Domain}
    (s : Dj_history_d (ZF.modelsKP Z) a X W α L Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) b Y V α L Q G K U)
    (sx : Dj_stage_d a X W) (sy : Dj_stage_d b Y V)
    (mx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X W c A R)
    (my : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y V d B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S init mx.2.1 my.2.1) (ab : Rd_entry_d a b init)
    (og : M.IsOrdinal γ) (hβ : M.SuccessorOf β γ) (sub : M.MemberSubset β α)
    (old : Dj_copy_record_d (ZF.modelsKP Z) γ Q₀ G₀ K₀ U₀ Q G K U init J) :
    ∃ J', Dj_copy_record_d (ZF.modelsKP Z) β Q₀ G₀ K₀ U₀ Q G K U init J' := by
  let k := ZF.modelsKP Z
  have ogα := sub γ hβ.predecessor_mem
  have ob : M.IsOrdinal β := by
    obtain_dep ⟨_,o,succ⟩ := KP.ordinal_successor_l k og
    exact succ.eq Z.1 hβ ▸ o
  have subγ : M.MemberSubset γ α := fun i hi => sub i ((hβ i).mpr (.inl hi))
  obtain_dep ⟨l₀,q₀,g₀,k₀,u₀,p₀⟩ := dj_prefix_exists_l Z γ L Q₀ G₀ K₀ U₀
  obtain_dep ⟨l,q,g,k',u,p⟩ := dj_prefix_exists_l Z γ L Q G K U
  have sγ := s.prefix_l og subγ p₀
  have tγ := t.prefix_l og subγ p
  have order := dj_copy_order_l k (sγ.elementary_l Z) (tγ.elementary_l Z)
  subst l₀
  have old' := (dj_copy_record_prefix_iff_l k og p₀ p s.diagram.map_domain t.diagram.map_domain).mpr old
  have check := (dj_copy_check_iff_l Z sγ tγ).mp old'.1
  have lift {l' q₀' g₀' k₀' u₀' q' g' a' u' J'}
      (s' : Dj_history_d k a X W β l' q₀' g₀' k₀' u₀') (t' : Dj_history_d k b Y V β l' q' g' a' u')
      (h : Dj_copy_record_d k β q₀' g₀' k₀' u₀' q' g' a' u' init J') :
      ∃ J', Dj_copy_record_d k β Q₀ G₀ K₀ U₀ Q G K U init J' :=
    ⟨J',(dj_copy_record_prefix_iff_l k ob (s.compare_prefix_l Z s' sub) (t.compare_prefix_l Z t' sub)
      s.diagram.map_domain t.diagram.map_domain).mp h⟩
  have write {l' q₀' g₀' k₀' u₀' q' g' a' u' J' h}
      (s' : Dj_history_d k a X W β l' q₀' g₀' k₀' u₀') (t' : Dj_history_d k b Y V β l' q' g' a' u')
      (copy : Dj_lim_copy_d k β q₀' g₀' k₀' q' g' a' J') (pJ : Dj_restr_d J' γ J) (tip : Rd_entry_d γ h J')
      (rule : (∃ i e, M.SuccessorOf γ i ∧ Rd_entry_d i e J ∧ Dj_copy_step_d q₀' k₀' u₀' q' a' u' i γ e h) ∨
        (M.IsLimitOrdinal γ ∧ Dj_copy_limit_d γ g₀' g' J' h)) :
      ∃ J', Dj_copy_record_d k β Q₀ G₀ K₀ U₀ Q G K U init J' := by
    have le : M.MemberSubset γ β := fun i hi => (hβ i).mpr (.inl hi)
    have before := (dj_copy_record_prefix_iff_l k og (s'.compare_prefix_l Z sγ le) (t'.compare_prefix_l Z tγ le)
      s'.diagram.map_domain t'.diagram.map_domain).mp old'
    exact lift s' t' (dj_copy_record_append_l k og hβ before ((dj_copy_check_iff_l Z s' t').mpr copy) pJ tip rule)
  obtain_dep ⟨δ,T,N,e,S',tip⟩ := t.at_l ogα
  rcases og.classify Z.1 with zero | ⟨i,_,pre⟩ | lim
  · obtain_dep ⟨β',l',q₀',g₀',k₀',u₀',q',g',a',u',J',hβ',s',t',copy,entry⟩ :=
      dj_history_copy_root_l Z zero sx sy mx my f ab
    have eq := hβ'.eq Z.1 hβ
    subst β'
    exact lift s' t' (dj_copy_record_root_l k zero hβ ((dj_copy_check_iff_l Z s' t').mpr copy) entry)
  · obtain_dep ⟨b,Y,V,d,S,at'⟩ := tγ.at_l pre.predecessor_mem
    obtain_dep ⟨_,_,next⟩ := t.successor i γ b Y V d S δ T N e S' pre ((p.at_iff_l pre.predecessor_mem).mp at') tip
    obtain_dep ⟨β',l',q₀',g₀',k₀',u₀',q',g',a',u',J',h,hβ',s',t',copy,pJ,eh,v,iv,code⟩ :=
      dj_history_copy_successor_l Z sγ tγ check pre at' next
    have eq := hβ'.eq Z.1 hβ
    subst β'
    exact write s' t' copy pJ eh (.inl ⟨i,v,pre,iv,code⟩)
  · obtain_dep ⟨l',q',g',a',u',P,p',next,_⟩ := t.limit γ δ T N e S' lim tip
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := p.unique_l k p'
    obtain_dep ⟨β',l',q₀',g₀',k₀',u₀',q',g',a',u',J',_,h,hβ',s',t',copy,pJ,eh,_,code⟩ :=
      dj_history_copy_limit_l Z sγ tγ check lim next
    have eq := hβ'.eq Z.1 hβ
    subst β'
    exact write s' t' copy pJ eh (.inr ⟨lim,code⟩)

variable (k : M.Models KP) in
private set_predicate Dj_copy_exists_d / dj_copy_exists_m (β Q₀ G₀ K₀ U₀ Q G K U init) in M using k :=
  ⟪∃ J, Dj_copy_record_d(β,Q₀,G₀,K₀,U₀,Q,G,K,U,init,J)⟫

/-- 给定初始复制图，任意两条同长的实际单测度历史都有同长的内部复制列。 -/
theorem dj_copy_record_exists_l (Z : M.Models ZF)
    {a X W c A R b Y V d B S α L Q₀ G₀ K₀ U₀ Q G K U init : M.Domain}
    (s : Dj_history_d (ZF.modelsKP Z) a X W α L Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) b Y V α L Q G K U)
    (sx : Dj_stage_d a X W) (sy : Dj_stage_d b Y V)
    (mx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X W c A R)
    (my : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y V d B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S init mx.2.1 my.2.1) (ab : Rd_entry_d a b init) :
    ∃ J, Dj_copy_record_d (ZF.modelsKP Z) α Q₀ G₀ K₀ U₀ Q G K U init J := by
  let k := ZF.modelsKP Z
  let H β := ∃ J, Dj_copy_record_d k β Q₀ G₀ K₀ U₀ Q G K U init J
  have oa := s.diagram.order.ordinal
  apply Classical.byContradiction
  intro missing
  obtain_dep ⟨α',oa',hα⟩ := KP.ordinal_successor_l k oa
  let ρ : Env M 9 := ⟨fun i => [Q₀,G₀,K₀,U₀,Q,G,K,U,init].get i,fun _ => α⟩
  let φ : UnarySchema 9 := {code := closedₛ (dj_copy_exists_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9))}
  have sat β : φ.denote ρ β ↔ H β := by
    simp only [φ,schema_read,dj_copy_exists_sat_l k]; rfl
  obtain_dep ⟨F,hF⟩ := ZF.separation_exists_d Z φ.neg ρ α'
  have bad β : M.mem β F ↔ M.mem β α' ∧ ¬ H β := by rw [hF,UnarySchema.denote_neg,sat]
  obtain_dep ⟨β,hβ,first⟩ := KP.mem_minimal_exists_d k ⟨α,(bad α).mpr ⟨hα.predecessor_mem,missing⟩⟩
  obtain ⟨hβα',none⟩ := (bad β).mp hβ
  have old γ (hg : M.mem γ β) : H γ := Classical.byContradiction fun fail =>
    first γ ((bad γ).mpr ⟨oa'.transitive β hβα' γ hg,fail⟩) hg
  have sub : M.MemberSubset β α := ((hα β).mp hβα').elim (oa.transitive β) fun eq i => (eq i).mp
  apply none
  rcases (oa'.mem hβα').classify Z.1 with zero | ⟨γ,og,pre⟩ | lim
  · exact ⟨β,dj_copy_record_empty_l k zero⟩
  · obtain_dep ⟨J,r⟩ := old γ pre.predecessor_mem
    balance [dj_copy_record_successor_l]
  · exact dj_copy_record_union_l Z s t lim old

end YesMetaZFC.SetTheory.InnerModel
