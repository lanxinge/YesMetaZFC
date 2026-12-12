import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCopySyntax

/-! # 单测度复制图的历史延长

把已有阶段的复制图当作一个实际函数列。添入新阶段后，旧方块由前缀保持，
到新阶段的方块由它的入腿给出。极限的入腿就是两列规范投影。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_lim_copy_d.append_l (k : M.Models KP)
    {α β L Q₀ G₀ K₀ Q G K J L₀' Q₀' G₀' K₀' L' Q' G' K' P₀ P e₀ e a b c X A R d Y B S f : M.Domain}
    (h : Dj_lim_copy_d k α Q₀ G₀ K₀ Q G K J)
    (s : Dj_lim_diagram_d (kp_pair_l k) α L Q₀ G₀ K₀) (t : Dj_lim_diagram_d (kp_pair_l k) α L Q G K)
    (s' : Dj_lim_diagram_d (kp_pair_l k) β L₀' Q₀' G₀' K₀') (t' : Dj_lim_diagram_d (kp_pair_l k) β L' Q' G' K')
    (hb : M.SuccessorOf β α) (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (g : Spred_s0map_d (kp_pair_l k) c R d S f sx.1 sy.1) (ab : Rd_entry_d a b f)
    (qs₀ : ∀ i x, Rd_entry_d i x Q₀' ↔ Rd_entry_d i x Q₀ ∨ i = α ∧ x = c)
    (qs : ∀ i x, Rd_entry_d i x Q' ↔ Rd_entry_d i x Q ∨ i = α ∧ x = d)
    (ks₀ : ∀ i x, Rd_entry_d i x K₀' ↔ Rd_entry_d i x K₀ ∨ i = α ∧ x = a)
    (ks : ∀ i x, Rd_entry_d i x K' ↔ Rd_entry_d i x K ∨ i = α ∧ x = b)
    (gs₀ : ∀ i j u, It_map_d G₀' i j u ↔ It_finish_d α G₀ P₀ e₀ i j u)
    (gs : ∀ i j u, It_map_d G' i j u ↔ It_finish_d α G P e i j u)
    (leg : ∀ i h₀ p q, Rd_entry_d i h₀ J → Rd_entry_d i p P₀ → Rd_entry_d i q P → Dj_copy_square_d h₀ p q f) :
    ∃ J', Dj_lim_copy_d k β Q₀' G₀' K₀' Q' G' K' J' ∧ Dj_restr_d J' α J ∧ Rd_entry_d α f J' := by
  let I := kp_pair_l k
  have no := KP.mem_irrefl_d k α
  obtain_dep ⟨J',seq,js⟩ := Structure.IsSequenceOfLength.exists_append (value := f) k I
    ⟨s.relation.order.ordinal,h.function,h.domain⟩ s'.relation.order.ordinal hb
  have old {F F' z i x : M.Domain} (sp : ∀ i x, Rd_entry_d i x F' ↔ Rd_entry_d i x F ∨ i = α ∧ x = z)
      (hi : M.mem i α) : Rd_entry_d i x F' ↔ Rd_entry_d i x F :=
    (sp i x).trans ⟨fun h => h.elim id (fun e => (no (e.1 ▸ hi)).elim), Or.inl⟩
  have last {F F' z x : M.Domain} (dom : M.IsDomainOf I α F)
      (sp : ∀ i x, Rd_entry_d i x F' ↔ Rd_entry_d i x F ∨ i = α ∧ x = z)
      (ix : Rd_entry_d α x F') : x = z := by
    exact ((sp α x).mp ix).elim (fun hx => (no ((dom α).mpr ⟨x,hx⟩)).elim) And.right
  have mapOld {G G' P e i j p : M.Domain} (sp : ∀ i j u, It_map_d G' i j u ↔ It_finish_d α G P e i j u)
      (hj : M.mem j α) (hp : It_map_d G' i j p) : It_map_d G i j p :=
    ((sp i j p).mp hp).elim id (fun e => (no (e.1 ▸ hj)).elim)
  have mapNew {G G' P e i p : M.Domain} (sp : ∀ i j u, It_map_d G' i j u ↔ It_finish_d α G P e i j u)
      (bound : It_map_d G i α p → M.mem α α) (hi : M.mem i α) (hp : It_map_d G' i α p) : Rd_entry_d i p P := by
    rcases (sp i α p).mp hp with old | ⟨_, ⟨eq,_⟩ | p⟩
    · exact (no (bound old)).elim
    · exact (no (eq ▸ hi)).elim
    · exact p
  refine ⟨J',⟨seq.2.1,seq.2.2,?_,?_,?_⟩,⟨h.function.1,?_⟩,(js α f).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro i h₀ c' X' A' R' d' Y' B' S' ih ic id' px py
    rcases (js i h₀).mp ih with ih | ⟨rfl,rfl⟩
    · have hi := (h.domain i).mpr ⟨h₀,ih⟩
      exact h.stages i h₀ c' X' A' R' d' Y' B' S' ih ((old qs₀ hi).mp ic) ((old qs hi).mp id') px py
    · obtain rfl := last s.relation.model_domain qs₀ ic
      obtain rfl := last t.relation.model_domain qs id'
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I sx.1 px.1
      obtain ⟨rfl,rfl⟩ := smdl_unique_l I sy.1 py.1
      exact g
  · intro i j h₀ h₁ p q ih jh pmap qmap
    rcases (js j h₁).mp jh with jh | ⟨hj,eq⟩
    · have hj := (h.domain j).mpr ⟨h₁,jh⟩
      have old₀ := mapOld gs₀ hj pmap
      have hi := (s.relation.order.bound i j (s.relation.map_bound_l old₀)).1
      exact h.square i j h₀ h₁ p q ((old js hi).mp ih) jh old₀ (mapOld gs hj qmap)
    · subst j h₁
      rcases (js i h₀).mp ih with ih | ⟨hi,eq⟩
      · have hi := (h.domain i).mpr ⟨h₀,ih⟩
        exact leg i h₀ p q ih
          (mapNew gs₀ (fun p => (s.relation.order.bound i α (s.relation.map_bound_l p)).2) hi pmap)
          (mapNew gs (fun q => (t.relation.order.bound i α (t.relation.map_bound_l q)).2) hi qmap)
      · subst i h₀
        intro x y z w xy xz yw
        exact (s'.relation.identity α p pmap x z xz) ▸ (t'.relation.identity α q qmap y w yw) ▸ xy
  · intro i h₀ a' b' ih ia ib
    rcases (js i h₀).mp ih with ih | ⟨rfl,rfl⟩
    · have hi := (h.domain i).mpr ⟨h₀,ih⟩
      exact h.critical i h₀ a' b' ih ((old ks₀ hi).mp ia) ((old ks hi).mp ib)
    · exact (last s.index_domain ks₀ ia).symm ▸ (last t.index_domain ks ib).symm ▸ ab
  · intro i h₀
    exact ⟨fun ih => ⟨(h.domain i).mpr ⟨h₀,ih⟩,(js i h₀).mpr (.inl ih)⟩,
      fun ⟨hi,ih⟩ => (old js hi).mp ih⟩

theorem dj_copy_order_l (k : M.Models KP) {α L₀ Q₀ G₀ K₀ L Q G K : M.Domain}
    (s : Dj_lim_diagram_d (kp_pair_l k) α L₀ Q₀ G₀ K₀)
    (t : Dj_lim_diagram_d (kp_pair_l k) α L Q G K) : L₀ = L :=
  Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := kp_pair_l k) k.1 s.relation.order.relation
    t.relation.order.relation fun _ _ => (dj_diagram_order_l k s).trans (dj_diagram_order_l k t).symm

/-- 在两条单点历史上，初始嵌入就是唯一的阶段复制。 -/
theorem dj_history_copy_root_l (Z : M.Models ZF) {z a X U c A R b Y V d B S f : M.Domain}
    (zero : ∀ i, ¬ M.mem i z) (s : Dj_stage_d a X U) (t : Dj_stage_d b Y V)
    (sx : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) X U c A R)
    (sy : Dj_stage_model_d (kp_pair_l (ZF.modelsKP Z)) Y V d B S)
    (g : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S f sx.2.1 sy.2.1) (ab : Rd_entry_d a b f) :
    let k := ZF.modelsKP Z
    ∃ β L Q₀ G₀ K₀ U₀ Q G K U' J, M.SuccessorOf β z ∧
      Dj_history_d k a X U β L Q₀ G₀ K₀ U₀ ∧ Dj_history_d k b Y V β L Q G K U' ∧
      Dj_lim_copy_d k β Q₀ G₀ K₀ Q G K J ∧ Rd_entry_d z f J := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨β₀,L₀,Q₀,G₀,K₀,U₀,hβ₀,p,sd⟩ := dj_history_root_l Z zero s
  obtain_dep ⟨β,L,Q,G,K,U',hβ,t,td⟩ := dj_history_root_l Z zero t
  have eq := Z.1.eq_of_same_members β₀ β fun i => (hβ₀ i).trans (hβ i).symm
  subst β₀
  obtain_dep ⟨E,fn,_⟩ := fn0_identity_l k z
  have fe := fn0_function_l k fn
  obtain_dep ⟨J,seq,js⟩ := Structure.IsSequenceOfLength.exists_append (value := f) k I
    ⟨Structure.IsOrdinal.of_no_members zero,fe.1,fe.2.1⟩ td.relation.order.ordinal hβ
  have tag {i j} (ij : Rd_entry_d i j J) : i = z ∧ j = f :=
    ((js i j).mp ij).elim (fun e => (zero i (fe.input_mem_of_pairMember e)).elim) id
  have read {a X U L Q G K V c A R e Y S : M.Domain}
      (h : Dj_history_d k a X U β L Q G K V) (m : Dj_stage_model_d I X U c A R)
      (ze : Rd_entry_d z e Q) (sy : Smdl_d I e Y S) : X = Y ∧ c = e ∧ R = S := by
    obtain_dep ⟨b,W,B,at',_,my⟩ := h.measured_l ze sy
    obtain ⟨_,rfl,rfl⟩ := h.root z b Y W e S zero at'
    obtain ⟨rfl,_,rfl⟩ := m.unique_l Z.1 my
    exact ⟨rfl,rfl,rfl⟩
  have index {a X U L Q G K V b : M.Domain} (h : Dj_history_d k a X U β L Q G K V)
      (zb : Rd_entry_d z b K) : b = a := by
    obtain_dep ⟨b',Y,W,e,S,at'⟩ := h.at_l hβ.predecessor_mem
    exact (h.index_function.2 z b b' zb at'.1).trans (h.root z b' Y W e S zero at').1
  refine ⟨β,L,Q₀,G₀,K₀,U₀,Q,G,K,U',J,hβ,dj_copy_order_l k sd td ▸ p,t,
    ⟨seq.2.1,seq.2.2,?_,?_,?_⟩,(js z f).mpr (.inr ⟨rfl,rfl⟩)⟩
  · intro i j c₀ X₀ A₀ R₀ c₁ X₁ A₁ R₁ ij ic id' s' t'
    obtain ⟨rfl,rfl⟩ := tag ij
    obtain ⟨rfl,rfl,rfl⟩ := read p sx ic s'.1
    obtain ⟨rfl,rfl,rfl⟩ := read t sy id' t'.1
    exact g
  · intro i j g₀ g₁ p₀ p₁ ig jg ip jp
    obtain ⟨iz,gf⟩ := tag ig
    subst i g₀
    obtain ⟨jz,hf⟩ := tag jg
    subst j g₁
    intro x y u v xy xu yv
    exact p.diagram.identity z p₀ ip x u xu ▸ t.diagram.identity z p₁ jp y v yv ▸ xy
  · intro i j a₀ b₀ ij ia ib
    obtain ⟨rfl,rfl⟩ := tag ij
    exact (index p ia).symm ▸ (index t ib).symm ▸ ab

/-- 后继的旧入腿先通过前驱阶段，再通过超幂；两个交换方块的复合给出新方块。 -/
theorem dj_history_copy_successor_l (Z : M.Models ZF)
    {a₀ X₀ W₀ b₀ Y₀ V₀ α L Q₀ G₀ K₀ U₀ Q G K U J ξ b Y V d S δ T N e : M.Domain}
    (s : Dj_history_d (ZF.modelsKP Z) a₀ X₀ W₀ α L Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) b₀ Y₀ V₀ α L Q G K U)
    (h : Dj_lim_copy_d (ZF.modelsKP Z) α Q₀ G₀ K₀ Q G K J)
    (pre : M.SuccessorOf α ξ) (ty : Dj_at_d Q K U ξ b Y V d S) (next : Dj_succ_d b Y V δ T N e) :
    let k := ZF.modelsKP Z
    ∃ β L' Q₀' G₀' K₀' U₀' Q' G' K' U' J' f, M.SuccessorOf β α ∧
      Dj_history_d k a₀ X₀ W₀ β L' Q₀' G₀' K₀' U₀' ∧ Dj_history_d k b₀ Y₀ V₀ β L' Q' G' K' U' ∧
      Dj_lim_copy_d k β Q₀' G₀' K₀' Q' G' K' J' ∧ Dj_restr_d J' α J ∧ Rd_entry_d α f J' ∧
      ∃ h₀, Rd_entry_d ξ h₀ J ∧ Dj_copy_step_d Q₀' K₀' U₀' Q' K' U' ξ α h₀ f := by
  let k := ZF.modelsKP Z
  have sd := s.elementary_l Z
  have td := t.elementary_l Z
  obtain_dep ⟨a,X,W,c,R,sx⟩ := s.at_l pre.predecessor_mem
  obtain_dep ⟨st,A,ms⟩ := s.stages ξ a X W c R sx
  obtain_dep ⟨tt,B,mt⟩ := t.stages ξ b Y V d S ty
  obtain_dep ⟨h₀,hξ⟩ := (h.domain ξ).mp pre.predecessor_mem
  have g := h.stages ξ h₀ c X A R d Y B S hξ sx.2.2.1 ty.2.2.1 ms.2 mt.2
  obtain_dep ⟨a',X',W',e₀,c₁,R₁,d₁,S₁,f,next₀,_,src,dst,cf,crit,tip,code⟩ :=
    st.copy_successor_l Z tt next ms mt g (h.critical ξ h₀ a b hξ sx.1 ty.1)
  obtain_dep ⟨β₀,l₀,q₀,g₀,k₀,P₀,c₁',R₁',j₀,hβ₀,s',st',src',last₀,qs₀,ks₀,gs₀⟩ :=
    dj_diagram_successor_l Z sd pre sx.1 sx.2.2.1 ms st next₀
  obtain_dep ⟨β,l,q,g',k',P,d₁',S₁',j,hβ,t',tt',dst',last,qs,ks,gs⟩ :=
    dj_diagram_successor_l Z td pre ty.1 ty.2.2.1 mt tt next
  have eq := Z.1.eq_of_same_members β₀ β fun i => (hβ₀ i).trans (hβ i).symm
  subst β₀
  obtain ⟨rfl,_,rfl⟩ := src.unique_l Z.1 src'
  obtain ⟨rfl,_,rfl⟩ := dst.unique_l Z.1 dst'
  obtain_dep ⟨u₀,H₀⟩ := dj_history_append_l Z s hβ s' st' src' qs₀ ks₀ gs₀
    (.inl ⟨ξ,a,X,W,c,R,e₀,pre,sx,next₀,last₀⟩)
  obtain_dep ⟨u,H⟩ := dj_history_append_l Z t hβ t' tt' dst' qs ks gs
    (.inl ⟨ξ,b,Y,V,d,S,e,pre,ty,next,last⟩)
  have leg i j p q (ij : Rd_entry_d i j J) (ip : Rd_entry_d i p P₀) (iq : Rd_entry_d i q P) :
      Dj_copy_square_d j p q f := by
    have hi := (h.domain i).mpr ⟨j,ij⟩
    have le := (dj_diagram_order_l k sd).mpr ⟨hi,pre.predecessor_mem,
      ((pre i).mp hi).elim Or.inr (fun same => .inl (Z.1.eq_of_same_members i ξ same))⟩
    obtain_dep ⟨p₀,ip₀⟩ := sd.relation.map_l le
    obtain_dep ⟨q₀,iq₀⟩ := td.relation.map_l le
    have comp₀ := s'.relation.comp_graph_l ((gs₀ i ξ p₀).mpr (.inl ip₀))
      ((gs₀ ξ α e₀).mpr (.inr ⟨rfl,.inr last₀⟩)) ((gs₀ i α p).mpr (.inr ⟨rfl,.inr ip⟩))
    have comp := t'.relation.comp_graph_l ((gs i ξ q₀).mpr (.inl iq₀))
      ((gs ξ α e).mpr (.inr ⟨rfl,.inr last⟩)) ((gs i α q).mpr (.inr ⟨rfl,.inr iq⟩))
    intro x y z w xy xz yw
    obtain_dep ⟨u,xu,uz⟩ := (comp₀.2 x z).mp xz
    obtain_dep ⟨v,yv,vw⟩ := (comp.2 y w).mp yw
    exact tip u v z w (h.square i ξ j h₀ p₀ q₀ ij hξ ip₀ iq₀ x y u v xy xu yv) uz vw
  obtain_dep ⟨J',copy,restr,entry⟩ := h.append_l k sd td s' t' hβ src.2 dst.2 cf crit qs₀ qs ks₀ ks gs₀ gs leg
  have sub : M.MemberSubset α β := fun i hi => (hβ i).mpr (.inl hi)
  have p₀ := H₀.compare_prefix_l Z s sub
  have p := H.compare_prefix_l Z t sub
  have step : Dj_copy_step_d q₀ k₀ u₀ q k' u ξ α h₀ f :=
    ⟨a,X,W,c,R,b,Y,V,d,S,X',T,(p₀.at_iff_l pre.predecessor_mem).mp sx,(p.at_iff_l pre.predecessor_mem).mp ty,
      ⟨c₁,R₁,(qs₀ α c₁).mpr (.inr ⟨rfl,rfl⟩),(smdl0_iff_l k).mpr src.2.1⟩,
      ⟨d₁,S₁,(qs α d₁).mpr (.inr ⟨rfl,rfl⟩),(smdl0_iff_l k).mpr dst.2.1⟩,code⟩
  exact ⟨β,l,q₀,g₀,k₀,u₀,q,g',k',u,J',f,hβ,dj_copy_order_l k s' t' ▸ H₀,H,copy,restr,entry,h₀,hξ,step⟩

/-- 把复制得出的极限与规范投影写回两条历史，并实际延长复制图的函数列。 -/
theorem dj_history_copy_limit_l (Z : M.Models ZF)
    {d₀ A₀ B₀ d A B α L Q₀ G₀ K₀ U₀ Q G K U J b Y V P : M.Domain}
    (s : Dj_history_d (ZF.modelsKP Z) d₀ A₀ B₀ α L Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) d A B α L Q G K U)
    (h : Dj_lim_copy_d (ZF.modelsKP Z) α Q₀ G₀ K₀ Q G K J)
    (lim : M.IsLimitOrdinal α) (next : Dj_limit_succ_d α L Q G K b Y V P) :
    let k := ZF.modelsKP Z
    ∃ β L' Q₀' G₀' K₀' U₀' Q' G' K' U' J' P₀ f, M.SuccessorOf β α ∧
      Dj_history_d k d₀ A₀ B₀ β L' Q₀' G₀' K₀' U₀' ∧ Dj_history_d k d A B β L' Q' G' K' U' ∧
      Dj_lim_copy_d k β Q₀' G₀' K₀' Q' G' K' J' ∧ Dj_restr_d J' α J ∧
      Rd_entry_d α f J' ∧ Dj_lim_copy_map_d P₀ J P f ∧ Dj_copy_limit_d α G₀' G' J' f := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have sd := s.elementary_l Z
  have td := t.elementary_l Z
  obtain_dep ⟨b₀,Y₀,V₀,P₀,c₀,R₀,c,R,f,next₀,_,sx,sy,cf,crit,code⟩ := dj_limit_copy_l Z sd td h next
  obtain_dep ⟨β₀,l₀,q₀,g₀,k₀,c₀',R₀',e₀,hβ₀,s',s₀,src,qs₀,ks₀,gs₀⟩ := dj_diagram_limit_l Z sd lim next₀
  obtain_dep ⟨β,l,q,g,k',c',R',e,hβ,t',t₀,dst,qs,ks,gs⟩ := dj_diagram_limit_l Z td lim next
  have eq := Z.1.eq_of_same_members β₀ β fun i => (hβ₀ i).trans (hβ i).symm
  subst β₀
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sx src.2
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 sy dst.2
  obtain_dep ⟨u₀,H₀⟩ := dj_history_append_l Z s hβ s' s₀ src qs₀ ks₀ gs₀ (.inr ⟨lim,next₀⟩)
  obtain_dep ⟨u,H⟩ := dj_history_append_l Z t hβ t' t₀ dst qs ks gs (.inr ⟨lim,next⟩)
  have leg i h₀ p q (ih : Rd_entry_d i h₀ J) (ip : Rd_entry_d i p P₀) (iq : Rd_entry_d i q P) :
      Dj_copy_square_d h₀ p q f := fun a b x y ab ax by' => (code.2 x y).mpr ⟨i,h₀,p,q,a,b,ih,ip,iq,ab,ax,by'⟩
  obtain_dep ⟨J',copy,restr,entry⟩ := h.append_l k sd td s' t' hβ sx sy cf crit qs₀ qs ks₀ ks gs₀ gs leg
  have legs {Q G K G' e b Y V P : M.Domain} (old : Dj_lim_diagram_d I α L Q G K)
      (add : ∀ i j f, It_map_d G' i j f ↔ It_finish_d α G P e i j f)
      (out : Dj_limit_succ_d α L Q G K b Y V P) : Dj_copy_legs_d α G' P := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,proj,_,_⟩ := out
    refine ⟨proj.1,fun i f => ⟨fun fi => ⟨(proj.2.2.1 i).mpr ⟨f,fi⟩,(add i α f).mpr (.inr ⟨rfl,.inr fi⟩)⟩,?_⟩⟩
    rintro ⟨hi,fi⟩
    rcases (add i α f).mp fi with prior | ⟨_,⟨eq,_⟩ | ip⟩
    · exact (KP.mem_irrefl_d k α (old.relation.order.bound i α (old.relation.map_bound_l prior)).2).elim
    · exact (KP.mem_irrefl_d k α (eq ▸ hi)).elim
    · exact ip
  exact ⟨β,l,q₀,g₀,k₀,u₀,q,g,k',u,J',P₀,f,hβ,dj_copy_order_l k s' t' ▸ H₀,H,copy,restr,entry,
    code,J,P₀,P,restr,legs sd gs₀ next₀,legs td gs next,code⟩

/-- 复制覆盖整个前缀时，目标历史越过该点就排除了源历史在该点的停机。 -/
theorem Dj_history_d.copy_no_stop_l (Z : M.Models ZF)
    {d₀ X₀ V₀ d X V α L Q₀ G₀ K₀ U₀ Q G K U J β l q g Kt u : M.Domain}
    (s : Dj_history_d (ZF.modelsKP Z) d₀ X₀ V₀ α L Q₀ G₀ K₀ U₀)
    (t : Dj_history_d (ZF.modelsKP Z) d X V α L Q G K U)
    (h : Dj_lim_copy_d (ZF.modelsKP Z) α Q₀ G₀ K₀ Q G K J)
    (hb : M.mem α β) (long : Dj_history_d (ZF.modelsKP Z) d X V β l q g Kt u) :
    ¬ Dj_history_stop_d α L Q₀ G₀ K₀ U₀ := by
  let k := ZF.modelsKP Z
  intro stop
  have failure := stop
  have pref := long.compare_prefix_l Z t (long.diagram.order.ordinal.transitive α hb)
  obtain_dep ⟨b,Y,W,e,S,tip⟩ := long.at_l hb
  rcases stop with ⟨i,_,_,_,_,_,pre,_,_⟩ | ⟨lim,_⟩
  · obtain_dep ⟨a,T,N,c,R,st⟩ := t.at_l pre.predecessor_mem
    have hit : Dj_at_d q Kt u i a T N c R :=
      ⟨((pref.2.2.2.2.1.2 i a).mp st.1).2,((pref.2.2.2.2.2.2 i N).mp st.2.1).2,
        ((pref.2.2.1.2 i c).mp st.2.2.1).2,st.2.2.2⟩
    obtain_dep ⟨_,_,next⟩ := long.successor i α a T N c R b Y W e S pre hit tip
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,hβ,s',_⟩ := dj_history_copy_successor_l Z s t h pre st next
    balance [s.stop_l, hβ.predecessor_mem]
  · obtain_dep ⟨l',q',g',a',u',P,pr,next,_⟩ := long.limit α b Y W e S lim tip
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := pref.unique_l k pr
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,hβ,s',_⟩ := dj_history_copy_limit_l Z s t h lim next
    balance [s.stop_l, hβ.predecessor_mem]

end YesMetaZFC.SetTheory.InnerModel
