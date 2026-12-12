import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKey
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryTail
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureStrictComparison

/-! # 正则比较数据沿同步迭代保持

较早的两个比较层是同一闭无界滤子上的 Jensen 层。严格初段用有界复制保持
高度差；高度相同则两个尾段从同一鼠模型出发，规范历史的唯一性给出共同箭头。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (e : Extensional M) in
set_predicate Dj_key_lt_d / dj_key_lt_m (a ρ p b σ q) in M using e :=
  ⟪a ∈ b ∨ esp_eq(a,b) ∧ (ρ ∈ σ ∨ esp_eq(ρ,σ) ∧ Op_lt_d(p,q))⟫

/-- 早期比较数据可从任意包含该阶段的实际历史精确读回。 -/
theorem Dj_key_d.read_in_l (Z : M.Models ZF) {ω ℓ F D X U a ρ r α L Q G K V : M.Domain}
    (x : Dj_key_d (ZF.modelsKP Z) ω ℓ F D X U a ρ r)
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (hℓ : M.mem ℓ α) :
    ∃ p z f Y W c R, Dj_std1_d (ZF.modelsKP Z) ω D X U ρ p ∧
      (∀ i, ¬ M.mem i z) ∧ It_map_d G z ℓ f ∧ Dj_at_d Q K V ℓ ℓ Y W c R ∧
      Rd_entry_d p r f ∧ Ra_cut_d F Y W ∧ Ja_value_d F a Y := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨_,_,_,p,β,l,q,g,b,u,z,f,Y,W,c,R,std,s,rec,zero,j,st,pr,cut,level⟩ := x
  have sub : M.MemberSubset β α := fun i hi => ((s i).mp hi).elim (h.diagram.order.ordinal.transitive ℓ hℓ i)
    (fun eq => Z.1.eq_of_same_members i ℓ eq ▸ hℓ)
  have pre := h.compare_prefix_l Z ((dj_history0_iff_l k).mp rec) sub
  exact ⟨p,z,f,Y,W,c,R,std,zero,((pre.map_l k h.diagram.map_domain).mp j).2.2,
    (pre.at_iff_l s.predecessor_mem).mp st,pr,cut,level⟩

private theorem Dj_history_d.follow_l {k : M.Models KP}
    {D X U α L Q G K V i j t f g p x y z : M.Domain} (h : Dj_history_d k D X U α L Q G K V)
    (ij : It_map_d G i j f) (jt : It_map_d G j t g) (it : It_map_d G i t p)
    (xy : Rd_entry_d x y f) (xz : Rd_entry_d x z p) : Rd_entry_d y z g := by
  obtain ⟨hi,hj⟩ := h.diagram.order.bound i j (h.diagram.map_bound_l ij)
  have ht := (h.diagram.order.bound j t (h.diagram.map_bound_l jt)).2
  obtain_dep ⟨a,A,B,c,R,si⟩ := h.at_l hi
  obtain_dep ⟨b,Y,W,d,S,sj⟩ := h.at_l hj
  obtain_dep ⟨u,C,B',e,T,st⟩ := h.at_l ht
  obtain_dep ⟨z',_,yz⟩ := (h.arrow_function_l jt sj st).2.2 y ((h.arrow_function_l ij si sj).output_mem_of_pairMember xy)
  exact (h.arrow_function_l it si st).1.2 x z' z (h.diagram.comp i j t f g p ij jt it x y z' xy yz) xz ▸ yz

private theorem dj_initial_of_height_l (Z : M.Models ZF)
    {F a b X U Y V : M.Domain} (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (ab : M.mem a b)
    (hx : Ja_value_d F a X) (hy : Ja_value_d F b Y) (ux : Ra_cut_d F X U) (vy : Ra_cut_d F Y V) :
    Dj_initial_d X U Y V ∧ X ≠ Y := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have xy : M.mem X Y := ja_value_mem_l K ab hx hy
  exact ⟨dj_initial_of_cut_l Z oa ob (ob.transitive a ab) hx hy ux vy,
    fun eq => KP.mem_irrefl_d k Y (eq ▸ xy)⟩

private theorem dj_height_of_missing_l (Z : M.Models ZF) {F a b X Y : M.Domain}
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (hx : Ja_value_d F a X) (hy : Ja_value_d F b Y)
    (miss : ∃ x, M.mem x Y ∧ ¬ M.mem x X) : M.mem a b := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  obtain_dep ⟨x,xy,no⟩ := miss
  rcases KP.ordinal_trichotomy_l k oa ob with rfl | lt | gt
  · exact (no ((ja_value_unique_l K hy hx) ▸ xy)).elim
  · exact lt
  · exact (no (ja_value_mono_l K (oa.transitive b gt) hy hx x xy)).elim

theorem dj_key_lt_stable_l (Z : M.Models ZF)
    {ω ℓ κ F P D X U E Y V a b a' b' ρ σ ρ' σ' p q p' q' : M.Domain}
    (ℓκ : M.mem ℓ κ)
    (x₀ : Dj_key_d (ZF.modelsKP Z) ω ℓ F D X U a ρ p)
    (y₀ : Dj_key_d (ZF.modelsKP Z) ω ℓ F E Y V b σ q)
    (x₁ : Dj_key_d (ZF.modelsKP Z) ω κ P D X U a' ρ' p')
    (y₁ : Dj_key_d (ZF.modelsKP Z) ω κ P E Y V b' σ' q') :
    Dj_key_lt_d a ρ p b σ q ↔ Dj_key_lt_d a' ρ' p' b' σ' q' := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Kp := ZF.models_kpi_l Z
  have oa := x₀.1
  have ob := y₀.1
  obtain_dep ⟨oa',_,_,u₁,α,L,Q,G,K,W,z₁,f₁,A₁,U₁,c₁,R₁,std₁,s,rec,z₁zero,j₁,si₁,up',_,hA₁⟩ := x₁
  obtain_dep ⟨ob',_,_,v₁,α',l,q₁,g,k₁,w,z₂,f₂,B₁,V₁,d₁,S₁,std₂,t,rec',z₂zero,j₂,ti₁,vq',_,hB₁⟩ := y₁
  have ea : α' = α := Z.1.eq_of_same_members _ _ (fun i => (t i).trans (s i).symm)
  subst α'
  have h := (dj_history0_iff_l k).mp rec
  have h' := (dj_history0_iff_l k).mp rec'
  have hℓ := (s ℓ).mpr (.inl ℓκ)
  obtain_dep ⟨u,z,f,A₀,U₀,c,R,std₀,z0,j₀,si₀,up,cutA,hA₀⟩ := x₀.read_in_l Z h hℓ
  obtain_dep ⟨v,z',f',B₀,V₀,d,S,std₀',z0',j₀',ti₀,vq,cutB,hB₀⟩ := y₀.read_in_l Z h' hℓ
  obtain_dep ⟨c₀,R₀,sroot⟩ := h.root_at_l ⟨κ,s.predecessor_mem⟩ z0
  obtain_dep ⟨d₀,S₀,troot⟩ := h'.root_at_l ⟨κ,s.predecessor_mem⟩ z0'
  obtain ⟨eρ,eu⟩ := std₀.unique_l (h.stages z D X U c₀ R₀ sroot).1.ordinal std₁
  obtain ⟨eσ,ev⟩ := std₀'.unique_l (h'.stages z' E Y V d₀ S₀ troot).1.ordinal std₂
  subst ρ' σ' u₁ v₁
  have ez := Z.1.eq_of_same_members z₁ z (fun i => iff_of_false (z₁zero i) (z0 i))
  have ez' := Z.1.eq_of_same_members z₂ z' (fun i => iff_of_false (z₂zero i) (z0' i))
  subst z₁ z₂
  obtain_dep ⟨γ,e,r⟩ := ot_reindex_exists_l Z I (δ := ℓ) h.diagram.order.ordinal
  obtain_dep ⟨i,iκ⟩ := (r.range κ).mpr ⟨s.predecessor_mem,.inr ℓκ⟩
  obtain_dep ⟨L₀,Q₀,G₀,K₀,W₀,H,m⟩ := h.tail_l Z r si₀
  obtain_dep ⟨l₀,q₀,g₀,k₀,w₀,H',m'⟩ := h'.tail_l Z r ti₀
  have si := (m.at_l iκ).mpr si₁
  have ti := (m'.at_l iκ).mpr ti₁
  rcases KP.ordinal_trichotomy_l k oa ob with eq | lt | gt
  · subst b
    have eAB := ja_value_unique_l Kp hA₀ hB₀
    subst B₀
    have eUV := ra_cut_unique_l Z.1 cutA cutB
    subst V₀
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := H.unique_l Z H'
    have ec := H.diagram.model_function.2 i c₁ d₁ si.2.2.1 ti.2.2.1
    subst d₁
    have eAB' := (smdl_unique_l I ((smdl0_iff_l k).mp si.2.2.2) ((smdl0_iff_l k).mp ti.2.2.2)).1
    subst B₁
    have eq : a' = b' := by
      rcases KP.ordinal_trichotomy_l k oa' ob' with e | ab | ba
      · exact e
      · exact (KP.mem_irrefl_d k A₁ (ja_value_mem_l Kp ab hA₁ hB₁)).elim
      · exact (KP.mem_irrefl_d k A₁ (ja_value_mem_l Kp ba hB₁ hA₁)).elim
    subst b'
    obtain_dep ⟨o,zero⟩ := KP.exists_empty k
    have hi := r.inject.1.input_mem_of_pairMember iκ
    have ho := r.ordinal.empty_mem_of_nonempty k ⟨i,hi⟩ zero
    obtain_dep ⟨ℓ',_,oℓ'⟩ := r.inject.1.2.2 o ho
    have ez := r.root_l hℓ zero oℓ'
    subst ℓ'
    have oi : o = i ∨ M.mem o i := (r.ordinal.compare_eq_l Z.1 ho hi).elim Or.inl
      (fun h => h.elim Or.inr (fun io => (zero i io).elim))
    obtain_dep ⟨j,oj⟩ := H.map_l ho hi oi
    have hℓκ := (m.maps o i ℓ κ j oℓ' iκ).mp oj
    have hℓκ' := (m'.maps o i ℓ κ j oℓ' iκ).mp oj
    have pp := h.follow_l j₀ hℓκ j₁ up up'
    have qq := h'.follow_l j₀' hℓκ' j₂ vq vq'
    obtain_dep ⟨st,B,sA⟩ := h.stages ℓ ℓ A₀ U₀ c R si₀
    obtain_dep ⟨en,C,sB⟩ := h.stages κ κ A₁ U₁ c₁ R₁ si₁
    obtain_dep ⟨_,_,hA⟩ := st.level
    obtain_dep ⟨_,_,hB⟩ := en.level
    have ej := (h.elementary_l Z).arrows ℓ κ j c A₀ B R c₁ A₁ C R₁ hℓκ si₀.2.2.1 si₁.2.2.1 sA.2 sB.2
    have ord := (ej.s0_l I).parameter_order_l k sA.2 sB.2 (ja_value_trans_l Kp hA) (ja_value_trans_l Kp hB) pp qq
    simpa only [Dj_key_lt_d,KP.mem_irrefl_d k a,KP.mem_irrefl_d k a',eq_self,false_or,true_and] using
      (or_congr Iff.rfl (and_congr Iff.rfl ord) :
        (M.mem ρ σ ∨ ρ = σ ∧ Op_lt_d p q) ↔ (M.mem ρ σ ∨ ρ = σ ∧ Op_lt_d p' q'))
  · obtain ⟨ini,ne⟩ := dj_initial_of_height_l Z oa ob lt hA₀ hB₀ cutA cutB
    obtain_dep ⟨ξ,_,hx,hy⟩ := dj_initial_strict_iterates_l Z H H' ini ne si ti
    have lt' := dj_height_of_missing_l Z oa' ob' hA₁ hB₁ ⟨ξ,hx,hy⟩
    exact iff_of_true (.inl lt) (.inl lt')
  · obtain ⟨ini,ne⟩ := dj_initial_of_height_l Z ob oa gt hB₀ hA₀ cutB cutA
    obtain_dep ⟨ξ,_,hx,hy⟩ := dj_initial_strict_iterates_l Z H' H ini ne ti si
    have gt' := dj_height_of_missing_l Z ob' oa' hB₁ hA₁ ⟨ξ,hx,hy⟩
    have no {a b ρ σ p q} (oa : M.IsOrdinal a) (ba : M.mem b a) : ¬ Dj_key_lt_d a ρ p b σ q := by
      rintro (ab | ⟨ab,_⟩)
      · balance [KP.mem_irrefl_d, oa.transitive]
      · exact KP.mem_irrefl_d k a (ab.symm ▸ ba)
    balance [iff_of_false, no]

end YesMetaZFC.SetTheory.InnerModel
