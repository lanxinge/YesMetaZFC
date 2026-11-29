import YesMetaZFC.SetTheory.Pmax.Condition.ScheduledState

/-! # 带四张实际表的调度状态逐行延长 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}}

private theorem co_predecessor_unique_l (Z : M.Models ZF) {α i j : M.Domain} (ord : M.IsOrdinal α)
    (si : M.SuccessorOf α i) (sj : M.SuccessorOf α j) : i = j := by
  have kp := ZF.modelsKP Z
  rcases ord.wellOrder.linear.compare i si.predecessor_mem j sj.predecessor_mem with eq | ij | ji
  · exact Z.1.eq_of_same_members i j eq
  · rcases (si j).mp sj.predecessor_mem with h | eq
    · exact (KP.mem_irrefl_d kp j ((ord.mem sj.predecessor_mem).transitive i ij j h)).elim
    · exact (Z.1.eq_of_same_members j i eq).symm
  · rcases (sj i).mp si.predecessor_mem with h | eq
    · exact (KP.mem_irrefl_d kp i ((ord.mem si.predecessor_mem).transitive j ji i h)).elim
    · exact Z.1.eq_of_same_members i j eq

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

/-- 同一状态算子覆盖后继和非零极限。极限新枚举仅在末端以前写入。 -/
theorem co_scheduled_advance_seed_l
    {ω Ω z c₀ X₀ R₀ κ₀ J₀ P₀ S α T Q G H E : M.Domain}
    {policy : M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (limΩ : M.IsLimitOrdinal Ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (αΩ : α = Ω ∨ M.mem α Ω) (zero : ∀ x, ¬ M.mem x z)
    (iterable : Co_iterable_d Z ω Ω z c₀ κ₀ J₀) (root : Co_row_d Z ω c₀ X₀ R₀ κ₀ J₀ P₀)
    (hist : Co_history_d Z ω Ω z c₀ κ₀ J₀ S α T Q G H E)
    (choose : ∀ ξ d X R p k J P, M.SuccessorOf α ξ → Rd_entry_d ξ d Q → It_map_d G z ξ p →
      Rd_entry_d κ₀ k p → Rd_entry_d J₀ J p → Co_row_d Z ω d X R k J P →
      ∃ A, M.mem A P ∧ ¬ M.mem A J ∧ (∀ B, Co_seed_request_d S E G ξ k J B → B = A) ∧ policy ξ p k J A) :
    ∃ β T' Q' G' H' E', M.SuccessorOf β α ∧ Co_history_d Z ω Ω z c₀ κ₀ J₀ S β T' Q' G' H' E' ∧
      Co_keeps_d α Q G H E Q' G' H' E' ∧
      ∀ ξ, M.SuccessorOf α ξ → ∃ p k J A U, It_map_d G z ξ p ∧ Rd_entry_d κ₀ k p ∧ Rd_entry_d J₀ J p ∧
        Rd_entry_d α U H' ∧ M.mem A U ∧ policy ξ p k J A := by
  obtain ⟨diag,linear,zc,stage,ef,ebound,hbound,steps,limits,schedule⟩ := hist
  have oα := diag.order.ordinal
  have zα := (diag.model_domain z).mpr ⟨c₀,zc⟩
  have irrefl := KP.mem_irrefl_d kp α
  have rowCount i c X R (iΩ : M.mem i Ω) (ic : Rd_entry_d i c Q) (src : Smem_d I c X R) :=
    (co_enum_read_l Z ((co_stage_read_l Z diag stage ((diag.model_domain i).mpr ⟨c,ic⟩) ic src).2 iΩ)).1
  have finish {β T' Q' G' H' E' d Y R : M.Domain}
      (hβ : M.SuccessorOf β α) (out : It_diagram_d I ω β T' Q' G')
      (lin : ∀ i j, M.mem j β → M.mem i j → Rd_entry_d i j T')
      (ss : Il_input_successors_d Z ω β Q' G' z κ₀ J₀ H') (ll : Il_input_limits_d Z β Q' G')
      (qr : ∀ i b, Rd_entry_d i b Q' ↔ Rd_entry_d i b Q ∨ (i = α ∧ b = d))
      (gr : ∀ i j f, M.mem j α → (It_map_d G' i j f ↔ It_map_d G i j f))
      (hr : ∀ i U, M.mem i α → (Rd_entry_d i U H' ↔ Rd_entry_d i U H))
      (er : ∀ i e, M.mem i α → (Rd_entry_d i e E' ↔ Rd_entry_d i e E))
      (ef' : M.IsSetFunction I E') (eb' : ∀ i e, Rd_entry_d i e E' → M.mem i β ∧ M.mem i Ω)
      (hb' : ∀ i U, Rd_entry_d i U H' → M.mem i β ∧ ∃ k, M.SuccessorOf i k)
      (ad : Rd_entry_d α d Q') (yt : M.TransitiveSet Y) (src : Smem_d I d Y R)
      (enum : M.mem α Ω → Co_enum_d Z ω α Y E')
      (tip : ∀ ξ, M.SuccessorOf α ξ → ∃ p a J c X R g,
        It_map_d G z ξ p ∧ Rd_entry_d κ₀ a p ∧ Rd_entry_d J₀ J p ∧ Rd_entry_d ξ c Q ∧
        Smem_d I c X R ∧ It_map_d G' ξ α g ∧ Co_seed_leg_d S E' G' H' α ξ a J X g) :
      Co_history_d Z ω Ω z c₀ κ₀ J₀ S β T' Q' G' H' E' ∧ Co_keeps_d α Q G H E Q' G' H' E' := by
    have old i b (iα : M.mem i α) : Rd_entry_d i b Q' ↔ Rd_entry_d i b Q :=
      (qr i b).trans ⟨fun h => h.elim id (fun a => (irrefl (a.1 ▸ iα)).elim),Or.inl⟩
    have newStage := co_stages_append_l Z hβ stage (fun i c hi => (old i c hi).mpr) (fun i e hi => (er i e hi).mpr)
      ad yt src enum
    have newSchedule := co_scheduled_append_l Z diag out hβ schedule old gr er (fun i U hi => (hr i U hi).mpr) tip
    exact ⟨⟨out,lin,(old z c₀ zα).mpr zc,newStage,ef',eb',hb',ss,ll,newSchedule⟩,
      fun i iα b => old i b iα,gr,fun i iα U => hr i U iα,fun i iα e => er i e iα⟩
  rcases oα.classify Z.1 with empty | ⟨ξ,oξ,sk⟩ | lim
  · exact (empty z zα).elim
  · have aΩ := αΩ.elim (fun eq => (it_successor_not_limit_l Z.1 oξ sk (eq.symm ▸ limΩ)).elim) id
    have ξΩ := limΩ.1.transitive α aΩ ξ sk.predecessor_mem
    obtain ⟨d,X,R,ξd,xt,src,enum⟩ := stage ξ sk.predecessor_mem
    obtain ⟨β,T',Q',G',H',E',U,Y,a,W,g,k,k',J,p,e,A,hβ,out,lin,ss,ll,qr,gr,hread,ef',eread,
      qa,ga,yt,dst,cy,en,range,zp,kk,jj,kg,grow,fix,selected,AU,request,trace⟩ :=
      co_history_scheduled_successor_l Z hw dc limΩ.1 aΩ iterable zero sk diag linear steps limits zc root
        ξd xt src (co_enum_read_l Z (enum ξΩ)).1 ef (fun p k J P => choose ξ d X R p k J P sk ξd)
    have er i e (iα : M.mem i α) : Rd_entry_d i e E' ↔ Rd_entry_d i e E :=
      (eread i e).trans ⟨fun h => h.elim And.right (fun a => (irrefl (a.1 ▸ iα)).elim),fun h => .inl ⟨iα,h⟩⟩
    have hr i u (iα : M.mem i α) : Rd_entry_d i u H' ↔ Rd_entry_d i u H :=
      (hread i u).trans ⟨fun h => h.elim And.right (fun a => (irrefl (a.1 ▸ iα)).elim),fun h => .inl ⟨iα,h⟩⟩
    have uU := (hread α U).mpr (.inr ⟨rfl,rfl⟩)
    have sched := co_seed_leg_append_l Z diag sk.predecessor_mem gr er uU kg grow fix request trace
    have result : Co_history_d Z ω Ω z c₀ κ₀ J₀ S β T' Q' G' H' E' ∧ Co_keeps_d α Q G H E Q' G' H' E' := by
      refine finish hβ out lin ss ll qr gr hr er ef' ?_ ?_ qa yt dst ?_ ?_
      · intro i b ib
        rcases (eread i b).mp ib with ⟨iα,old⟩ | ⟨e,_⟩
        · exact ⟨(hβ i).mpr (.inl iα),(ebound i b old).2⟩
        · subst i
          exact ⟨hβ.predecessor_mem,aΩ⟩
      · intro i u iu
        rcases (hread i u).mp iu with ⟨iα,old⟩ | ⟨eq,_⟩
        · exact ⟨(hβ i).mpr (.inl iα),(hbound i u old).2⟩
        · subst i
          exact ⟨hβ.predecessor_mem,ξ,sk⟩
      · intro _
        exact co_enum_witness_l Z ((eread α e).mpr (.inr ⟨rfl,rfl⟩)) en range cy
      · intro t ht
        have eq := co_predecessor_unique_l Z oα ht sk
        subst t
        exact ⟨p,k,J,d,X,R,g,zp,kk,jj,ξd,src,ga,sched⟩
    refine ⟨β,T',Q',G',H',E',hβ,result.1,result.2,?_⟩
    intro t ht
    have eq := co_predecessor_unique_l Z oα ht sk
    exact ⟨p,k,J,A,U,eq.symm ▸ zp,kk,jj,uU,AU,eq.symm ▸ selected⟩
  · obtain ⟨β,T',Q',G',d,Y,R,P,hβ,out,lin,ss,ll,qr,gr,_,ad,yt,src,_,count⟩ :=
      co_history_limit_l CM hw limΩ.1 αΩ iterable lim diag linear steps limits zc root.transitive root.model
    have needs (aΩ : M.mem α Ω) : M.CardinalLessOrEqual I Y ω := count ((hΩ.2 α oα).mp aΩ)
      (fun i c X R iα ic code => by
        obtain ⟨d,Y,W,id,_,si,_⟩ := stage i iα
        have e := diag.model_function.2 i d c id ic
        subst d
        obtain ⟨ye,we⟩ := kpair_injective_l M si.1.1 code
        subst Y W
        exact rowCount i c X R (limΩ.1.transitive α aΩ i iα) ic si)
    have hb' i U (iU : Rd_entry_d i U H) : M.mem i β ∧ ∃ k, M.SuccessorOf i k :=
      ⟨(hβ i).mpr (.inl (hbound i U iU).1),(hbound i U iU).2⟩
    have tip ξ (sk : M.SuccessorOf α ξ) : False := it_successor_not_limit_l Z.1 (lim.1.mem sk.predecessor_mem) sk lim
    rcases αΩ with eq | aΩ
    · have h := finish hβ out lin ss ll qr gr (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) ef
        (fun i e ie => ⟨(hβ i).mpr (.inl (ebound i e ie).1),(ebound i e ie).2⟩) hb' ad yt src
        (fun h => (irrefl (eq.symm ▸ h)).elim) (fun i h => (tip i h).elim)
      exact ⟨β,T',Q',G',H,E,hβ,h.1,h.2,fun i hi => (tip i hi).elim⟩
    · obtain ⟨b,bY⟩ := src.1.2.1
      obtain ⟨e,fn,range⟩ := co_stage_enum_l Z (needs aΩ) bY
      obtain ⟨E',ef',eread⟩ := co_table_append_l Z (α := α) (H := E) (U := e) ef
      have er i e (iα : M.mem i α) : Rd_entry_d i e E' ↔ Rd_entry_d i e E :=
        (eread i e).trans ⟨fun h => h.elim And.right (fun a => (irrefl (a.1 ▸ iα)).elim),fun h => .inl ⟨iα,h⟩⟩
      have eb' i b (ib : Rd_entry_d i b E') : M.mem i β ∧ M.mem i Ω := by
        rcases (eread i b).mp ib with ⟨iα,old⟩ | ⟨e,_⟩
        · exact ⟨(hβ i).mpr (.inl iα),(ebound i b old).2⟩
        · subst i
          exact ⟨hβ.predecessor_mem,aΩ⟩
      have h := finish hβ out lin ss ll qr gr (fun _ _ _ => Iff.rfl) er ef' eb' hb' ad yt src
        (fun _ => co_enum_witness_l Z ((eread α e).mpr (.inr ⟨rfl,rfl⟩)) fn range (needs aΩ))
        (fun i h => (tip i h).elim)
      exact ⟨β,T',Q',G',H,E',hβ,h.1,h.2,fun i hi => (tip i hi).elim⟩

/-- 普通 Ulam 调度沿用原默认种子。任务满足与额外种子政策共用同一后继构造。 -/
theorem co_scheduled_advance_l
    {ω Ω z c₀ X₀ R₀ κ₀ J₀ P₀ S α T Q G H E : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (limΩ : M.IsLimitOrdinal Ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (αΩ : α = Ω ∨ M.mem α Ω) (zero : ∀ x, ¬ M.mem x z)
    (iterable : Co_iterable_d Z ω Ω z c₀ κ₀ J₀) (root : Co_row_d Z ω c₀ X₀ R₀ κ₀ J₀ P₀)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q → ∀ a, M.mem a C → ¬ M.mem a D)
    (hist : Co_history_d Z ω Ω z c₀ κ₀ J₀ S α T Q G H E) :
    ∃ β T' Q' G' H' E', M.SuccessorOf β α ∧ Co_history_d Z ω Ω z c₀ κ₀ J₀ S β T' Q' G' H' E' ∧
      Co_keeps_d α Q G H E Q' G' H' E' := by
  obtain ⟨β,T',Q',G',H',E',hβ,new,keep,_⟩ := co_scheduled_advance_seed_l CM (policy := fun _ _ _ _ _ => True)
    hw dc limΩ hΩ αΩ zero iterable root hist (by
      intro ξ d X R p k J P _ xd _ _ _ row
      obtain ⟨diag,_,_,stage,ef,ebound,_,_,_,_⟩ := hist
      have enums i e (ie : Rd_entry_d i e E) : M.IsSetFunction I e := by
        obtain ⟨iα,iΩ⟩ := ebound i e ie
        obtain ⟨_,_,_,_,_,_,only⟩ := stage i iα
        obtain ⟨_,f,if',fn,_⟩ := co_enum_read_l Z (only iΩ)
        exact ef.2 i f e if' ie ▸ fn.1
      obtain ⟨A,_,AP,nJ,only⟩ := co_seed_selection_l Z diag xd row.model.1 row.power row.kappa_mem
        (row.proper_l Z) ef enums disjoint
      exact ⟨A,AP,nJ,only,True.intro⟩)
  exact ⟨β,T',Q',G',H',E',hβ,new,keep⟩

end YesMetaZFC.SetTheory.Pmax
