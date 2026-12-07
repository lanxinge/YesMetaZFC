import YesMetaZFC.SetTheory.Pmax.Condition.ScheduleArchive
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryLimit

section _merged_0_ScheduledState
/-! # 有界长度的实际单模型调度状态 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

set_predicate Co_enum_d / co_enum_m (ω i X E) in M using Z, I, Z.1 :=
  ⟪∃ e f, rd_entry0_sat_l(i,e,E) ∧ fn0_sat_l(ω,X,e) ∧
    Formula.satisfies_isInjectionFromTo_iff(f,X,ω) ∧ ∀ A ∈ X, ∃ n ∈ ω, rd_entry0_sat_l(n,A,e)⟫

set_predicate Co_stages_d / co_stages_m (ω Ω α Q E) in M using Z, I, Z.1 :=
  ⟪∀ i ∈ α, ∃ c X R, rd_entry0_sat_l(i,c,Q) ∧ Formula.satisfies_isTransitive_iff(X) ∧ Smem_d(c,X,R) ∧
    (i ∈ Ω → Co_enum_d(ω,i,X,E))⟫

/-- 实际模型、原箭头、滤子和枚举四表。各阶段的证书都由一阶公式读取。 -/
set_predicate Co_history_d / co_history_m (ω Ω z c₀ κ₀ J₀ S α T Q G H E) in M using Z, I, Z.1 :=
  ⟪it_diagram_sat_l(ω,α,T,Q,G) ∧ (∀ i j, j ∈ α → i ∈ j → rd_entry0_sat_l(i,j,T)) ∧ rd_entry0_sat_l(z,c₀,Q) ∧
    Co_stages_d(ω,Ω,α,Q,E) ∧ esp_function(E) ∧
    (∀ i e, rd_entry0_sat_l(i,e,E) → i ∈ α ∧ i ∈ Ω) ∧
    (∀ i U, rd_entry0_sat_l(i,U,H) → i ∈ α ∧ ∃ k, KP.succ0_sat_l(i,k)) ∧
    Il_input_successors_d(ω,α,Q,G,z,κ₀,J₀,H) ∧ Il_input_limits_d(α,Q,G) ∧ Co_scheduled_d(α,Q,G,z,κ₀,J₀,H,E,S)⟫

/-- 相容前缀在旧目标的四张表上逐项一致，包含空缺条目。 -/
set_predicate Co_keeps_d / co_keeps_m (α Q G H E Q' G' H' E') in M using Z.1 :=
  ⟪(∀ i ∈ α, ∀ c, rd_entry0_sat_l(i,c,Q') ↔ rd_entry0_sat_l(i,c,Q)) ∧
    (∀ i j f, j ∈ α → (It_map_d(G',i,j,f) ↔ It_map_d(G,i,j,f))) ∧
    (∀ i ∈ α, ∀ U, rd_entry0_sat_l(i,U,H') ↔ rd_entry0_sat_l(i,U,H)) ∧
    ∀ i ∈ α, ∀ e, rd_entry0_sat_l(i,e,E') ↔ rd_entry0_sat_l(i,e,E)⟫

/-- 用实际可数性证书收集行枚举，枚举和含原行的幂集都属于背景。 -/
theorem co_enum_witness_l {ω i X E e : M.Domain} (ie : Rd_entry_d i e E)
    (fn : M.IsSetFunctionFromTo I e ω X) (range : M.IsRangeOf I X e) (count : M.CardinalLessOrEqual I X ω) :
    Co_enum_d Z ω i X E := by
  obtain_dep ⟨f,inj⟩ := count
  refine_pack ⟨e,f,ie,fn0_of_function_l kp fn,inj,?_⟩
  intro A AX
  obtain_dep ⟨n,nA⟩ := (range A).mp AX
  exact ⟨n,fn.input_mem_of_pairMember nA,nA⟩

theorem co_enum_read_l {ω i X E : M.Domain} (h : Co_enum_d Z ω i X E) :
    M.CardinalLessOrEqual I X ω ∧ ∃ e, Rd_entry_d i e E ∧ M.IsSetFunctionFromTo I e ω X ∧ M.IsRangeOf I X e := by
  obtain_dep ⟨e,f,ie,fn,inj,onto⟩ := h
  have read := fn0_function_l kp fn
  exact ⟨⟨f,inj⟩,e,ie,read,fun A => ⟨fun AX => (onto A AX).imp fun n h => h.2,
    fun ⟨n,nA⟩ => read.output_mem_of_pairMember nA⟩⟩

/-- 给定实际编号和结构码，枚举档案的载体恰是该结构的实际载体。 -/
theorem co_stage_read_l {ω Ω α T Q G E i c X R : M.Domain} (diag : It_diagram_d I ω α T Q G)
    (stages : Co_stages_d Z ω Ω α Q E) (iα : M.mem i α) (ic : Rd_entry_d i c Q) (src : Smem_d I c X R) :
    M.TransitiveSet X ∧ (M.mem i Ω → Co_enum_d Z ω i X E) := by
  obtain_dep ⟨d,Y,W,id,tr,model,enum⟩ := stages i iα
  have eq := diag.model_function.2 i d c id ic
  subst d
  obtain_dep ⟨ey,ew⟩ := smdl_unique_l I model.1 src.1
  subst Y W
  exact ⟨tr,enum⟩

theorem co_stages_append_l {ω Ω α β Q Q' E E' d Y R : M.Domain}
    (hβ : M.SuccessorOf β α) (old : Co_stages_d Z ω Ω α Q E)
    (models : ∀ i c, M.mem i α → Rd_entry_d i c Q → Rd_entry_d i c Q')
    (keep : ∀ i e, M.mem i α → Rd_entry_d i e E → Rd_entry_d i e E')
    (ad : Rd_entry_d α d Q') (trans : M.TransitiveSet Y) (model : Smem_d I d Y R)
    (tip : M.mem α Ω → Co_enum_d Z ω α Y E') : Co_stages_d Z ω Ω β Q' E' := by
  intro i iβ
  rcases ((hβ i).mp iβ).imp id (Z.1.eq_of_same_members i α) with iα | h
  · obtain_dep ⟨c,X,S,ic,tr,src,row⟩ := old i iα
    refine_pack ⟨c,X,S,models i c iα ic,tr,src,fun iΩ => ?_⟩
    obtain_dep ⟨e,f,ie,ef,inj,sur⟩ := row iΩ
    exact_pack ⟨e,f,keep i e iα ie,ef,inj,sur⟩
  · subst i
    exact_pack ⟨d,Y,R,ad,trans,model,tip⟩

/-- 实际根行的枚举加入空表，极限和调度条款在根处都为空。 -/
theorem co_scheduled_root_l {ω Ω z c X R κ J P S : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (zΩ : M.mem z Ω)
    (root : Co_row_d Z ω c X R κ J P) (count : M.CardinalLessOrEqual I X ω) :
    ∃ α T Q G H E, M.SuccessorOf α z ∧ Co_history_d Z ω Ω z c κ J S α T Q G H E := by
  obtain_dep ⟨z',α,T,Q,G,H,p,empty,hα,diag,linear,zc,steps,limits,_,_,_,hH⟩ :=
    co_history_root_l Z hw root.model.1 root.kappa_mem root.ideal_mem
  have eq := Z.1.eq_of_same_members z' z fun x => iff_of_false (empty x) (zero x)
  subst z'
  obtain_dep ⟨e,ef,range⟩ := co_stage_enum_l Z count root.kappa_mem
  obtain_dep ⟨E,fe,er⟩ := co_table_append_l Z (α := z) (H := H) (U := e) steps.1
  have only i (iα : M.mem i α) : i = z :=
    ((hα i).mp iα).elim (fun h => (zero i h).elim) (Z.1.eq_of_same_members i z)
  refine_pack ⟨α,T,Q,G,H,E,hα,diag,linear,zc,?_,fe,?_,fun i U h => (hH i U h).elim,steps,limits,?_⟩
  · intro i iα
    have h := only i iα
    subst i
    exact_pack ⟨c,X,R,zc,root.transitive,root.model,fun _ => co_enum_witness_l Z ((er z e).mpr (.inr ⟨rfl,rfl⟩)) ef range count⟩
  · intro i e ie
    rcases (er i e).mp ie with h | ⟨eq,_⟩
    · exact (zero i h.1).elim
    · subst i
      exact ⟨hα.predecessor_mem,zΩ⟩
  · intro i k iα sk
    exact (zero k (only i iα ▸ sk.predecessor_mem)).elim

end YesMetaZFC.SetTheory.Pmax
end _merged_0_ScheduledState

section _merged_1_ScheduledAdvance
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
local_alias "Z" => ZFC.models_zf_l CM
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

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
  obtain_dep ⟨diag,linear,zc,stage,ef,ebound,hbound,steps,limits,schedule⟩ := hist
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
    obtain_dep ⟨d,X,R,ξd,xt,src,enum⟩ := stage ξ sk.predecessor_mem
    obtain_dep ⟨β,T',Q',G',H',E',U,Y,a,W,g,k,k',J,p,e,A,hβ,out,lin,ss,ll,qr,gr,hread,ef',eread,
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
        exact_pack ⟨p,k,J,d,X,R,g,zp,kk,jj,ξd,src,ga,sched⟩
    refine_pack ⟨β,T',Q',G',H',E',hβ,result.1,result.2,?_⟩
    intro t ht
    have eq := co_predecessor_unique_l Z oα ht sk
    exact_pack ⟨p,k,J,A,U,eq.symm ▸ zp,kk,jj,uU,AU,eq.symm ▸ selected⟩
  · obtain_dep ⟨β,T',Q',G',d,Y,R,P,hβ,out,lin,ss,ll,qr,gr,_,ad,yt,src,_,count⟩ :=
      co_history_limit_l CM hw limΩ.1 αΩ iterable lim diag linear steps limits zc root.transitive root.model
    have needs (aΩ : M.mem α Ω) : M.CardinalLessOrEqual I Y ω := count ((hΩ.2 α oα).mp aΩ)
      (fun i c X R iα ic code => by
        obtain_dep ⟨d,Y,W,id,_,si,_⟩ := stage i iα
        have e := diag.model_function.2 i d c id ic
        subst d
        obtain_dep ⟨ye,we⟩ := kpair_injective_l M si.1.1 code
        subst Y W
        exact rowCount i c X R (limΩ.1.transitive α aΩ i iα) ic si)
    have hb' i U (iU : Rd_entry_d i U H) : M.mem i β ∧ ∃ k, M.SuccessorOf i k :=
      ⟨(hβ i).mpr (.inl (hbound i U iU).1),(hbound i U iU).2⟩
    have tip ξ (sk : M.SuccessorOf α ξ) : False := it_successor_not_limit_l Z.1 (lim.1.mem sk.predecessor_mem) sk lim
    rcases αΩ with eq | aΩ
    · have h := finish hβ out lin ss ll qr gr (fun _ _ _ => Iff.rfl) (fun _ _ _ => Iff.rfl) ef
        (fun i e ie => ⟨(hβ i).mpr (.inl (ebound i e ie).1),(ebound i e ie).2⟩) hb' ad yt src
        (fun h => (irrefl (eq.symm ▸ h)).elim) (fun i h => (tip i h).elim)
      exact_pack ⟨β,T',Q',G',H,E,hβ,h.1,h.2,fun i hi => (tip i hi).elim⟩
    · obtain_dep ⟨b,bY⟩ := src.1.2.1
      obtain_dep ⟨e,fn,range⟩ := co_stage_enum_l Z (needs aΩ) bY
      obtain_dep ⟨E',ef',eread⟩ := co_table_append_l Z (α := α) (H := E) (U := e) ef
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
      exact_pack ⟨β,T',Q',G',H,E',hβ,h.1,h.2,fun i hi => (tip i hi).elim⟩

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
  obtain_dep ⟨β,T',Q',G',H',E',hβ,new,keep,_⟩ := co_scheduled_advance_seed_l CM (policy := fun _ _ _ _ _ => True)
    hw dc limΩ hΩ αΩ zero iterable root hist (by
      intro ξ d X R p k J P _ xd _ _ _ row
      obtain_dep ⟨diag,_,_,stage,ef,ebound,_,_,_,_⟩ := hist
      have enums i e (ie : Rd_entry_d i e E) : M.IsSetFunction I e := by
        obtain ⟨iα,iΩ⟩ := ebound i e ie
        obtain_dep ⟨_,_,_,_,_,_,only⟩ := stage i iα
        obtain_dep ⟨_,f,if',fn,_⟩ := co_enum_read_l Z (only iΩ)
        exact ef.2 i f e if' ie ▸ fn.1
      obtain_dep ⟨A,_,AP,nJ,only⟩ := co_seed_selection_l Z diag xd row.model.1 row.power row.kappa_mem
        (row.proper_l Z) ef enums disjoint
      exact ⟨A,AP,nJ,only,True.intro⟩)
  exact_pack ⟨β,T',Q',G',H',E',hβ,new,keep⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_1_ScheduledAdvance
