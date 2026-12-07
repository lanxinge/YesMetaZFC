import YesMetaZFC.SetTheory.Pmax.Condition.HistoryUniqueness
import YesMetaZFC.SetTheory.Pmax.Condition.OrderNormalize
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionNative

/-! # 真实加强关系的共同传递历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两次加强有相同高度和参数时，原见证坍塌成同一条历史。
    共同末箭头和末载体仍属于两边的加强模型，末理想在两侧各自有精确迹。 -/
theorem co_strength_history_common_l {ω Ω z p q r : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q)
    (R : Co_pmax_condition_d Z ω Ω z r) (pq : Co_pmax_lt_d Z P Q) (pr : Co_pmax_lt_d Z P R)
    (hk : Q.k.val = R.k.val) (ha : Q.a.val = R.a.val) :
    ∃ α T N G H l d Y S j J', Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N G H ∧
      M.SuccessorOf α l ∧ Rd_entry_d l d N ∧ M.TransitiveSet Y ∧ Smem_d I d Y S ∧ It_map_d G z l j ∧
      M.mem j Q.D ∧ M.mem j R.D ∧ M.mem Y Q.D ∧ M.mem Y R.D ∧
      Rd_entry_d P.k.val Q.k.val j ∧ Rd_entry_d P.a.val Q.a.val j ∧ Rd_entry_d P.J.val J' j ∧
      Co_ns_trace0_d J' Y Q.J.val ∧ Co_ns_trace0_d J' Y R.J.val := by
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨α,T,B,K,U,l,d,Y,S,j,J',last,diag,lin,zc,steps,limits,ld,tr,sm,zj,jQ,yQ,ab,jJ,trace⟩ := pq.2
  obtain_dep ⟨β,T',B',K',U',l',d',Y',S',j',J'',last',diag',lin',zc',steps',limits',ld',tr',sm',zj',jR,yR,ab',jJ',trace'⟩ := pr.2
  have k₀ := co_strength_last_height_l Z hw P Q diag zc ld tr sm zj jJ trace
  have k₁ := co_strength_last_height_l Z hw P R diag' zc' ld' tr' sm' zj' jJ' trace'
  obtain_dep ⟨N,G,H,t,first,id,zl,rows,succ,lim,shape⟩ :=
    co_strength_normalize_l CM hw diag last lin zero zc root steps limits ld tr sm zj
  obtain_dep ⟨N',G',H',t',first',id',zl',rows',succ',lim',shape'⟩ :=
    co_strength_normalize_l CM hw diag' last' lin' zero zc' root steps' limits' ld' tr' sm' zj'
  have a : Co_trans_history_d Z ω z P.c P.k.val P.J.val α T N G H := ⟨t,lin,first,rows,succ,lim,shape⟩
  have b : Co_trans_history_d Z ω z P.c P.k.val P.J.val β T' N' G' H' := ⟨t',lin',first',rows',succ',lim',shape'⟩
  obtain_dep ⟨_,_,_,_,_,_,_,rfl,_,rfl⟩ := co_history_unique_l Z wf hw zero P root a b
    last last' id id' sm sm' tr tr' zl zl' k₀ (hk.symm ▸ k₁) ab (ha.symm ▸ ab')
  have e := (t.elementary z l j P.c P.D P.R d Y S zl first id P.src.1 sm.1).1.1.1.2 _ _ _ jJ jJ'
  exact_pack ⟨α,T,N,G,H,l,d,Y,S,j,J',a,last,id,tr,sm,zl,jQ,jR,yQ,yR,k₀,ab,jJ,trace,e.symm ▸ trace'⟩

end YesMetaZFC.SetTheory.Pmax
