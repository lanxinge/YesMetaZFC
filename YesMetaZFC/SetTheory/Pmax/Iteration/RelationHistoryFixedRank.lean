import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericRank
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRankBound
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAnchor

/-! # 从原坏窗口构造带共同秩界的单实数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l ZC
local notation "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 给定固定根、阶段长和公式码所在的极限层，再取两个给定的更高极限层。
    任意具有该根和长度的坏历史都能生成一个秩在同一第三层指标以下的实数档案。 -/
theorem il_bad_window_ranked_real_l
    {ω L C P α T Q G z c X R κ J H i d Y S j a b f ν μ θ V U₀ V₁ A₀ E S₀ e D₁ R₁ k : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (zα : M.mem z α) (empty : ∀ x, ¬ M.mem x z) (root : Rd_entry_d z c Q) (src : Smdl_d I c X R)
    (κX : M.mem κ X) (JX : M.mem J X) (kx : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (sizeα : M.CardinalLessOrEqual I α ω) (sizeX : M.CardinalLessOrEqual I X ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (end' : M.SuccessorOf α i) (ij : It_map_d G z i j) (id : Rd_entry_d i d Q) (dst : Smdl_d I d Y S)
    (ab : Rd_entry_d a b j) (bad : Il_descent0_d ω Y S b f)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V)
    (wV : M.mem ω V) (lV : M.mem L V) (cV : M.mem C V) (aV : M.mem α V) (rV : M.mem c V)
    (νμ : M.mem ν μ) (lim₀ : M.IsLimitOrdinal μ) (rank₀ : V_d I μ U₀)
    (μθ : M.mem μ θ) (lim₁ : M.IsLimitOrdinal θ) (rank₁ : V_d I θ V₁)
    (ord : Wc_iso_d E S₀ θ e) (ref : Wc_iso_d D₁ R₁ A₀ k)
    (sizeA : M.CardinalLessOrEqual I A₀ ω) (aA : M.MemberSubset A₀ V₁) :
    ∃ (r D₀ R₀ o g h p B F : M.Domain) (w s : Fin 22 → M.Domain),
      Il_bad_real_d I ω r D₀ R₀ o s ∧ Wc_ext_d D₀ R₀ ∧ Il_rank_num_d D₀ R₀ E S₀ g ∧
      Il_anchor0_d D₁ R₁ D₀ R₀ h ∧ Cp0_d D₁ D₀ B h F k ∧
      Wc_iso_d D₀ R₀ B F ∧ Rd_entry_d o p F ∧ Rt_tuple_d w p ∧ Il_bad_cols_d kp w ∧
      (∀ k, Rd_entry_d (s k) (w k) F) ∧ M.MemberSubset A₀ B ∧
      (M.mem ω A₀ → w 1 = ω) ∧ (M.mem L A₀ → w 2 = L) ∧ (M.mem C A₀ → w 3 = C) ∧
      (M.mem α A₀ → w 4 = α) ∧ (M.mem z A₀ → w 8 = z) ∧ (M.mem κ A₀ → w 9 = κ) ∧
      (M.mem J A₀ → w 10 = J) ∧ (M.mem i A₀ → w 17 = i) ∧ (M.mem a A₀ → w 18 = a) ∧
      (M.mem c A₀ → w 21 = c) := by
  obtain ⟨N,K,H',d',Y',S',j',b',f',new,root',steps',limits',id',dst',ij',ab',bad',tV,nV,kV,hV,bV,fV⟩ :=
    il_numeric_bad_l ZC hw diag linear zα empty root src κX JX kx th un steps limits sizeα sizeX
      ij id dst ab bad lim rank wV aV rV
  obtain ⟨D,W,A,U,B,hist,dU,wU,aU,uU,bU⟩ := il_history0_rank_l ZC hw new linear zα empty root' src
    κX JX kx th un steps' limits' sizeα sizeX prod ops codes lim rank wV cV aV tV nV kV hV νμ lim₀ rank₀
  let v : Fin 22 → M.Domain := fun k => [U₀,ω,L,C,α,T,N,K,z,κ,J,H',D,W,A,U,B,i,a,b',f',c].get k
  have cols : Il_bad_cols_d kp v :=
    ⟨zα,empty,root',end',(hist.bad_code_l Z end'.predecessor_mem ij' ab' id' dst').mpr bad'⟩
  have tr := v_transitive_l I rank
  have xV := (src.1.mem_l M tr rV).1
  have aa := (diag.elementary z i j c X R d Y S ij root id src dst).1.1.input_mem_of_pairMember ab
  have up := ZF.v_mono_l I Z rank₀ rank₁ (lim₁.1.transitive.memberSubset μθ)
  have up₀ := ZF.v_mono_l I Z rank rank₁ (lim₁.1.transitive.memberSubset (lim₁.1.transitive μ μθ ν νμ))
  have vV : ∀ k, M.mem (v k) V₁ := by
    refine Fin.cases (ZF.v_mem_l I Z rank₀ rank₁ μθ) (Fin.cases (up₀ ω wV) (Fin.cases (up₀ L lV) ?_))
    refine Fin.cases (up₀ C cV) (Fin.cases (up₀ α aV) (Fin.cases (up₀ T tV) ?_))
    refine Fin.cases (up₀ N nV) (Fin.cases (up₀ K kV) (Fin.cases (up₀ z (tr α aV z zα)) ?_))
    refine Fin.cases (up₀ κ (tr X xV κ κX)) (Fin.cases (up₀ J (tr X xV J JX)) (Fin.cases (up₀ H' hV) ?_))
    refine Fin.cases (up D dU) (Fin.cases (up W wU) (Fin.cases (up A aU) ?_))
    refine Fin.cases (up U uU) (Fin.cases (up B bU) (Fin.cases (up₀ i (tr α aV i end'.predecessor_mem)) ?_))
    refine Fin.cases (up₀ a (tr X xV a aa)) (Fin.cases (up₀ b' bV) (Fin.cases (up₀ f' fV) (Fin.cases (up₀ c rV) ?_)))
    exact fun k : Fin 0 => Fin.elim0 k
  obtain ⟨r,p,B,D₀,R₀,F,o,g,w,s,_,sub,_,iso,op,tuple,check,entries,fix,test,ext,hr⟩ :=
    il_bad_history_ranked_real_l ZC hw ref.transitive sizeA aA lim₁ rank₁ vV cols
  obtain ⟨n,num,_⟩ := hr.number_l kp ord
  obtain ⟨h,anchor,match'⟩ := il_anchor_exists_l kp ref iso sub
  exact ⟨r,D₀,R₀,o,n,h,p,B,F,w,s,test,ext,num,anchor,match',iso,op,tuple,check,entries,sub,
    fix 1,fix 2,fix 3,fix 4,fix 8,fix 9,fix 10,fix 17,fix 18,fix 21⟩

end YesMetaZFC.SetTheory.Pmax
