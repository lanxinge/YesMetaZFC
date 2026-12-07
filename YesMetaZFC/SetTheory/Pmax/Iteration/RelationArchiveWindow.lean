import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryNumericRank
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRankBound
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAnchor
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveCollapse

section _merged_0_RelationHistoryFixedRank
/-! # 从原坏窗口构造带共同秩界的单实数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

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
  obtain_dep ⟨N,K,H',d',Y',S',j',b',f',new,root',steps',limits',id',dst',ij',ab',bad',tV,nV,kV,hV,bV,fV⟩ :=
    il_numeric_bad_l ZC hw diag linear zα empty root src κX JX kx th un steps limits sizeα sizeX
      ij id dst ab bad lim rank wV aV rV
  obtain_dep ⟨D,W,A,U,B,hist,dU,wU,aU,uU,bU⟩ := il_history0_rank_l ZC hw new linear zα empty root' src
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
  obtain_dep ⟨r,p,B,D₀,R₀,F,o,g,w,s,_,sub,_,iso,op,tuple,check,entries,fix,test,ext,hr⟩ :=
    il_bad_history_ranked_real_l ZC hw ref.transitive sizeA aA lim₁ rank₁ vV cols
  obtain_dep ⟨n,num,_⟩ := hr.number_l kp ord
  obtain_dep ⟨h,anchor,match'⟩ := il_anchor_exists_l kp ref iso sub
  exact_pack ⟨r,D₀,R₀,o,n,h,p,B,F,w,s,test,ext,num,anchor,match',iso,op,tuple,check,entries,sub,
    fix 1,fix 2,fix 3,fix 4,fix 8,fix 9,fix 10,fix 17,fix 18,fix 21⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryFixedRank

section _merged_1_RelationArchiveWindow
/-! # 原坏窗口满足使用原集合值的档案谓词 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u v
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

noncomputable def il_archive_window_slots_m {A : Type v} (ω L C α z κ J i a c : A) : List (Fin 22 × A) :=
  [(1,ω),(2,L),(3,C),(4,α),(8,z),(9,κ),(10,J),(17,i),(18,a),(21,c)]

/-- 固定秩预算下的实际坏窗口产生完整档案。固定原根、阶段长、被追踪的根值
    及其余输入的实际集合值进入同一个档案谓词。 -/
theorem il_bad_window_param_archive_l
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
    (ew : M.MemberSubset E ω) (dω : M.MemberSubset D₁ ω)
    (ord : Wc_iso_d E S₀ θ e) (ref : Wc_iso_d D₁ R₁ A₀ k)
    (sizeA : M.CardinalLessOrEqual I A₀ ω) (aA : M.MemberSubset A₀ V₁)
    (want : List (Fin 22 × M.Domain))
    (fixed : ∀ q ∈ want, q ∈ il_archive_window_slots_m ω L C α z κ J i a c ∧ M.mem q.2 A₀) :
    Il_param_archive_d I ω P θ A₀ want := by
  obtain_dep ⟨r,D₀,R₀,o,F,H',p,B,K,w,v,test,ext,rank',match',cp,iso,_,_,_,read,_,
    h₁,h₂,h₃,h₄,h₈,h₉,h₁₀,h₁₇,h₁₈,h₂₁⟩ :=
    il_bad_window_ranked_real_l ZC hw diag linear zα empty root src κX JX kx th un steps limits sizeα sizeX
      prod ops codes end' ij id dst ab bad lim rank wV lV cV aV rV νμ lim₀ rank₀ μθ lim₁ rank₁ ord ref sizeA aA
  have slots : ∀ q ∈ il_archive_window_slots_m ω L C α z κ J i a c, M.mem q.2 A₀ → w q.1 = q.2 := by
    simp only [il_archive_window_slots_m,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact_pack ⟨h₁,h₂,h₃,h₄,h₈,h₉,h₁₀,h₁₇,h₁₈,h₂₁⟩
  exact il_param_archive_of_real_l kp test prod ew dω ord ref rank' ext match' iso cp read want
    (fun q hq => ⟨(fixed q hq).2,slots q (fixed q hq).1 (fixed q hq).2⟩)

/-- 指定根码和窗口值的实际原史。保留后继滤子、原末腿和整条下降函数。 -/
noncomputable def Il_bad_window_d (zF : M.Models ZF) (ω α z κ J i a c : M.Domain) : Prop :=
  ∃ T Q G H b Y S j y f, It_diagram_d (kp_pair_l (ZF.modelsKP zF)) ω α T Q G ∧
    (∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T) ∧
    M.mem z α ∧ (∀ x, ¬ M.mem x z) ∧ Rd_entry_d z c Q ∧
    Il_input_successors_d zF ω α Q G z κ J H ∧ Il_input_limits_d zF α Q G ∧
    M.SuccessorOf α i ∧ It_map_d G z i j ∧ Rd_entry_d i b Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP zF)) b Y S ∧
    Rd_entry_d a y j ∧ Il_descent0_d ω Y S y f

/-- 有界坏历史的全部固定值可直接回读，无需先选它的数字编号。 -/
theorem il_bad_cols_window_l (Z₀ : M.Models ZF) {ω L C P α z κ J i a c X R : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d (kp_pair_l (ZF.modelsKP Z₀)) c X R)
    (kx : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z₀)) (R := R) src.2.1).Models KP)
    (prod : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z₀)) P ω ω)
    (ops : M.IsCartesianProduct (kp_pair_l (ZF.modelsKP Z₀)) L ω P) (codes : Scode_d (kp_pair_l (ZF.modelsKP Z₀)) ω C)
    (w : Fin 22 → M.Domain) (cols : Il_bad_cols_d (ZF.modelsKP Z₀) w)
    (agree : ∀ q ∈ il_archive_window_slots_m ω L C α z κ J i a c, w q.1 = q.2) :
    Il_bad_window_d Z₀ ω α z κ J i a c := by
  let kp₀ := ZF.modelsKP Z₀
  have same : w 1 = ω ∧ w 2 = L ∧ w 3 = C ∧ w 4 = α ∧ w 8 = z ∧
      w 9 = κ ∧ w 10 = J ∧ w 17 = i ∧ w 18 = a ∧ w 21 = c := by
    simpa only [il_archive_window_slots_m,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
      using agree
  obtain_dep ⟨h₁,h₂,h₃,h₄,h₈,h₉,h₁₀,h₁₇,h₁₈,h₂₁⟩ := same
  obtain_dep ⟨zα,empty,root,end',hist⟩ := cols
  change M.mem (w 8) (w 4) at zα
  change (∀ x, ¬ M.mem x (w 8)) at empty
  change Rd_entry_d (w 8) (w 21) (w 6) at root
  change M.SuccessorOf (w 4) (w 17) at end'
  change Il_history_bad0_d kp₀ (w 0) (w 1) (w 2) (w 3) (w 4) (w 5) (w 6) (w 7) (w 8)
    (w 9) (w 10) (w 11) (w 12) (w 13) (w 14) (w 15) (w 16) (w 17) (w 18) (w 19) (w 20) at hist
  rw [h₄,h₈] at zα
  rw [h₈] at empty
  rw [h₈,h₂₁] at root
  rw [h₄,h₁₇] at end'
  rw [h₁,h₂,h₃,h₄,h₈,h₉,h₁₀,h₁₇,h₁₈] at hist
  obtain_dep ⟨hist,_,j,_,b,_,Y,_,S,_,edge,ab,ib,dst,down⟩ := hist
  obtain_dep ⟨diag,lin,steps,lim⟩ := hist.read_l Z₀ hw root src kx prod ops codes
  exact_pack ⟨w 5,w 6,w 7,w 11,b,Y,S,j,w 19,w 20,diag,lin,zα,empty,root,steps,lim,end',
    it_map0_iff_l.mp edge,ib,(smdl0_iff_l kp₀).mp dst,ab,down⟩

/-- 原根和语法表固定后，档案存在精确等价于一条实际坏历史。
    根载体和长度的可数性来自同一传递锚的实际数字副本。 -/
theorem il_bad_window_archive_iff_l
    {ω L C P α z c X R κ J i a ν μ θ V U W A E S e D T k : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (κX : M.mem κ X) (JX : M.mem J X)
    (kx : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (un : Sc_uniform_d I ω X R κ)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (lim : M.IsLimitOrdinal ν) (rV : V_d I ν V) (aV : M.mem A V)
    (νμ : M.mem ν μ) (lim' : M.IsLimitOrdinal μ) (rU : V_d I μ U)
    (μθ : M.mem μ θ) (lim'' : M.IsLimitOrdinal θ) (rW : V_d I θ W)
    (ew : M.MemberSubset E ω) (ord : Wc_iso_d E S θ e)
    (dw : M.MemberSubset D ω) (ref : Wc_iso_d D T A k)
    (fixed : ∀ q ∈ il_archive_window_slots_m ω L C α z κ J i a c, M.mem q.2 A) :
    Il_param_archive_d I ω P θ A (il_archive_window_slots_m ω L C α z κ J i a c) ↔
      Il_bad_window_d Z ω α z κ J i a c := by
  constructor
  · intro archive
    obtain_dep ⟨B,p,w,_,_,_,_,_,cols,agree⟩ := il_param_archive_collapse_l kp (ZF.separates_l Z) archive
    exact il_bad_cols_window_l Z hw src kx prod ops codes w cols agree
  · rintro ⟨T,Q,G,H,b,Y,S,j,y,f,diag,linear,zα,empty,root,steps,limits,end',ij,ib,dst,ay,bad⟩
    let w := il_archive_window_slots_m ω L C α z κ J i a c
    have ωA := fixed (1,ω) (by simp [il_archive_window_slots_m])
    have lA := fixed (2,L) (by simp [il_archive_window_slots_m])
    have cA := fixed (3,C) (by simp [il_archive_window_slots_m])
    have αA := fixed (4,α) (by simp [il_archive_window_slots_m])
    have rA := fixed (21,c) (by simp [il_archive_window_slots_m])
    have trV := v_transitive_l I rV
    have AtoW := ZF.v_mono_l I Z rV rW
      (lim''.1.transitive.memberSubset (lim''.1.transitive μ μθ ν νμ))
    have xA := (src.1.mem_l M ref.transitive rA).1
    obtain_dep ⟨g,fromA,_⟩ := ZF.exists_inverseBijectionWithPairs Z I (ref.bijection_l kp)
    have countA : M.IsSetInjectionFromTo I g A ω := ⟨fromA.1.1.mono_target_l I dw,fromA.1.2⟩
    have sizeA : M.CardinalLessOrEqual I A ω := ⟨g,countA⟩
    have size {B} (h : M.MemberSubset B A) : M.CardinalLessOrEqual I B ω := by
      obtain_dep ⟨l,inc⟩ := ZF.exists_inclusionInjection Z I h
      exact ZF.exists_compositionInjection Z I inc countA
    exact il_bad_window_param_archive_l ZC hw diag linear zα empty root src κX JX kx th un steps limits
      (size (ref.transitive α αA)) (size (ref.transitive X xA)) prod ops codes end' ij ib dst ay bad
      lim rV (trV A aV ω ωA) (trV A aV L lA) (trV A aV C cA) (trV A aV α αA) (trV A aV c rA)
      νμ lim' rU μθ lim'' rW ew dw ord ref sizeA (v_transitive_l I rW A (AtoW A aV))
      w (fun q hq => ⟨hq,fixed q hq⟩)

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationArchiveWindow
