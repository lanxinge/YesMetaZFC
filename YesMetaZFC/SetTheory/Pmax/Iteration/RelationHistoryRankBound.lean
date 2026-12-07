import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryCheck
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryArchiveRank

/-! # 两个固定极限秩层统一界定全长档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

section
variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private theorem archive_arrow_rank_l {S ω L C α Q G r p ν V : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V)
    (wV : M.mem ω V) (cV : M.mem C V) (aV : M.mem α V) (qV : M.mem Q V) (gV : M.mem G V)
    (h : Il_history_arrow0_d kp S ω L C α Q G r p) : M.mem p V := by
  obtain_dep ⟨i,_,j,_,c,_,X,_,R,_,d,_,Y,_,T,_,f,_,J,_,K,_,F,_,U,_,tuple,iα,jα,_,ic,jd,src,dst,rf,test⟩ := h
  have tr := v_transitive_l I rank
  have c₀ := (rd_entry_transitive_l tr qV ic).2
  have d₀ := (rd_entry_transitive_l tr qV jd).2
  obtain_dep ⟨xV,rV⟩ := src.1.mem_l M tr c₀
  obtain_dep ⟨yV,tV⟩ := dst.1.mem_l M tr d₀
  obtain_dep ⟨jV,kV,fV,uV⟩ := test.rank_l Z hw lim rank wV cV xV yV
  apply rt_tuple_rank_l Z lim rank (v := fun k => [i,j,c,X,R,d,Y,T,f,J,K,F,U].get k) ?_ tuple
  refine Fin.cases (tr α aV i iα) (Fin.cases (tr α aV j jα) (Fin.cases c₀ (Fin.cases xV (Fin.cases rV ?_))))
  refine Fin.cases d₀ (Fin.cases yV (Fin.cases tV (Fin.cases ((rd_entry_transitive_l tr gV rf).2) ?_)))
  refine Fin.cases jV (Fin.cases kV (Fin.cases fV (Fin.cases uV ?_)))
  exact fun k : Fin 0 => Fin.elim0 k

private theorem archive_successor_rank_l {S ω L C Q G z κ J H i p ν V : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V)
    (wV : M.mem ω V) (cV : M.mem C V) (qV : M.mem Q V)
    (h : Il_history_record0_d kp S ω L C Q G z κ J H i p) : M.mem p V := by
  obtain_dep ⟨k,_,g,_,j,_,d,_,J',_,a,_,X,_,R,_,b,_,Y,_,T,_,f,_,_,_,_,_,_,ka,src,ib,_,rec⟩ := h
  have tr := v_transitive_l I rank
  have xV := (src.1.mem_l M tr (rd_entry_transitive_l tr qV ka).2).1
  have yV := (rec.target_l.1.mem_l M tr (rd_entry_transitive_l tr qV ib).2).1
  exact rec.rank_l Z hw lim rank wV cV xV yV

end

variable (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "kp" => ZF.modelsKP (ZFC.models_zf_l ZC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 若原数据处于较低极限层，则全部实际档案记录都在该层内。
    大一层的极限秩统一界定两个档案表，并直接作为检验的传递支撑。 -/
theorem il_history0_rank_l {ω L C P α T Q G z c X R κ J H ν μ V U₀ : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G)
    (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (hz : M.mem z α) (empty : ∀ x, ¬ M.mem x z)
    (root : Rd_entry_d z c Q) (src : Smdl_d I c X R) (κX : M.mem κ X) (JX : M.mem J X)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (theory : Sc_theory_d I ω X R) (uniform : Sc_uniform_d I ω X R κ)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (sizeα : M.CardinalLessOrEqual I α ω) (sizeX : M.CardinalLessOrEqual I X ω)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V)
    (wV : M.mem ω V) (cV : M.mem C V) (aV : M.mem α V) (tV : M.mem T V)
    (qV : M.mem Q V) (gV : M.mem G V) (hV : M.mem H V)
    (νμ : M.mem ν μ) (lim' : M.IsLimitOrdinal μ) (rank' : V_d I μ U₀) :
    ∃ D W A U B, Il_history0_d kp U₀ ω L C α T Q G z κ J H D W A U B ∧
      M.mem D U₀ ∧ M.mem W U₀ ∧ M.mem A U₀ ∧ M.mem U U₀ ∧ M.mem B U₀ := by
  obtain_dep ⟨S,D,W,A,U,B,rA,rB,_,_,hist,check⟩ := il_history0_l ZC hw diag linear hz empty root src
    κX JX kX theory uniform steps limits sizeα sizeX prod ops codes
  obtain_dep ⟨_,_,_,_,_,_,dh,sh,_⟩ := hist
  have ah := dh.2
  have wSub : M.MemberSubset W V := by
    intro p hp
    obtain_dep ⟨i,ip⟩ := (rA p).mp hp
    have id := (sh.2.2.1.bound_l ip).1
    exact archive_successor_rank_l Z hw lim rank wV cV qV (sh.2.2.2.2 i id p hp ip)
  have uSub : M.MemberSubset U V := by
    intro p hp
    obtain_dep ⟨r,rp⟩ := (rB p).mp hp
    have rt := (ah.1.bound_l rp).1
    exact archive_arrow_rank_l Z hw lim rank wV cV aV qV gV (ah.2.2 r rt p hp rp)
  have low := ZF.v_mono_l I Z rank rank' (lim'.1.transitive.memberSubset νμ)
  have vU := ZF.v_mem_l I Z rank rank' νμ
  have dU := v_subset_mem_l I rank' (low α aV) sh.1
  have wU := v_subset_mem_l I rank' vU wSub
  have uU := v_subset_mem_l I rank' vU uSub
  exact_pack ⟨D,W,A,U,B,check U₀ (v_transitive_l I rank') (low Q qV) (low G gV) (low H hV)
    (fun p hp => low p (wSub p hp)) (fun p hp => low p (uSub p hp)),dU,wU,
    il_fn0_rank_l Z lim' rank' dU wU sh.2.2.1,uU,il_fn0_rank_l Z lim' rank' (low T tV) uU ah.1⟩

end YesMetaZFC.SetTheory.Pmax
