import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorRecord
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 规范后继档案的全部列落在同一原极限秩层中 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem il_fn0_rank_l {ν V A B f : M.Domain} (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V)
    (aV : M.mem A V) (bV : M.mem B V) (fn : Fn0_d A B f) : M.mem f V := by
  obtain_dep ⟨X,xV,ax,bx⟩ := v_joint_bound_l I rank aV bV
  exact v_relation_mem_l I rank lim xV (fun p hp => by
    obtain_dep ⟨a,ha,b,hb,pair⟩ := fn.1 p hp
    exact ⟨a,ax a ha,b,bx b hb,pair⟩)

theorem rt_tuple_rank_l {n : Nat} {ν V p : M.Domain} {v : Fin (n+1) → M.Domain}
    (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V) (cols : ∀ i, M.mem (v i) V) (code : Rt_tuple_d v p) : M.mem p V := by
  induction n generalizing p with
  | zero => exact code ▸ cols 0
  | succ n ih =>
    obtain_dep ⟨q,pair,rest⟩ := code
    exact ZF.v_kpair_mem_l Z lim rank (cols 0) (ih (fun i => cols i.succ) rest) pair

/-- 规范坐标属于原行，代表是坐标到原行的函数，商点是代表族的实际子集。
    这些限界及两份真值表的载体限界一起控制整个后继记录的秩。 -/
theorem Il_succ_record0_d.rank_l {ω L C X R κ J H a₀ B₀ T₀ j₀ p S ν V : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ν) (rank : V_d I ν V)
    (wV : M.mem ω V) (cV : M.mem C V) (xV : M.mem X V) (bV : M.mem B₀ V)
    (h : Il_succ_record0_d kp S p ω L C X R κ J H a₀ B₀ T₀ j₀) : M.mem p V := by
  obtain_dep ⟨v,_,code,sub,_,_,gen,data,_,chart,rename,_,_⟩ := h
  have dV := v_subset_mem_l I rank xV sub
  obtain_dep ⟨ft,_,_,sets,ul,_,_,model,fj,_⟩ := data
  have m := (rp_model0_iff_l kp).mp model
  obtain_dep ⟨P,pow⟩ := ZF.exists_powerSet Z (v 1)
  have pV := v_power_mem_l I rank lim dV pow
  have admissible : M.MemberSubset (v 3) P := by
    intro A hA
    have ⟨_,_,tr⟩ := (sets.1 A hA)
    exact (pow A).mpr tr.1
  have aV := v_subset_mem_l I rank pV admissible
  have uV := v_subset_mem_l I rank pV (fun B hB => admissible B ((rul0_iff_l.mp ul).admissible B hB))
  obtain_dep ⟨D,DV,dx,xx⟩ := v_joint_bound_l I rank dV xV
  have gV := v_relations_mem_l I rank lim DV (fun f hf q hq => by
    obtain_dep ⟨x,hx,y,hy,xy⟩ := (m.map.functions f hf).1 q hq
    exact ⟨x,dx x hx,y,xx y hy,xy⟩)
  obtain_dep ⟨Q,qpow⟩ := ZF.exists_powerSet Z (v 6)
  have zV := v_subset_mem_l I rank (v_power_mem_l I rank lim gV qpow) (fun a ha =>
    (qpow a).mpr (fun f hf => m.map.member_family_l I ha hf))
  have rV := v_relation_mem_l I rank lim zV (fun p hp => by
    obtain_dep ⟨x,y,xy⟩ := m.code.2.2.1 p hp
    have ⟨hx,hy⟩ := m.code.2.2.2 x y ⟨p,xy,hp⟩
    exact ⟨x,hx,y,hy,xy⟩)
  have c₀V := ZF.v_kpair_mem_l Z lim rank zV rV m.code.1
  have prV := il_fn0_rank_l Z lim rank gV zV (fn0_of_function_l kp m.map.projection)
  obtain_dep ⟨jV,kV,tV,u₀V⟩ := chart.rank_l Z hw lim rank wV cV xV zV
  obtain_dep ⟨j'V,k'V,t'V,u'V⟩ := rename.rank_l Z hw lim rank wV cV zV bV
  apply rt_tuple_rank_l Z lim rank (v := v) ?_ code
  refine Fin.cases (v_transitive_l I rank X xV _ gen.1) ?_
  refine Fin.cases dV (Fin.cases (il_fn0_rank_l Z lim rank dV xV ft) ?_)
  refine Fin.cases aV (Fin.cases uV (Fin.cases c₀V ?_))
  refine Fin.cases gV (Fin.cases prV (Fin.cases zV (Fin.cases rV ?_)))
  refine Fin.cases (il_fn0_rank_l Z lim rank xV zV fj) (Fin.cases (il_fn0_rank_l Z lim rank zV bV rename.2.2.1) ?_)
  refine Fin.cases jV (Fin.cases kV (Fin.cases tV (Fin.cases u₀V ?_)))
  refine Fin.cases j'V (Fin.cases k'V (Fin.cases t'V (Fin.cases u'V ?_)))
  exact fun i : Fin 0 => Fin.elim0 i

end YesMetaZFC.SetTheory.Pmax
