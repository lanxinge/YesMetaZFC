import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPairSolidity
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorBoundPullback
import YesMetaZFC.SetTheory.Ord.Code.Parity

/-! # 最早缺失对的末界必为极限
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R g P i x y a A n t h D q p v α E B Q : M.Domain}
variable {T W ρ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include Z hw

/-- 在末界之前加写 i，再以 i 结束。这个候选严格更早，
尽管它的有限参数反而长了一位。 -/
theoremₛ Rmp_first_d.insert_l (first : Rmp_first_d k ω ρ D h P a)
    (ia : M.mem i a) (wi : M.MemberSubset ω i) :
    ∃ Q, Rp_insert_d Q P i ∧ Rp_data_d D i Q h := by
  haveₛ⟨⟨⟨fin,sub,high⟩,oa,_,ar⟩,_⟩ := first.1
  obtainₛ Q,ins := ⟪P ∪ {i}⟫
  have lt x (xq : M.mem x Q) (xp : ¬ M.mem x P) := ((ins x).mp xq).resolve_left xp
  haveₛ⟨o,_,ow⟩ := hw.1.1
  have low := oa.transitive _ ia
  have ok : Rmp_valid_d k ω ρ Q i := by
    refine ⟨⟨⟨ZF.finite_insert_l I Z hw fin ins,?_,?_⟩,oa.mem ia,⟨o,wi _ ow⟩,
      fun _ t => ar _ (low _ t)⟩,wi⟩
    · exact fun x h => ((ins x).mp h).elim (sub x) (fun e => e.symm ▸ ar _ ia)
    intro x h y yi
    exact ((ins x).mp h).elim (fun xp => high x xp _ (low _ yi)) (fun e => e.symm ▸ yi)
  exact ⟨Q,rp_insert_l.mpr ins,first.2.2 _ _ ok (.inr
    ⟨fun x h => (ins x).mpr (.inl h),ia,fun x xq xp => (lt x xq xp).symm ▸ ia⟩)⟩

/-- 若 a 是后继 i+1，则扩充参数后的 i 上理论能恢复缺失的原表。
因此最早缺失对的末界必为极限。 -/
theoremₛ Rmp_first_d.limit_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n E ρ) (row : Rth_next_d k ω c X θ E ρ D)
    (first : Rmp_first_d k ω ρ D h P a) : M.IsLimitOrdinal a := by
  haveₛ⟨⟨⟨fin,sub,high⟩,ord,ne,ar⟩,wa⟩ := first.1
  refine ⟨ord,ne,fun i ia => Classical.byContradiction fun last => ?_⟩
  have next : M.SuccessorOf a i := by
    intro x
    constructor
    · intro xa
      rcases ord.compare_eq_l Z.1 xa ia with rfl | lt | gt
      · exact .inr (fun _ => Iff.rfl)
      · exact .inl lt
      exact (last ⟨x,xa,gt⟩).elim
    exact fun g => g.elim (ord.transitive _ ia x) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ ia)
  have wi : M.MemberSubset ω i := by
    intro x xw
    haveₛ⟨y,yw,xy⟩ := (hw.isLimitOrdinal k).2.2 x xw
    exact ((next _).mp (wa _ yw)).elim (fun h => (ord.mem ia).transitive _ h _ xy)
      (fun eq => (Z.1.eq_of_same_members y i eq) ▸ xy)
  haveₛ⟨_,_,_,lb,lu,hu,ux⟩ := layer.initial
  have rx : M.MemberSubset ρ X := fun _ v => ux _ ((hu _).mp v).1
  have lim := hu.nonempty_limit_l Z lb.1 lu ((hu _).mp layer.wide).1
  have ir := ar _ ia
  have wx := rx _ layer.wide
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  have at' := layer.theory.unfold_l.2.1.sub_l ot _ (oc_succ_in_lim_l k lim ir next)
  haveₛ⟨Q,ins,q,T,tag,hit⟩ := first.insert_l Z hw ia wi
  haveₛ⟨_,qx,tx,tab⟩ := row.read_l.mp hit
  have hx := (tag.mem_l M (ja_value_trans_l K lx) qx).2
  have Px := rd_finite_mem_l Z hw cl.1 wx fin (fun _ v => rx _ (sub _ v))
  haveₛ⟨p,px,key⟩ := cl.1.pair_l k Px hx
  have pop := rsu_pop_l.mpr ⟨Q,P,h,tag,key,ins,fun x xp => high _ xp _ ia⟩
  haveₛ⟨W,full⟩ := rth_positive_exists_l Z hw c X E ρ a p
  have wX := tab.successor_l Z hw oa lx hs cl layer ir wi next px qx pop tx full
  exact first.2.1 ⟨p,W,key,row.read_l.mpr ⟨at',px,wX,full⟩⟩

end YesMetaZFC.SetTheory.InnerModel
