import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRecursionSyntax

/-! # 从实际递归前缀读写原模型图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

section
variable {ω γ T Q G V z κ J c m D α H : M.Domain}

/-- 递归值读出的阶段由实际定义域唯一决定。旧列包含和新边证书随同一记录返回。 -/
theorem il_lift_read_l (seq : M.IsRecursiveSequence I (Il_lift_next_d Z ω γ T Q G V z κ J c m D) H α)
    {i r : M.Domain} (ir : Rd_entry_d i r H) :
    ∃ P, M.IsRestrictionOf I P H i ∧ ∃ v : Fin 8 → M.Domain, Il_lift_row_d Z ω T Q G i r v ∧
      (∀ j s, Rd_entry_d j s P → ∀ u : Fin 8 → M.Domain, Rt_tuple_d u s →
        ∀ a : Fin 6, M.MemberSubset (u (Fin.natAdd 2 a)) (v (Fin.natAdd 2 a))) ∧
      (i = z → Il_lift_root_d z c m D v) ∧
      (∀ k, M.SuccessorOf i k → Il_lift_succ_d Z ω z κ J V i k v) ∧
      (M.IsLimitOrdinal i → Il_lift_lim_d Z i v) := by
  have hi := (seq.1.2.2 i).mpr ⟨r,ir⟩
  obtain ⟨P,rest,j,jγ,oj,fp,dp,v,row,keep,root,succ,lim⟩ := seq.2 i hi r ir
  have eq := Z.1.eq_of_same_members j i (fun x => (dp x).trans ((seq.1.restriction hi rest).2.2 x).symm)
  subst j
  exact ⟨P,rest,v,row,fun j s js u us => keep j s js u us,root,succ,lim⟩

/-- 已服从递归规则的任意初段自动给出实际历史。所有早期记录仍逐项等于固定输入的对应限制。 -/
theorem il_lift_prefix_l (fixed : It_diagram_d I ω γ T Q G) (inside : M.MemberSubset α γ)
    (seq : M.IsRecursiveSequence I (Il_lift_next_d Z ω γ T Q G V z κ J c m D) H α) :
    Il_input_prefix_d Z ω T Q G α H := by
  obtain ⟨U,order,sub,ord⟩ := il_order_prefix_l Z fixed.order seq.1.1 inside
  obtain ⟨A,B,small,_,_,mdl,maps⟩ := il_diagram_prefix_l Z fixed inside order sub ord
  refine ⟨U,A,B,small,⟨seq.1.2.1,seq.1.2.2,?_,?_⟩,fun i j => (ord i j).trans and_comm,mdl,maps⟩
  · intro i r ir
    obtain ⟨P,rest,v,⟨code,len,⟨sm,lg,pair⟩,cmp,rows,arrows⟩,_,_,_,_⟩ := il_lift_read_l Z seq ir
    have hi := (seq.1.2.2 i).mpr ⟨r,ir⟩
    have inc j (hj : M.mem j (v 0)) : M.mem j α :=
      ((len j).mp hj).elim (seq.1.1.transitive i hi j)
        (fun h => (Z.1.eq_of_same_members j i h).symm ▸ hi)
    exact ⟨v,code,len,⟨inc,fun j k => (cmp j k).trans
      ((and_congr_right fun hk => ((ord j k).trans (and_iff_left (inc k hk))).symm).trans and_comm),sm,lg,pair⟩,
      fun j x => (rows j x).trans (and_congr_right fun hj => ((mdl j x).trans (and_iff_right (inc j hj))).symm),
      fun j k f => (arrows j k f).trans (and_congr_right fun hk => ((maps j k f).trans (and_iff_right (inc k hk))).symm)⟩
  · intro i j r s u v ij ir js cu cv
    obtain ⟨P,rest,w,row,keep,_,_,_⟩ := il_lift_read_l Z seq js
    have eq := rt_tuple_inj_l row.1 cv
    exact eq ▸ keep i r ((rest.2 i r).mpr ⟨ij,ir⟩) u cu

end

/-- 将实际追加的最后一个记录写成递归算子的一步证书。 -/
theorem il_lift_write_l {ω γ T Q G V z κ J c m D i H H' r : M.Domain} {v : Fin 8 → M.Domain}
    (hi : M.mem i γ) (old : M.IsSequenceOfLength I H i)
    (pre : Il_input_prefix_d Z ω T Q G (v 0) H')
    (len : M.SuccessorOf (v 0) i) (code : Rt_tuple_d v r) (ir : Rd_entry_d i r H')
    (inc : M.MemberSubset H H')
    (root : i = z → Il_lift_root_d z c m D v)
    (succ : ∀ k, M.SuccessorOf i k → Il_lift_succ_d Z ω z κ J V i k v)
    (lim : M.IsLimitOrdinal i → Il_lift_lim_d Z i v) :
    Il_lift_next_d Z ω γ T Q G V z κ J c m D H r := by
  obtain ⟨U,A,B,small,seq,order,mdl,maps⟩ := pre
  obtain ⟨s,w,is,cs,e₀,e₁,e₂,e₃,fr,keep⟩ := seq.last_l Z small len
  have eq := seq.function.2 i s r is ir
  subst s
  have eq := rt_tuple_inj_l cs code
  subst w
  refine ⟨i,hi,old.1,old.2.1,old.2.2,v,⟨code,len,⟨fr.small,fr.large,fr.pair⟩,?_,?_,?_⟩,?_,root,succ,lim⟩
  · change ∀ k j, Rd_entry_d k j (v 1) ↔ M.mem j (v 0) ∧ Rd_entry_d k j T
    rw [e₁]
    exact order
  · change ∀ j a, Rd_entry_d j a (v 2) ↔ M.mem j (v 0) ∧ Rd_entry_d j a Q
    rw [e₂]
    exact mdl
  · change ∀ k j f, It_map_d (v 3) k j f ↔ M.mem j (v 0) ∧ It_map_d G k j f
    rw [e₃]
    exact maps
  · intro j s js u us
    obtain ⟨p,pp,hp⟩ := js
    exact keep j s u ⟨p,pp,inc p hp⟩ us

end YesMetaZFC.SetTheory.Pmax
