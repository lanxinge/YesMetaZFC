import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteOperations
import YesMetaZFC.SetTheory.FinitaryRanks

/-! # 运算表的有界证书

一个程序行至多引用两张直接前驱图。记录推导秩后，只用有界式即可检查
每行的来源和整表的闭性；最小性由推导秩下降给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω b U W Y L H P B R i F : M.Domain}

section
variable (e : Extensional M)
set_predicate Ra_op_reason_d / ra_op_reason_m (ω b U W Y L H x D) in M using e :=
  ⟪∃ i ∈ ω, ∃ F ∈ Y, kpair0_sat_l(x,i,F) ∧ Fn0_d(W,W,F) ∧ Ra_op_rule_d(b,U,W,Y,L,H,D,i,F)⟫

set_predicate Ra_op_cert_d / ra_op_cert_m (ω b U W Y L H P B R) in M using e :=
  ⟪Ra_op_closed_d(ω,b,U,W,Y,L,H,P) ∧
    (∀ x ∈ P, ∃ i ∈ ω, rd_entry0_sat_l(x,i,R)) ∧
    ∀ x ∈ P, ∀ i ∈ ω, rd_entry0_sat_l(x,i,R) → ∃ D ∈ B, D ⊆ P ∧
      (∀ y ∈ D, ∃ j ∈ i, rd_entry0_sat_l(y,j,R)) ∧ Ra_op_reason_d(ω,b,U,W,Y,L,H,x,D)⟫
end

theoremₛ ra_op_reason_delta_l {n} (ω b U W Y L H x D : Term n) :
    (ra_op_reason_m ω b U W Y L H x D).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (fn0_delta_l ..) (ra_op_rule_delta_l ..))))

theoremₛ ra_op_cert_delta_l {n} (ω b U W Y L H P B R : Term n) :
    (ra_op_cert_m ω b U W Y L H P B R).IsDelta0 :=
  .conj (ra_op_closed_delta_l ..) (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (.conj (.atom ..)
      (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (ra_op_reason_delta_l ..))))))))

private theoremₛ ra_op_compact_l : Fc_compact_d M (Ra_op_reason_d ω b U W Y L H) := by
  rintro x C ⟨n,nw,F,fy,tag,fn,rule⟩
  suffices ∃ s : List M.Domain, (∀ y ∈ s, M.mem y C) ∧
      ∀ D, (∀ y ∈ s, M.mem y D) → Ra_op_rule_d b U W Y L H D n F by
    obtain_dep ⟨s,sc,run⟩ := this
    exact ⟨s,sc,fun D sd => ⟨n,nw,F,fy,tag,fn,run D sd⟩⟩
  rcases rule with h | h | h | h | ⟨A,ay,⟨p,ta,pc⟩,op⟩ | ⟨j,jn,op⟩
  · exact ⟨[],by simp,fun _ _ => .inl h⟩
  · exact ⟨[],by simp,fun _ _ => .inr (.inl h)⟩
  · exact ⟨[],by simp,fun _ _ => .inr (.inr (.inl h))⟩
  · exact ⟨[],by simp,fun _ _ => .inr (.inr (.inr (.inl h)))⟩
  · rcases op with q | r | ⟨G,gy,⟨v,tg,vc⟩,two⟩
    · exact ⟨[p],by simpa using pc,fun _ a => .inr (.inr (.inr (.inr
        (.inl ⟨A,ay,⟨p,ta,a p (by simp)⟩,.inl q⟩))))⟩
    · exact ⟨[p],by simpa using pc,fun _ a => .inr (.inr (.inr (.inr
        (.inl ⟨A,ay,⟨p,ta,a p (by simp)⟩,.inr (.inl r)⟩))))⟩
    · exact ⟨[p,v],by simp [pc,vc],fun _ a => .inr (.inr (.inr (.inr
        (.inl ⟨A,ay,⟨p,ta,a p (by simp)⟩,.inr (.inr ⟨G,gy,⟨v,tg,a v (by simp)⟩,two⟩)⟩))))⟩
  · rcases op with ⟨p,t,pc⟩ | ⟨A,ay,⟨p,t,pc⟩,win⟩
    · exact ⟨[p],by simpa using pc,fun _ a => .inr (.inr (.inr (.inr
        (.inr ⟨j,jn,.inl ⟨p,t,a p (by simp)⟩⟩))))⟩
    · exact ⟨[p],by simpa using pc,fun _ a => .inr (.inr (.inr (.inr
        (.inr ⟨j,jn,.inr ⟨A,ay,⟨p,t,a p (by simp)⟩,win⟩⟩))))⟩

variable (Z : M.Models ZF) (hw : M.IsOmega ω)

private theoremₛ ra_op_least_l (e : Extensional M) (ops : Ra_finite_ops_d ω b U W Y L H P)
    (cl : Ra_op_closed_d ω b U W Y L H B) : M.MemberSubset P B := by
  intro x xp
  obtain_dep ⟨n,_,F,_,t⟩ := ops.1 x xp
  obtain_dep ⟨p,v,pb⟩ := ((ops.2 n F).mp ⟨x,t,xp⟩).2.2.2 B cl
  exact kpair_unique_l M e v t ▸ pb

include Z hw

theoremₛ Ra_finite_ops_d.cert_l (ops : Ra_finite_ops_d ω b U W Y L H P) :
    ∃ B R, Ra_op_cert_d ω b U W Y L H P B R := by
  let φ : BinarySchema 7 := ⟨closedₛ ra_op_reason_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [ω,b,U,W,Y,L,H].get i,fun _ => ω⟩
  have sat x D : φ.denote ρ x D ↔ Ra_op_reason_d ω b U W Y L H x D := readₛ ra_op_reason_sat_l Z.1 ..
  suffices ∃ B R, Fc_rank_d ω P B R (Ra_op_reason_d ω b U W Y L H) by
    obtain_dep ⟨B,R,rank⟩ := this
    exact ⟨B,R,ops.closed_l,rank⟩
  apply fc_rank_l Z hw φ ρ _ sat ra_op_compact_l
  intro C cp run
  apply ra_op_least_l Z.1 ops
  intro n nw F fy fn rule
  obtain_dep ⟨x,t,xp⟩ := ops.closed_l n nw F fy fn (rule.mono_l (by
    rintro _ _ ⟨y,tag,yc⟩
    exact ⟨y,tag,cp _ yc⟩))
  exact ⟨x,t,run x xp ⟨n,nw,F,fy,t,fn,rule⟩⟩

theoremₛ Ra_op_cert_d.ops_l (c : Ra_op_cert_d ω b U W Y L H P B R) :
    Ra_finite_ops_d ω b U W Y L H P := by
  obtain_dep ⟨Q,q⟩ := ra_finite_ops_l Z ω b U W Y L H
  have rank : Fc_rank_d ω P B R (Ra_op_reason_d ω b U W Y L H) := c.2
  have pq : M.MemberSubset P Q := by
    apply rank.sound_l Z hw
    rintro x D _ dq ⟨i,iw,F,fy,tag,fn,step⟩
    obtain_dep ⟨y,t,yq⟩ := q.closed_l i iw F fy fn (step.mono_l (by
      rintro _ _ ⟨r,u,rd⟩
      exact ⟨r,u,dq r rd⟩))
    exact kpair_unique_l M Z.1 t tag ▸ yq
  exact Z.1.eq_of_same_members Q P (fun x => ⟨ra_op_least_l Z.1 q c.1 x,pq x⟩) ▸ q

end YesMetaZFC.SetTheory.InnerModel
