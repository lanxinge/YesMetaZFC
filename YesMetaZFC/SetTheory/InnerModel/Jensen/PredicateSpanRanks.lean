import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredSpan
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOperationRanks

/-! # 程序壳的有界生成证书

除了三类种子，生成一步只需一个已有实参或基本运算的三个实参。
校验时所见的程序图、临界点和输出值各有确定的集合界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω b J W Y L H P n s q N C B R : M.Domain}

section
variable (k : M.Models KP)
set_predicate Ra_span_reason_d / ra_span_reason_m (ω Y P n s q N x D) in M using k,k.1 :=
  ⟪x ∈ s ∨ Formula.satisfies_extensionalEq_iff_eq(x,q) ∨ (∃ j ∈ ω, rd_entry0_sat_l(j,x,N)) ∨ rd_value_sat_l(D,x) ∨
    (∃ F ∈ Y, rd_entry0_sat_l(n,F,P) ∧ ∃ y ∈ D, rd_entry0_sat_l(y,x,F))⟫

set_predicate Ra_span_cert_d / ra_span_cert_m (ω b W Y P n s q N C B R) in M using k,k.1 :=
  ⟪s ⊆ C ∧ q ∈ C ∧ (∀ j ∈ ω, ∀ z ∈ b, rd_entry0_sat_l(j,z,N) → z ∈ C) ∧
    C ⊆ W ∧ rd_closed_sat_l(C) ∧
    (∀ F ∈ Y, rd_entry0_sat_l(n,F,P) → ∀ x ∈ C, ∀ y ∈ W, rd_entry0_sat_l(x,y,F) → y ∈ C) ∧
    (∀ x ∈ C, ∃ i ∈ ω, rd_entry0_sat_l(x,i,R)) ∧
    ∀ x ∈ C, ∀ i ∈ ω, rd_entry0_sat_l(x,i,R) → ∃ D ∈ B, D ⊆ C ∧
      (∀ y ∈ D, ∃ j ∈ i, rd_entry0_sat_l(y,j,R)) ∧ Ra_span_reason_d(ω,Y,P,n,s,q,N,x,D)⟫
end

theoremₛ ra_span_reason_delta_l {m} (ω Y P n s q N x D : Term m) :
    (ra_span_reason_m ω Y P n s q N x D).IsDelta0 :=
  .disj (.mem ..) (.disj (.atom ..) (.disj (.existsMem _ (rd_entry0_delta_l ..))
    (.disj (rd_value_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..)
      (.existsMem _ (rd_entry0_delta_l ..)))))))

theoremₛ ra_span_cert_delta_l {m} (ω b W Y P n s q N C B R : Term m) :
    (ra_span_cert_m ω b W Y P n s q N C B R).IsDelta0 := by
  refine .conj (.atom ..) (.conj (.mem ..) (.conj
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..))))
    (.conj (.atom ..) (.conj (rd_step_delta_l ..) (.conj ?_ ?_)))))
  · exact .forallMem _ (.imp (rd_entry0_delta_l ..)
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem ..)))))
  · exact .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (.conj (.atom ..)
        (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (ra_span_reason_delta_l ..)))))))

private theoremₛ ra_span_compact_l : Fc_compact_d M (Ra_span_reason_d ω Y P n s q N) := by
  intro x D step
  rcases step with xs | eq | col | ⟨o,a,b,c,ad,bd,cd,h⟩ | ⟨F,fy,nf,y,yd,yx⟩
  · exact ⟨[],by simp,fun _ _ => .inl xs⟩
  · exact ⟨[],by simp,fun _ _ => .inr (.inl eq)⟩
  · exact ⟨[],by simp,fun _ _ => .inr (.inr (.inl col))⟩
  · exact ⟨[a,b,c],by simp [ad,bd,cd],fun _ u => .inr (.inr (.inr
      (.inl ⟨o,a,b,c,u a (by simp),u b (by simp),u c (by simp),h⟩)))⟩
  · exact ⟨[y],by simpa using yd,fun _ u => .inr (.inr (.inr
      (.inr ⟨F,fy,nf,y,u y (by simp),yx⟩)))⟩

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
  (ops : Ra_finite_ops_d ω b J W Y L H P)
include Z hw ops

theoremₛ Ra_mspan_d.cert_l (h : Ra_mspan_d W P n s q N ω C) :
    ∃ B R, Ra_span_cert_d ω b W Y P n s q N C B R := by
  let φ : BinarySchema 7 := ⟨closedₛ ra_span_reason_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 1) .newest⟩
  let ρ : Env M 7 := ⟨fun i => [ω,Y,P,n,s,q,N].get i,fun _ => ω⟩
  have sat x D : φ.denote ρ x D ↔ Ra_span_reason_d ω Y P n s q N x D := readₛ ra_span_reason_sat_l
    (ZF.modelsKP Z) ..
  suffices ∃ B R, Fc_rank_d ω C B R (Ra_span_reason_d ω Y P n s q N) by
    obtain_dep ⟨B,R,rank⟩ := this
    exact ⟨B,R,h.1.1,h.1.2.1,fun i iw z _ => h.1.2.2 i iw z,h.2.1.1,h.2.1.2.1,
      fun F _ nf x xc y _ => h.2.1.2.2 F nf x xc y,rank⟩
  apply fc_rank_l Z hw φ ρ _ sat ra_span_compact_l
  intro D dc run
  apply h.2.2 D
  · exact ⟨fun x xs => run _ (h.1.1 x xs) (.inl xs),run _ h.1.2.1 (.inr (.inl rfl)),
      fun j jw z jz => run _ (h.1.2.2 j jw z jz) (.inr (.inr (.inl ⟨j,jw,jz⟩)))⟩
  · refine ⟨fun x xd => h.2.1.1 _ (dc _ xd),?_,?_⟩
    · intro o a b c ad bd cd x val
      exact run x (h.2.1.2.1 o _ _ _ (dc _ ad) (dc _ bd) (dc _ cd) x val)
        (.inr (.inr (.inr (.inl ⟨o,a,b,c,ad,bd,cd,val⟩))))
    · intro F nf x xd y xy
      exact run y (h.2.1.2.2 _ nf x (dc _ xd) y xy)
        (.inr (.inr (.inr (.inr ⟨F,(ops.bound_l nf).2.1,nf,x,xd,xy⟩))))

theoremₛ Ra_span_cert_d.span_l (col : Fn0_d ω b N) (h : Ra_span_cert_d ω b W Y P n s q N C B R) :
    Ra_mspan_d W P n s q N ω C := by
  obtain ⟨sc,qc,nc,cw,cl,app,rank⟩ := h
  refine ⟨⟨sc,qc,fun i iw z iz => nc _ iw z (col.bound_l iz).2 iz⟩,
    ⟨cw,cl,fun F nf x xc y xy =>
      app F (ops.bound_l nf).2.1 nf x xc y ((ops.bound_l nf).2.2.bound_l xy).2 xy⟩,?_⟩
  intro A seed closed
  have r : Fc_rank_d ω C B R (Ra_span_reason_d ω Y P n s q N) := rank
  apply r.sound_l Z hw
  intro x D _ da step
  rcases step with xs | rfl | ⟨j,jw,jx⟩ | ⟨o,a,b,c,ad,bd,cd,val⟩ | ⟨F,_,nf,y,yd,yx⟩
  · exact seed.1 x xs
  · exact seed.2.1
  · exact seed.2.2 _ jw _ jx
  · exact closed.2.1 o _ _ _ (da _ ad) (da _ bd) (da _ cd) _ val
  · exact closed.2.2 F nf y (da _ yd) x yx

end YesMetaZFC.SetTheory.InnerModel
