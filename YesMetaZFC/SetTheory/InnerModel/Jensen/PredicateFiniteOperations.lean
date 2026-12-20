import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredPair

/-! # 按最小选值深度分级的有限运算

P 的行 ⟨n,F⟩ 表示一张无参数函数图。复合、配对、测度量词和低序数读回
都可在同级反复使用，只有最小选值须从严格较低的等级取输入。
用最小闭集处理内部有限程序，不对背景模型的自然数作标准性假设。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {ω d U W Y L H P Q n m F G : M.Domain}

section
variable (e : Extensional M)

/-- H 是零级的统一求值图。递归调用只沿程序的真子项进行。 -/
set_predicate Ra_op_rule_d / ra_op_rule_m (d U W Y L H P n F) in M using e :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(F,H) ∨ Ra_id_graph_d(W,F) ∨
    ra_coord_graph_sat_l[true] (W,F) ∨ ra_coord_graph_sat_l[false] (W,F) ∨
    (∃ A ∈ Y, rd_entry0_sat_l(n,A,P) ∧ (ra_qgraph_sat_l(d,U,W,A,F) ∨ ra_rgraph_sat_l(d,U,W,A,F) ∨
      ∃ B ∈ Y, rd_entry0_sat_l(n,B,P) ∧ (ra_zip_sat_l(W,A,B,F) ∨ cp0_sat_l(W,W,W,A,B,F)))) ∨
    (∃ m ∈ n, rd_entry0_sat_l(m,F,P) ∨ ∃ A ∈ Y, rd_entry0_sat_l(m,A,P) ∧ ra_mgraph_sat_l(W,L,A,F))⟫

set_predicate Ra_op_closed_d / ra_op_closed_m (ω d U W Y L H P) in M using e :=
  ⟪∀ n ∈ ω, ∀ F ∈ Y, Fn0_d(W,W,F) → Ra_op_rule_d(d,U,W,Y,L,H,P,n,F) → rd_entry0_sat_l(n,F,P)⟫

set_predicate Ra_finite_ops_d / ra_finite_ops_m (ω d U W Y L H P) in M using e :=
  ⟪(∀ p ∈ P, ∃ n ∈ ω, ∃ F ∈ Y, kpair0_sat_l(p,n,F)) ∧
    ∀ n F, rd_entry0_sat_l(n,F,P) ↔ n ∈ ω ∧ F ∈ Y ∧ Fn0_d(W,W,F) ∧
      ∀ Q, Ra_op_closed_d(ω,d,U,W,Y,L,H,Q) → rd_entry0_sat_l(n,F,Q)⟫

end

theoremₛ ra_op_rule_delta_l {i} (d U W Y L H P n F : Term i) :
    (ra_op_rule_m d U W Y L H P n F).IsDelta0 :=
  .disj (.atom ..) (.disj (ra_id_graph_delta_l ..) (.disj (ra_coord_graph_delta_l ..)
    (.disj (ra_coord_graph_delta_l ..) (.disj
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (.disj (ra_qgraph_delta_l ..)
        (.disj (ra_rgraph_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..)
          (.disj (ra_zip_delta_l ..) (cp0_delta_l ..))))))))
      (.existsMem _ (.disj (rd_entry0_delta_l ..)
        (.existsMem _ (.conj (rd_entry0_delta_l ..) (ra_mgraph_delta_l ..)))))))))

theoremₛ ra_op_closed_delta_l {i} (ω d U W Y L H P : Term i) :
    (ra_op_closed_m ω d U W Y L H P).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (fn0_delta_l ..) (.imp (ra_op_rule_delta_l ..) (rd_entry0_delta_l ..))))

theoremₛ ra_finite_ops_l (Z : M.Models ZF) (ω d U W Y L H : M.Domain) :
    ∃ P, Ra_finite_ops_d ω d U W Y L H P := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ D,prod := ⟪ω ×ₖ Y⟫
  obtainₛ P,read := ⟪p ∈ D | ∃ n ∈ ω, ∃ f ∈ Y, kpair0_sat_l(p,n,f) ∧ Fn0_d(W,W,f) ∧
    ∀ Q, Ra_op_closed_d(ω,d,U,W,Y,L,H,Q) → rd_entry0_sat_l(n,f,Q)⟫
  refine ⟨P,fun p pp => (prod p).mp ((read p).mp pp).1,fun n F => ⟨?_,?_⟩⟩
  · rintro ⟨p,tag,pp⟩
    obtain_dep ⟨_,nw,_,fy,tag',fn,all⟩ := ((read p).mp pp).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag' tag
    exact ⟨nw,fy,fn,all⟩
  · rintro ⟨nw,fy,fn,all⟩
    obtain_dep ⟨p,tag⟩ := I.total n F
    exact ⟨p,tag,(read p).mpr ⟨(prod p).mpr ⟨n,nw,F,fy,tag⟩,n,nw,F,fy,tag,fn,all⟩⟩

theoremₛ Ra_op_rule_d.mono_l (r : Ra_op_rule_d d U W Y L H P n F)
    (sub : ∀ i A, Rd_entry_d i A P → Rd_entry_d i A Q) :
    Ra_op_rule_d d U W Y L H Q n F := by
  refine r.imp_right fun t => t.imp_right fun t => t.imp_right fun t => t.imp_right fun t => t.imp ?_ ?_
  · rintro ⟨A,ay,a,v⟩
    refine ⟨A,ay,sub _ _ a,v.imp_right fun w => w.imp_right ?_⟩
    rintro ⟨B,by',b,o⟩
    exact ⟨B,by',sub _ _ b,o⟩
  · rintro ⟨i,hin,v⟩
    refine ⟨i,hin,v.imp (sub _ _) ?_⟩
    rintro ⟨A,ay,a,o⟩
    exact ⟨A,ay,sub _ _ a,o⟩

namespace Ra_finite_ops_d
variable (h : Ra_finite_ops_d ω d U W Y L H P)
include h

theoremₛ closed_l : Ra_op_closed_d ω d U W Y L H P := by
  intro i iw A ay fn rule
  exact (h.2 i A).mpr ⟨iw,ay,fn,fun Q q => q i iw A ay fn
    (rule.mono_l fun j B jb => ((h.2 j B).mp jb).2.2.2 Q q)⟩

theoremₛ unique_l (e : Extensional M) (g : Ra_finite_ops_d ω d U W Y L H Q) : P = Q := by
  have sub {P Q} (h : Ra_finite_ops_d ω d U W Y L H P) (g : Ra_finite_ops_d ω d U W Y L H Q) :
      M.MemberSubset P Q := by
    intro p pp
    obtain_dep ⟨i,_,f,_,tag⟩ := h.1 p pp
    obtain_dep ⟨q,pair,qq⟩ := ((h.2 i f).mp ⟨p,tag,pp⟩).2.2.2 Q g.closed_l
    exact kpair_unique_l M e pair tag ▸ qq
  exact e.eq_of_same_members P Q fun p => ⟨sub h g p,sub g h p⟩

theoremₛ bound_l (nf : Rd_entry_d n F P) : M.mem n ω ∧ M.mem F Y ∧ Fn0_d W W F :=
  let a := (h.2 _ _).mp nf
  ⟨a.1,a.2.1,a.2.2.1⟩

theoremₛ lift_l (mf : Rd_entry_d m F P) (nw : M.mem n ω) (mn : M.mem m n) : Rd_entry_d n F P :=
  h.closed_l n nw F (h.bound_l mf).2.1 (h.bound_l mf).2.2
    (.inr (.inr (.inr (.inr (.inr ⟨m,mn,.inl mf⟩)))))

/-- 分离出满足归纳命题的程序行，检验这些行本身对规则封闭。 -/
theoremₛ induction_l (D : M.Domain → M.Domain → Prop)
    (sep : ∃ Q, ∀ n F, Rd_entry_d n F Q ↔ Rd_entry_d n F P ∧ D n F)
    (step : ∀ Q, (∀ n F, Rd_entry_d n F Q ↔ Rd_entry_d n F P ∧ D n F) →
      ∀ n F, Rd_entry_d n F P → Ra_op_rule_d d U W Y L H Q n F → D n F)
    (nf : Rd_entry_d n F P) : D n F := by
  obtain_dep ⟨Q,read⟩ := sep
  have closed : Ra_op_closed_d ω d U W Y L H Q := by
    intro i iw A ay fn r
    have ia := h.closed_l i iw A ay fn (r.mono_l fun j B jb => ((read j B).mp jb).1)
    exact (read i A).mpr ⟨ia,step Q read i A ia r⟩
  exact ((read n F).mp (((h.2 n F).mp nf).2.2.2 Q closed)).2

end Ra_finite_ops_d
end YesMetaZFC.SetTheory.InnerModel
