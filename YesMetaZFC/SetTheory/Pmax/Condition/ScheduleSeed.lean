import YesMetaZFC.SetTheory.Pmax.Condition.HistoryIterability
import YesMetaZFC.SetTheory.Pmax.Condition.UlamMatrix

/-! # Ulam 调度在实际迭代图上选择后继种子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 索引对命中当前位置，所属行已在图中，且列举项沿该行箭头的像仍是正集。 -/
set_predicate Co_seed_request_d / co_seed_request_m (S E G ξ κ J A) in M using Z.1 :=
  ⟪A ⊆ κ ∧ ¬ A ∈ J ∧ ∃ i n t C e B f,
    kpair0_sat_l(t,i,n) ∧ rd_entry0_sat_l(t,C,S) ∧ κ ∈ C ∧
    rd_entry0_sat_l(i,e,E) ∧ rd_entry0_sat_l(n,B,e) ∧ It_map_d(G,i,ξ,f) ∧ rd_entry0_sat_l(B,A,f)⟫

/-- 取已到期的任务。无任务时用整个当前临界序数作种子。 -/
set_predicate Co_seed_selected_d / co_seed_selected_m (S E G ξ κ J A) in M using Z.1 :=
  ⟪Co_seed_request_d(S,E,G,ξ,κ,J,A) ∨ (A = κ ∧ ¬ ∃ B, Co_seed_request_d(S,E,G,ξ,κ,J,B))⟫

/-- 可数行的实际全模型枚举。填充项取该行已有的元素。 -/
theorem co_stage_enum_kp_l (K : M.Models KP) {ω D a : M.Domain}
    (count : M.CardinalLessOrEqual (kp_pair_l K) D ω) (aD : M.mem a D) :
    ∃ e, Fn0_d ω D e ∧ ∀ x, M.mem x D → ∃ n, M.mem n ω ∧ Rd_entry_d n x e := by
  classical
  obtain_dep ⟨q,inj⟩ := count
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ .disj (rd_entry0_m .newest (.bound 1) (.bound 2)) <|
      .conj (Formula.forallMem (.bound 3) (.neg (rd_entry0_m .newest (.bound 2) (.bound 3))))
        (Formula.extensionalEq .newest (.bound 4))
    delta0 := deltaₛ .disj (rd_entry0_delta_l ..) (.conj (.forallMem _ (.neg (rd_entry0_delta_l ..))) (.atom ..)) }
  let ρ : Env M 3 := ⟨fun i => [q,D,a].get i,fun _ => a⟩
  have read n x : φ.toBinarySchema.denote ρ n x ↔ Rd_entry_d x n q ∨
      (∀ y, M.mem y D → ¬ Rd_entry_d y n q) ∧ x = a := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq K.1,
      rd_entry0_sat_l K.1]
    rfl
  obtain_dep ⟨e,fn,edge⟩ := co_bounded_graph_l K φ ρ (A := ω) (B := D) (by
    intro n _
    by_cases h : ∃ x, M.mem x D ∧ Rd_entry_d x n q
    · obtain_dep ⟨x,xD,xn⟩ := h
      exact ⟨x,xD,(read n x).mpr (.inl xn)⟩
    · exact ⟨a,aD,(read n a).mpr (.inr ⟨fun x xD xn => h ⟨x,xD,xn⟩,rfl⟩)⟩) (by
    intro n _ x y nx ny
    rcases (read n x).mp nx with xn | hx <;> rcases (read n y).mp ny with yn | hy
    · exact inj.2 x y n xn yn
    · exact (hy.1 x (inj.1.input_mem_of_pairMember xn) xn).elim
    · exact (hx.1 y (inj.1.input_mem_of_pairMember yn) yn).elim
    · exact hx.2.trans hy.2.symm)
  refine ⟨e,fn,fun x xD => ?_⟩
  obtain_dep ⟨n,nω,xn⟩ := inj.1.2.2 x xD
  exact ⟨n,nω,(edge n x).mpr ⟨nω,(read n x).mpr (.inl xn)⟩⟩

theorem co_stage_enum_l {ω D a : M.Domain} (count : M.CardinalLessOrEqual I D ω) (aD : M.mem a D) :
    ∃ e, M.IsSetFunctionFromTo I e ω D ∧ M.IsRangeOf I D e := by
  obtain_dep ⟨e,fn,onto⟩ := co_stage_enum_kp_l (ZF.modelsKP Z) count aD
  exact ⟨e,fn0_function_l (ZF.modelsKP Z) fn,fun x =>
    ⟨fun xD => (onto x xD).imp fun _ h => h.2,fun ⟨_,nx⟩ => (fn.bound_l nx).2⟩⟩

/-- 同一临界点只命中一项调度；其索引、枚举值、运输箭头和值逐一唯一。 -/
theorem co_seed_request_unique_l {ω α T Q G S E ξ κ J A B : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (ef : M.IsSetFunction I E)
    (enums : ∀ i e, Rd_entry_d i e E → M.IsSetFunction I e)
    (disjoint : ∀ p q C D, Rd_entry_d p C S → Rd_entry_d q D S → p ≠ q →
      ∀ a, M.mem a C → ¬ M.mem a D)
    (ha : Co_seed_request_d S E G ξ κ J A) (hb : Co_seed_request_d S E G ξ κ J B) : A = B := by
  classical
  obtain_dep ⟨_,_,i,n,t,C,e,X,f,tn,tC,kC,ie,nX,if',xA⟩ := ha
  obtain_dep ⟨_,_,j,m,u,D,h,Y,g,um,uD,kD,jh,mY,jg,yB⟩ := hb
  have eq := Classical.byContradiction (fun tu : t ≠ u => disjoint t u C D tC uD tu κ kC kD)
  subst u
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tn um
  have eh := ef.2 i e h ie jh
  subst h
  have xy := (enums i e ie).2 n X Y nX mY
  subst Y
  have fg := diag.map_unique_l Z jg if'
  subst g
  have ⟨iα,ξα⟩ := diag.order.bound i ξ (diag.map_bound_l Z if')
  obtain_dep ⟨c,V,R,ic,src⟩ := diag.model_l Z iα
  obtain_dep ⟨d,W,L,ξd,dst⟩ := diag.model_l Z ξα
  exact (diag.elementary i ξ f c V R d W L if' ic ξd src dst).1.1.1.2 X A B xA yB

/-- 真正候选一定属于当前行的相对幂集。默认种子由原理想的真性保证为正。 -/
theorem co_seed_selection_l {ω α T Q G S E ξ κ J c D R P : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (ξc : Rd_entry_d ξ c Q) (src : Smdl_d I c D R)
    (power : FilterZF.Source_d D κ P) (κD : M.mem κ D) (κJ : ¬ M.mem κ J)
    (ef : M.IsSetFunction I E) (enums : ∀ i e, Rd_entry_d i e E → M.IsSetFunction I e)
    (disjoint : ∀ p q C W, Rd_entry_d p C S → Rd_entry_d q W S → p ≠ q →
      ∀ a, M.mem a C → ¬ M.mem a W) :
    ∃ A, Co_seed_selected_d S E G ξ κ J A ∧ M.mem A P ∧ ¬ M.mem A J ∧
      ∀ B, Co_seed_request_d S E G ξ κ J B → B = A := by
  classical
  by_cases ex : ∃ A, Co_seed_request_d S E G ξ κ J A
  · obtain_dep ⟨A,hA⟩ := ex
    have read := hA
    obtain_dep ⟨sub,pos,i,n,t,C,e,B,f,_,_,_,_,_,ig,ba⟩ := read
    have iα := (diag.order.bound i ξ (diag.map_bound_l Z ig)).1
    obtain_dep ⟨a,Y,L,ia,model⟩ := diag.model_l Z iα
    have ar := diag.elementary i ξ f a Y L c D R ig ia ξc model src
    exact ⟨A,.inl hA,(power A).mpr ⟨ar.1.1.output_mem_of_pairMember ba,sub⟩,pos,
      fun B hB => co_seed_request_unique_l Z diag ef enums disjoint hB hA⟩
  · exact ⟨κ,.inr ⟨fun _ => Iff.rfl,ex⟩,(power κ).mpr ⟨κD,fun _ h => h⟩,κJ,fun B hB => (ex ⟨B,hB⟩).elim⟩

end YesMetaZFC.SetTheory.Pmax
