import YesMetaZFC.SetTheory.Stationary.CaptureStep
import YesMetaZFC.SetTheory.Stationary.CaptureQueue
import YesMetaZFC.SetTheory.FunctionRetraction
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # SH14 内层调度的真实状态与后继

状态仅保存深度、当前壳、保护集和祖先枚举行表。新任务从实际表中读取；
命中后把捕获条件及其全部支撑加入保护集，后续阶段精确保留旧迹。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Cq_last_d / cq_last_m (ω d X J) in M using I :=
  ⟪∀ k, cq_succ(d, k) → ∀ x ∈ X, ∃ e p, e ∈ ω ∧ cq_code(p, k, e) ∧ cq_pair_mem(p, x, J)⟫

/-- 四坐标为深度 d、当前壳 X、保护集 a、祖先枚举表 J。 -/
set_predicate Cs_state_d / cs_state_m (ω V H F v:4) in M using I :=
  ⟪Bh_elem_d(ω, H, v[1]) ∧ Formula.satisfies_cardinalLessOrEqual_iff(v[1] , ω) ∧ ω ∈ v[1] ∧ F ∈ v[1] ∧ v[2] ∈ v[1] ∧ v[2] ∈ V ∧
    Cq_table_d(ω, v[0] , v[1] , v[3]) ∧ Cq_last_d(ω, v[0] , v[1] , v[3])⟫

@[simp] theorem cs_state_closed_l {n} (ω V H F : Term n) (v : Fin 4 → Term n)
    (hw : ω.freeSupport = []) (hv : V.freeSupport = []) (hh : H.freeSupport = []) (hf : F.freeSupport = [])
    (hx : ∀ i, (v i).freeSupport = []) : (cs_state_m (𝒞 := 𝒞) ω V H F v).FreeClosed := by
  simp -implicitDefEqProofs [cs_state_m,Definitional.Formula.FreeClosed,hw,hv,hh,hf,hx]

set_predicate Cs_done_d / cs_done_m (D X a) in M :=
  ⟪∃ b ∈ D, b ∈ X ∧ b ∈ a ∧ (∀ z ∈ b, z ⊆ a) ∧ ∃ t ∈ b, Ch_hit_d(b, X, t)⟫

set_predicate Cs_link_d / cs_link_m (ω V v:4 w:4) in M using I :=
  ⟪Formula.satisfies_isSuccessor_iff(w[0] , v[0]) ∧ v[1] ⊆ w[1] ∧ v[2] ⊆ w[2] ∧ (∀ x ∈ v[2] , x ∈ w[1] ↔ x ∈ v[1]) ∧
    (∃ E, Formula.satisfies_isFunctionFromTo_iff(E, ω, w[1]) ∧ Cq_append_d(ω, v[0] , v[3] , E, w[3])) ∧ ∃ D, D ∈ v[1] ∧
    Cq_pick_d(ω, v[0] , v[3] , D) ∧ (D ⊆ V → Ct_predense_d(ω, V, D) → Cs_done_d(D, w[1] , w[2]))⟫

@[simp] theorem cs_link_closed_l {n} (ω V : Term n) (v w : Fin 4 → Term n)
    (hw : ω.freeSupport = []) (hV : V.freeSupport = [])
    (hv : ∀ i, (v i).freeSupport = []) (hz : ∀ i, (w i).freeSupport = []) :
    (cs_link_m (𝒞 := 𝒞) ω V v w).FreeClosed := by
  simp -implicitDefEqProofs [cs_link_m,Definitional.Formula.FreeClosed,hw,hV,hv,hz]

section Actual
variable (hZFC : M.Models ZFC)
local_alias "Z₀" => ZFC.models_zf_l hZFC
local_alias "𝕀" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω χ H δ V A B F : M.Domain}
  (hω : M.IsOmega ω)
  (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ)
  (above : M.mem ω χ) (hH : H_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) χ H)
  (limit : M.IsLimitOrdinal δ) (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))) δ V)

include hω regular above hH limit rank in
/-- 从反射选择图直接构造调度后继：有效任务捕获后冻结全部支撑，无效项也推进队列。 -/
theorem cs_advance_l
    (fn : M.IsSetFunctionFromTo 𝕀 F A B)
    (ready : ∀ D a p, M.MemberSubset D V → M.mem a V → Ct_predense_d 𝕀 ω V D → KPair_d M p D a → M.mem p A)
    (select : ∀ D a p r, KPair_d M p D a → Rd_entry_d p r F → Cp_reply_d 𝕀 ω δ D a r)
    {v : Fin 4 → M.Domain} (state : Cs_state_d 𝕀 ω V H F v) :
    ∃ w : Fin 4 → M.Domain, Cs_state_d 𝕀 ω V H F w ∧ Cs_link_d 𝕀 ω V v w := by
  classical
  obtain_dep ⟨elementary,small,hw,hF,ha,haV,table,_⟩ := state
  obtain_dep ⟨c,R,d,S,model,sub,elem⟩ := elementary
  obtain_dep ⟨D,hD,pick⟩ := cq_pick_l 𝕀 Z₀ hω table hw
  have extend : ∃ Y P, Bh_elem_d 𝕀 ω H Y ∧ M.CardinalLessOrEqual 𝕀 Y ω ∧
      M.MemberSubset (v 1) Y ∧ M.mem P Y ∧ M.mem P V ∧ M.MemberSubset (v 2) P ∧
      (∀ x, M.mem x (v 2) → (M.mem x Y ↔ M.mem x (v 1))) ∧
      (M.MemberSubset D V → Ct_predense_d 𝕀 ω V D → Cs_done_d D Y P) := by
    by_cases task : M.MemberSubset D V ∧ Ct_predense_d 𝕀 ω V D
    · obtain_dep ⟨Y,e,T,sy,ey,xy,count,capture,keep⟩ := cp_selector_step_l hZFC hω regular above hH
        model sub elem fn ready select hw hF hD ha task.1 haV task.2 small
      obtain_dep ⟨b,hbD,hbY,t,ht,hit⟩ := capture
      obtain_dep ⟨P,hPY,hPV,ap,hbP,support⟩ := cp_protect_l hZFC hω regular above hH model sy ey
        limit rank haV (task.1 b hbD) (xy _ ha) hbY
      exact_pack ⟨Y,P,⟨c,R,e,T,model,sy,ey⟩,count,xy,hPY,hPV,ap,keep,
        fun _ _ => ⟨b,hbD,hbY,hbP,support,t,ht,hit⟩⟩
    · exact_pack ⟨v 1,v 2,⟨c,R,d,S,model,sub,elem⟩,small,fun _ h => h,ha,haV,
        (fun _ h => h),(fun _ _ => Iff.rfl),fun h₁ h₂ => (task ⟨h₁,h₂⟩).elim⟩
  obtain_dep ⟨Y,P,elementary,count,xy,hPY,hPV,ap,keep,done⟩ := extend
  obtain_dep ⟨f,fi⟩ := count
  obtain_dep ⟨E,enum,retract⟩ := ZF.injection_retract_l 𝕀 Z₀ fi (fun _ h => h) (xy _ hw)
  obtain_dep ⟨d',J,succ,table',append⟩ := cq_append_l 𝕀 Z₀ hω table xy enum
  have last : Cq_last_d 𝕀 ω d' Y J := by
    intro n sn x hx
    have hn := hω.transitive (ZF.modelsKP Z₀) d' table'.1 n sn.predecessor_mem
    have eq := sn.predecessor_eq Z₀.1 (hω.members_areOrdinals (ZF.modelsKP Z₀) n hn) succ
    subst n
    obtain_dep ⟨e,he,value⟩ := fi.1.2.2 x hx
    obtain_dep ⟨p,pair⟩ := (𝕀).total (v 0) e
    exact ⟨e,p,he,pair,(append.new_l 𝕀 (ZF.modelsKP Z₀) he pair).mpr (retract x e value)⟩
  let w : Fin 4 → M.Domain := fun i => [d',Y,P,J].get i
  exact_pack ⟨w,⟨elementary,⟨f,fi⟩,xy _ hw,xy _ hF,hPY,hPV,table',last⟩,
    succ,xy,ap,keep,⟨E,enum,append⟩,D,hD,pick,done⟩

include hω in
/-- 任意已有可数初等壳都给出真实零阶段，首行枚举该壳的全部元素。 -/
theorem cs_start_l {X a : M.Domain} (elementary : Bh_elem_d 𝕀 ω H X)
    (small : M.CardinalLessOrEqual 𝕀 X ω) (hw : M.mem ω X) (hF : M.mem F X)
    (ha : M.mem a X) (haV : M.mem a V) :
    ∃ o, ∃ v : Fin 4 → M.Domain, (∀ x, ¬ M.mem x o) ∧ M.SuccessorOf (v 0) o ∧
      v 1 = X ∧ v 2 = a ∧ Cs_state_d 𝕀 ω V H F v := by
  obtain_dep ⟨f,fi⟩ := small
  obtain_dep ⟨E,enum,retract⟩ := ZF.injection_retract_l 𝕀 Z₀ fi (fun _ h => h) hw
  obtain_dep ⟨o,d,J,empty,succ,table,append⟩ := cq_one_l 𝕀 Z₀ hω enum
  have last : Cq_last_d 𝕀 ω d X J := by
    intro n sn x hx
    have hn := hω.transitive (ZF.modelsKP Z₀) d table.1 n sn.predecessor_mem
    have eq := sn.predecessor_eq Z₀.1 (hω.members_areOrdinals (ZF.modelsKP Z₀) n hn) succ
    subst n
    obtain_dep ⟨e,he,value⟩ := fi.1.2.2 x hx
    obtain_dep ⟨p,pair⟩ := (𝕀).total o e
    exact ⟨e,p,he,pair,(append.new_l 𝕀 (ZF.modelsKP Z₀) he pair).mpr (retract x e value)⟩
  exact_pack ⟨o,(fun i => [d,X,a,J].get i),empty,succ,rfl,rfl,elementary,⟨f,fi⟩,hw,hF,ha,haV,table,last⟩

end Actual
end YesMetaZFC.SetTheory.Stationary
