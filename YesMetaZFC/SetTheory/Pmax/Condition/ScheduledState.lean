import YesMetaZFC.SetTheory.Pmax.Condition.ScheduleArchive
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryLimit

/-! # 有界长度的实际单模型调度状态 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

set_predicate Co_enum_d / co_enum_m (ω i X E) in M using Z, I, Z.1 :=
  ⟪∃ e f, rd_entry0_sat_l(i,e,E) ∧ fn0_sat_l(ω,X,e) ∧
    Formula.satisfies_isInjectionFromTo_iff(f,X,ω) ∧ ∀ A ∈ X, ∃ n ∈ ω, rd_entry0_sat_l(n,A,e)⟫

set_predicate Co_stages_d / co_stages_m (ω Ω α Q E) in M using Z, I, Z.1 :=
  ⟪∀ i ∈ α, ∃ c X R, rd_entry0_sat_l(i,c,Q) ∧ Formula.satisfies_isTransitive_iff(X) ∧ Smem_d(c,X,R) ∧
    (i ∈ Ω → Co_enum_d(ω,i,X,E))⟫

/-- 实际模型、原箭头、滤子和枚举四表。各阶段的证书都由一阶公式读取。 -/
set_predicate Co_history_d / co_history_m (ω Ω z c₀ κ₀ J₀ S α T Q G H E) in M using Z, I, Z.1 :=
  ⟪it_diagram_sat_l(ω,α,T,Q,G) ∧ (∀ i j, j ∈ α → i ∈ j → rd_entry0_sat_l(i,j,T)) ∧ rd_entry0_sat_l(z,c₀,Q) ∧
    Co_stages_d(ω,Ω,α,Q,E) ∧ esp_function(E) ∧
    (∀ i e, rd_entry0_sat_l(i,e,E) → i ∈ α ∧ i ∈ Ω) ∧
    (∀ i U, rd_entry0_sat_l(i,U,H) → i ∈ α ∧ ∃ k, KP.succ0_sat_l(i,k)) ∧
    Il_input_successors_d(ω,α,Q,G,z,κ₀,J₀,H) ∧ Il_input_limits_d(α,Q,G) ∧ Co_scheduled_d(α,Q,G,z,κ₀,J₀,H,E,S)⟫

/-- 相容前缀在旧目标的四张表上逐项一致，包含空缺条目。 -/
set_predicate Co_keeps_d / co_keeps_m (α Q G H E Q' G' H' E') in M using Z.1 :=
  ⟪(∀ i ∈ α, ∀ c, rd_entry0_sat_l(i,c,Q') ↔ rd_entry0_sat_l(i,c,Q)) ∧
    (∀ i j f, j ∈ α → (It_map_d(G',i,j,f) ↔ It_map_d(G,i,j,f))) ∧
    (∀ i ∈ α, ∀ U, rd_entry0_sat_l(i,U,H') ↔ rd_entry0_sat_l(i,U,H)) ∧
    ∀ i ∈ α, ∀ e, rd_entry0_sat_l(i,e,E') ↔ rd_entry0_sat_l(i,e,E)⟫

/-- 用实际可数性证书收集行枚举，枚举和含原行的幂集都属于背景。 -/
theorem co_enum_witness_l {ω i X E e : M.Domain} (ie : Rd_entry_d i e E)
    (fn : M.IsSetFunctionFromTo I e ω X) (range : M.IsRangeOf I X e) (count : M.CardinalLessOrEqual I X ω) :
    Co_enum_d Z ω i X E := by
  obtain ⟨f,inj⟩ := count
  refine ⟨e,f,ie,fn0_of_function_l kp fn,inj,?_⟩
  intro A AX
  obtain ⟨n,nA⟩ := (range A).mp AX
  exact ⟨n,fn.input_mem_of_pairMember nA,nA⟩

theorem co_enum_read_l {ω i X E : M.Domain} (h : Co_enum_d Z ω i X E) :
    M.CardinalLessOrEqual I X ω ∧ ∃ e, Rd_entry_d i e E ∧ M.IsSetFunctionFromTo I e ω X ∧ M.IsRangeOf I X e := by
  obtain ⟨e,f,ie,fn,inj,onto⟩ := h
  have read := fn0_function_l kp fn
  exact ⟨⟨f,inj⟩,e,ie,read,fun A => ⟨fun AX => (onto A AX).imp fun n h => h.2,
    fun ⟨n,nA⟩ => read.output_mem_of_pairMember nA⟩⟩

/-- 给定实际编号和结构码，枚举档案的载体恰是该结构的实际载体。 -/
theorem co_stage_read_l {ω Ω α T Q G E i c X R : M.Domain} (diag : It_diagram_d I ω α T Q G)
    (stages : Co_stages_d Z ω Ω α Q E) (iα : M.mem i α) (ic : Rd_entry_d i c Q) (src : Smem_d I c X R) :
    M.TransitiveSet X ∧ (M.mem i Ω → Co_enum_d Z ω i X E) := by
  obtain ⟨d,Y,W,id,tr,model,enum⟩ := stages i iα
  have eq := diag.model_function.2 i d c id ic
  subst d
  obtain ⟨ey,ew⟩ := smdl_unique_l I model.1 src.1
  subst Y W
  exact ⟨tr,enum⟩

theorem co_stages_append_l {ω Ω α β Q Q' E E' d Y R : M.Domain}
    (hβ : M.SuccessorOf β α) (old : Co_stages_d Z ω Ω α Q E)
    (models : ∀ i c, M.mem i α → Rd_entry_d i c Q → Rd_entry_d i c Q')
    (keep : ∀ i e, M.mem i α → Rd_entry_d i e E → Rd_entry_d i e E')
    (ad : Rd_entry_d α d Q') (trans : M.TransitiveSet Y) (model : Smem_d I d Y R)
    (tip : M.mem α Ω → Co_enum_d Z ω α Y E') : Co_stages_d Z ω Ω β Q' E' := by
  intro i iβ
  rcases ((hβ i).mp iβ).imp id (Z.1.eq_of_same_members i α) with iα | h
  · obtain ⟨c,X,S,ic,tr,src,row⟩ := old i iα
    refine ⟨c,X,S,models i c iα ic,tr,src,fun iΩ => ?_⟩
    obtain ⟨e,f,ie,ef,inj,sur⟩ := row iΩ
    exact ⟨e,f,keep i e iα ie,ef,inj,sur⟩
  · subst i
    exact ⟨d,Y,R,ad,trans,model,tip⟩

/-- 实际根行的枚举加入空表，极限和调度条款在根处都为空。 -/
theorem co_scheduled_root_l {ω Ω z c X R κ J P S : M.Domain}
    (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z) (zΩ : M.mem z Ω)
    (root : Co_row_d Z ω c X R κ J P) (count : M.CardinalLessOrEqual I X ω) :
    ∃ α T Q G H E, M.SuccessorOf α z ∧ Co_history_d Z ω Ω z c κ J S α T Q G H E := by
  obtain ⟨z',α,T,Q,G,H,p,empty,hα,diag,linear,zc,steps,limits,_,_,_,hH⟩ :=
    co_history_root_l Z hw root.model.1 root.kappa_mem root.ideal_mem
  have eq := Z.1.eq_of_same_members z' z fun x => iff_of_false (empty x) (zero x)
  subst z'
  obtain ⟨e,ef,range⟩ := co_stage_enum_l Z count root.kappa_mem
  obtain ⟨E,fe,er⟩ := co_table_append_l Z (α := z) (H := H) (U := e) steps.1
  have only i (iα : M.mem i α) : i = z :=
    ((hα i).mp iα).elim (fun h => (zero i h).elim) (Z.1.eq_of_same_members i z)
  refine ⟨α,T,Q,G,H,E,hα,diag,linear,zc,?_,fe,?_,fun i U h => (hH i U h).elim,steps,limits,?_⟩
  · intro i iα
    have h := only i iα
    subst i
    exact ⟨c,X,R,zc,root.transitive,root.model,fun _ => co_enum_witness_l Z ((er z e).mpr (.inr ⟨rfl,rfl⟩)) ef range count⟩
  · intro i e ie
    rcases (er i e).mp ie with h | ⟨eq,_⟩
    · exact (zero i h.1).elim
    · subst i
      exact ⟨hα.predecessor_mem,zΩ⟩
  · intro i k iα sk
    exact (zero k (only i iα ▸ sk.predecessor_mem)).elim

end YesMetaZFC.SetTheory.Pmax
