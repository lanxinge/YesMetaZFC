import YesMetaZFC.SetTheory.Stationary.CountableEndExtensionOps
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureOrdinalTower

/-! # 沿实际有限前缀的评价壳包含 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal Descriptive Stationary
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 较长前缀到较短前缀的限制函数属于旧壳，所以同枝的评价壳递增。 -/
theorem mh_eval_prefix_l {ω χ c d H R X S P n m D E a b A B : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (dX : M.mem D X) (eX : M.mem E X) (ds : M.IsFunctionSpace I D n P) (es : M.IsFunctionSpace I E m P)
    (nm : M.MemberSubset n m) (aD : M.mem a D) (bE : M.mem b E) (ab : M.MemberSubset a b)
    (ev₀ : Mh_eval_d D H X a A) (ev₁ : Mh_eval_d E H X b B) : M.MemberSubset A B := by
  let kp := ZF.modelsKP Z
  let tr := ZF.h_transitive_l I Z hH
  obtain ⟨p,fp,graph⟩ := rq_prefix_map_l Z nm ds es
  have pH := ZFC.h_function_l CM hw reg wχ hH (sub.subset E eX)
    ((fn0_function_l kp fp).mono_target_l I (tr D (sub.subset D dX)))
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => D),fun _ => E⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .conj (fn0_m (.bound 1) (.bound 2) .newest)
      (Formula.forallMem (.bound 1) (Formula.forallMem (.bound 3)
        (.imp (Formula.subset .newest (.bound 1)) (rd_entry0_m (.bound 1) .newest (.bound 2)))))
    delta0 := deltaₛ .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.imp (.atom ..) (rd_entry0_delta_l ..)))) }
  have read u : φ.toUnarySchema.denote ρ u ↔ Fn0_d E D u ∧
      ∀ v, M.mem v E → ∀ w, M.mem w D → M.MemberSubset w v → Rd_entry_d v w u := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,fn0_sat_l Z.1,
      Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨q,qX,rq⟩ := mh_delta_witness_l I Z hw tr model sub elem φ ρ (Fin.cases eX (fun _ => dX)) pH
    ((read p).mpr ⟨fp,fun v hv w hw h => (graph v w).mpr ⟨hv,hw,h⟩⟩)
  obtain ⟨fq,proj⟩ := (read q).mp rq
  intro y hy
  obtain ⟨f,fX,ff,ay⟩ := (ev₀ y).mp hy
  obtain ⟨g,gX,comp⟩ := ce_comp_mem_l CM hw reg wχ hH model sub elem eX dX qX fX fq ff
  exact (ev₁ y).mpr ⟨g,gX,comp.1,(comp.value_l fq ff (proj b bE a aD ab)).mpr ay⟩

end YesMetaZFC.SetTheory.Pmax
