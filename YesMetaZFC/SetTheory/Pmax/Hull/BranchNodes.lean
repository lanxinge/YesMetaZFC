import YesMetaZFC.SetTheory.LargeCardinal.Demand.MarkedTags
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullFiniteBase
import YesMetaZFC.SetTheory.HereditaryFunction

/-! # 实际配对节点由原有限实词和标号词生成 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

private set_predicate Mh_zip_node_d / mh_zip_node_m (ω P Q s r t) in M :=
  ⟪(∀ w ∈ t, ∃ i ∈ ω, ∃ p ∈ Q, ∃ a ∈ ω, ∃ b ∈ P,
    kpair0_sat_l(w,i,p) ∧ rd_entry0_sat_l(i,a,s) ∧ rd_entry0_sat_l(i,b,r) ∧ kpair0_sat_l(p,a,b)) ∧
    ∀ i ∈ ω, ∀ a ∈ ω, ∀ b ∈ P, rd_entry0_sat_l(i,a,s) ∧ rd_entry0_sat_l(i,b,r) →
      ∃ p ∈ Q, kpair0_sat_l(p,a,b) ∧ rd_entry0_sat_l(i,p,t)⟫

private theorem mh_zip_node_delta_l {n} (ω P Q s r t : Term n) : (mh_zip_node_m ω P Q s r t).IsDelta0 := by
  refine .conj ?_ ?_
  · refine .forallMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ ?_))))
    exact .conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))
  · refine .forallMem _ (.forallMem _ (.forallMem _ (.imp ?_ (.existsMem _ ?_))))
    · exact .conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)
    · exact .conj (kpair0_delta_l ..) (rd_entry0_delta_l ..)

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 配对节点的传递闭包由函数图界住，真实节点沿原初等性进入壳。 -/
theorem mh_zip_node_mem_l {ω χ H c R Y d S P Q n s r t : M.Domain}
    (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R Y S) (elem : Selem_d I ω c d)
    (wY : M.mem ω Y) (pY : M.mem P Y) (qY : M.mem Q Y) (sY : M.mem s Y) (rY : M.mem r Y)
    (pair : M.IsCartesianProduct I Q ω P) (nw : M.mem n ω)
    (fs : Fn0_d n ω s) (fr : Fn0_d n P r) (ft : Fn0_d n Q t) (zip : Td_zip_d s r t) : M.mem t Y := by
  let tr := ZF.h_transitive_l I Z hH
  let kp := ZF.modelsKP Z
  have nH := tr ω (sub.subset ω wY) n nw
  have wh := (hw.isOrdinal kp).transitive.memberSubset nw
  have tH := ZFC.h_function_l CM hw reg wχ hH nH
    ((fn0_function_l kp ft).mono_target_l I (tr Q (sub.subset Q qY)))
  have law : Mh_zip_node_d ω P Q s r t := by
    constructor
    · intro w wt
      obtain ⟨i,ni,p,pQ,pr⟩ := ft.1 w wt
      obtain ⟨a,b,sa,rb,pab⟩ := (zip i p).mp ⟨w,pr,wt⟩
      exact ⟨i,wh i ni,p,pQ,a,(fs.bound_l sa).2,b,(fr.bound_l rb).2,pr,sa,rb,pab⟩
    · intro i _ a aw b bp h
      obtain ⟨p,pab⟩ := (I).total a b
      exact ⟨p,(pair p).mpr ⟨a,aw,b,bp,pab⟩,pab,(zip i p).mpr ⟨a,b,h.1,h.2,pab⟩⟩
  let ρ : Env M 5 := ⟨fun i => [ω,P,Q,s,r].get i,fun _ => ω⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ mh_zip_node_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ mh_zip_node_delta_l .. }
  have read v : φ.toUnarySchema.denote ρ v ↔ Mh_zip_node_d ω P Q s r v := readₛ mh_zip_node_sat_l Z.1 ..
  obtain ⟨v,vY,same⟩ := mh_delta_witness_l I Z hw tr model sub elem φ ρ
    (Fin.cases wY (Fin.cases pY (Fin.cases qY (Fin.cases sY (Fin.cases rY (fun i => Fin.elim0 i))))))
    tH ((read t).mpr law)
  have h := (read v).mp same
  have eq : v = t := Z.1.eq_of_same_members v t fun w => by
    constructor
    · intro wv
      obtain ⟨i,_,p,_,a,_,b,_,pr,sa,rb,pab⟩ := h.1 w wv
      obtain ⟨z,zp,zt⟩ := (zip i p).mpr ⟨a,b,sa,rb,pab⟩
      exact kpair_unique_l M Z.1 zp pr ▸ zt
    · intro wt
      obtain ⟨i,ni,p,_,pr⟩ := ft.1 w wt
      obtain ⟨a,b,sa,rb,pab⟩ := (zip i p).mp ⟨w,pr,wt⟩
      obtain ⟨p',_,pp,ip⟩ := h.2 i (wh i ni) a (fs.bound_l sa).2 b (fr.bound_l rb).2 ⟨sa,rb⟩
      obtain ⟨z,zp,zv⟩ := ip
      have pe := kpair_unique_l M Z.1 pp pab
      exact kpair_unique_l M Z.1 (pe ▸ zp) pr ▸ zv
  exact eq ▸ vY

end YesMetaZFC.SetTheory.Pmax
