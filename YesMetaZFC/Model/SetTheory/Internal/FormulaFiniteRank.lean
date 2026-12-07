import YesMetaZFC.Model.SetTheory.Internal.Theory
import YesMetaZFC.SetTheory.CumulativeFinite
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 实际内部公式码的遗传有限秩 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)

/-- 公式程序的实际内部定义域有限，所有指令也在同一 Vω 中。 -/
theorem sformula_finite_rank_l {ω V a n F k : M.Domain} (hw : M.IsOmega ω)
    (rank : V_d I ω V) (ha : Sformula_d I ω a n F k) : M.mem a V := by
  let kp := ZF.modelsKP z
  have ow := hw.isOrdinal kp
  have lim : M.IsLimitOrdinal ω := ⟨ow,hw.1.1.imp (fun _ h => h.2),fun i iw => by
    obtain_dep ⟨j,s,jw⟩ := hw.1.2 i iw
    exact ⟨j,jw,s.predecessor_mem⟩⟩
  have num {i} (iw : M.mem i ω) : M.mem i V := ZF.v_ordinal_mem_l I z rank iw
  obtain ⟨P,pair⟩ := ZF.exists_cartesianProduct z I ω ω
  obtain ⟨Q,triple⟩ := ZF.exists_cartesianProduct z I ω P
  have sub q (hq : M.mem q Q) : M.mem q V := by
    obtain_dep ⟨i,iw,p,hp,ip⟩ := (triple q).mp hq
    obtain_dep ⟨j,jw,l,lw,jl⟩ := (pair p).mp hp
    exact ZF.v_kpair_mem_l z lim rank (num iw) (ZF.v_kpair_mem_l z lim rank (num jw) (num lw) jl) ip
  obtain_dep ⟨aF,hF,hk⟩ := ha
  have fn : M.IsSetFunctionFromTo I F n V := ⟨hF.2.1.2.1,hF.2.1.2.2,fun i hi => by
    obtain ⟨c,ic⟩ := (hF.2.1.2.2 i).mp hi
    exact ⟨c,sub c (sfm_node_mem_l I z hw pair triple (ow.transitive n hF.1 i hi) (hF.2.2 i c ic)),ic⟩⟩
  obtain_dep ⟨_,_,_,fV⟩ := ZF.v_finite_function_of_mem_l z hw lim rank (num hF.1) hF.1 fn
  exact ZF.v_kpair_mem_l z lim rank fV (num (ow.transitive n hF.1 k hk)) aF

end YesMetaZFC.SetTheory.Internal
