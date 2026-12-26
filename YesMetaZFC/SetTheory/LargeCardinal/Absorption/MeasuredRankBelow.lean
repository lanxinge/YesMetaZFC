import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredRankQuery
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasuredRankTruth
open scoped YesMetaZFC.Tactic.Slim

/-! # 乘积查询在可测基数以下的真实 ZFC 秩层

整列 Woodin、两个实参数和谓词均逐项保留。乘积、名字及判定证书
在较小秩层内部存在即可。这使生成的查询树也位于原可测基数以下。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (Z : M.Models ZF) (ψ : Formula 1 3) (hc : ψ.FreeClosed) in
set_predicate Nv_top_d / nv_top_m (ω A U x y) bound in M
    using Z,Z.1,(kp_pair_l (ZF.modelsKP Z)),ψ,hc :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ wd_sequence_sat_l(ω,A) ∧
    ∃ μ P R σ o t u, Formula.satisfies_isFunctionFromTo_iff(A,ω,μ) ∧
      fp_product_sat_l(ω,A,P,R) ∧ Rp_lar_d(ω,A,P,R,U,σ) ∧ Rp_ready_d(ω,A,P,R,U) ∧
      Formula.satisfies_isEmpty_iff(o) ∧ check_sat_l(o,x,t) ∧ check_sat_l(o,y,u) ∧
      force_at_anchor_sat_l(rowₛ[σ,t,u] ,P,R,P,o,σ)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theoremₛ Lw_rank_d.below_l {ω A κ U} {φ : Formula 1 (2+2)} (hc : φ.FreeClosed)
    {x : Fin 2 → M.Domain} (meas : Measurable_d I κ) (initial : Lw_rank_d CM ω A κ U φ x) :
    ∃ α, M.mem α κ ∧ Lw_rank_d CM ω A α U φ x := by
  obtain ⟨b,V,W,rank,m,cert,hw,w,d,μ,B,Q,R,σ,o,y,ew,ed,eb,ey,clock,seq,fa,prod,name,ready,
    empty,t,check,forced⟩ := initial
  let N := smdl_structure_l I (R := W) m.1.2.1
  have zn := ZFC.models_zf_l (cert.native_l I Z hw)
  let ρ : Env N 5 := envₛ[w,d,B,y 0,y 1]
  let ψ := fp_pair_truth_m (n := 2) φ
  have closed := fp_pair_truth_closed_l (n := 2) hc
  have input : Formula.satisfies ρ (nv_top_m ψ) := by
    apply (nv_top_sat_l zn ψ closed ρ).mpr
    refine ⟨clock,seq,μ,Q,R,σ,o,t 0,t 1,fa,prod,name,ready,empty,check 0,check 1,?_⟩
    exact (forces_env_l zn.1 _ closed _ _ (by rowₛ) o).mp forced
  let v : Fin 5 → M.Domain := [ω,A,U,x 0,x 1].get
  have truth : St_d V (nv_top_m ψ) v := by
    have ne : Nonempty {a // M.mem a V} := ⟨w⟩
    exact ⟨ne,⟨ρ.bound,ρ.free⟩,by rowₛ [ew,ed,eb,ey 0,ey 1] ,
      (smem_formula_l I m ne _ ⟨ρ.bound,ρ.free⟩).mpr input⟩
  obtain ⟨α,X,ak,wa,reg,strong,rx,ne,η,vals,sat⟩ :=
    nm_rank_truth_l CM hw meas rank (nv_top_m_freeClosed ψ closed) truth
  obtain ⟨c,T,model,native⟩ := zc_inaccessible_l CM hw wa reg strong rx
  let L := smdl_structure_l I (R := T) model.1.2.1
  have zl := ZFC.models_zf_l (native.native_l I Z hw)
  let ξ : Env L 5 := ⟨η.bound,η.free⟩
  have h := (nv_top_sat_l zl ψ closed ξ).mp ((smem_formula_l I model ne _ η).mp sat)
  obtain ⟨real,chain,ν,P,H,r,e,a,u,fn,pr,lar,ok,zero,ca,cu,top⟩ := h
  let z : Fin 2 → L.Domain := [ξ.bound 3,ξ.bound 4].get
  let q : Fin 2 → L.Domain := [a,u].get
  refine ⟨α,ak,c,X,T,rx,model,native,hw,ξ.bound 0,ξ.bound 1,ν,ξ.bound 2,P,H,r,e,z,
    vals 0,vals 1,vals 2,?_,real,chain,fn,pr,lar,ok,zero,q,?_,?_⟩
  · rowₛ [vals 3,vals 4]
  · rowₛ [ca,cu]
  · exact (forces_env_l zl.1 _ closed _ _ (by rowₛ) e).mp top

end YesMetaZFC.SetTheory.LargeCardinal
