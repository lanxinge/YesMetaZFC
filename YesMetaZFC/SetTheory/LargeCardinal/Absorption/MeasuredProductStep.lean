import YesMetaZFC.SetTheory.LargeCardinal.Absorption.OldProduct
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalRankStep

/-! # 正规超幂保持旧坍缩与派生实数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 原测度给出的传递后继实际抬高临界点。完整乘积和规范实数名都在
共同低秩段，因而原滤子仍为泛型，且派生实数逐个相同。 -/
theoremₛ nm_product_step_l {Ω κ U V c X R H : M.Domain} (hw : M.IsOmega Ω)
    (wκ : M.mem Ω κ) (hκ : M.IsOrdinal κ) (hU : FilterZF.Maximal_d (ℳ := M) κ U)
    (hn : Ed_nonprincipal_d U) (complete : Ed_complete_d κ κ U) (normal : Nm_normal_d κ U)
    (rank : V_d I κ V) (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (cert : Zc_model_d I Ω c X R) (inκ : M.mem κ X)
    {ω A μ P T σ χ W : (smdl_structure_l I (R := R) source.1.2.1).Domain}
    (clock : (smdl_structure_l I (R := R) source.1.2.1).IsOmega ω)
    (rx : Vr_d X χ.val W.val) (χV : M.mem χ.val V) (WV : M.mem W.val V)
    (inside : ∀ a, a ∈ [ω,P,σ] → (smdl_structure_l I (R := R) source.1.2.1).mem a W)
    (fa : let hN := ZFC.models_zf_l (cert.native_l I Z hw)
      (smdl_structure_l I (R := R) source.1.2.1).IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hN)) A ω μ)
    (product : Fp_product_d (ZFC.models_zf_l (cert.native_l I Z hw)) ω A P T)
    (name : Rp_name_d (ZFC.models_zf_l (cert.native_l I Z hw)) ω A P σ)
    (generic : Gset_d P.val T.val P.val X H) :
    ∃ d Y S j K, ∃ target : Smem_d I d Y S, ∃ theory : Zc_model_d I Ω d Y S,
      M.TransitiveSet Y ∧ Smap_d I Ω c d X Y j ∧ Rd_entry_d κ K j ∧ M.mem κ K ∧
      let N' := smdl_structure_l I (R := S) target.1.2.1
      let hN' := ZFC.models_zf_l (theory.native_l I Z hw)
    ∃ e : (smdl_structure_l I (R := R) source.1.2.1).Domain → N'.Domain,
      Pe_d e ∧ (∀ a, Rd_entry_d a.val (e a).val j) ∧ (e ω).val = ω.val ∧
      Fp_product_d hN' (e ω) (e A) (e P) (e T) ∧ Rp_name_d hN' (e ω) (e A) (e P) (e σ) ∧
      N'.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hN')) (e A) (e ω) (e μ) ∧
      Gset_d (e P).val (e T).val (e P).val Y H ∧
      ∀ x, Rp_bg_d Z source (ZFC.models_zf_l (cert.native_l I Z hw)) ω A T H x ↔
        Rp_bg_d Z target hN' (e ω) (e A) (e T) H x := by
  obtain_dep ⟨_,_,_,_,_,_,_,d,Y,S,j,K,_,_,target,trans',_,_,_,_,map,_,_,move,strict,fixed⟩ :=
    nm_rank_step_l hZFC hw wκ hκ hU hn complete normal rank source trans inκ
  have theory := cert.map_l Z hw target.1 map
  have hN := ZFC.models_zf_l (cert.native_l I Z hw)
  have hN' := ZFC.models_zf_l (theory.native_l I Z hw)
  have eχ := fixed χ.val χ.property χV
  have eW := fixed W.val W.property WV
  have hχ := map.1.1.output_mem_of_pairMember eχ
  have hW := map.1.1.output_mem_of_pairMember eW
  have rX := (rr_rank_mem_l I (ZF.modelsKP Z) source trans χ.property W.property).mpr rx
  have rY := ((rr_rank_truth_l I).mp rX).map_l I Z hw source.1 target.1 map
    (w := Fin.cases W.val (fun _ : Fin 1 => χ.val))
    (v_sigma_m_freeClosed (.bound 1 : Term 2) .newest rfl rfl) (Fin.cases eW (fun _ => eχ))
  have ry := (rr_rank_mem_l I (ZF.modelsKP Z) target trans' hχ hW).mp ((rr_rank_truth_l I).mpr rY)
  have points x (hx : M.mem x W.val) :=
    fixed x (trans W.val W.property x hx) (v_transitive_l I rank W.val WV x hx)
  obtain_dep ⟨e,elem,values,eq,p,n,f,g,real⟩ := map.old_product_l Z hw source trans target trans' hN hN'
    rx hW ry eχ points clock inside fa product name generic
  have wW := ((source.2 ω.val W.val).mp (inside ω (by simp))).2.2
  exact_pack ⟨d,Y,S,j,K,target,theory,trans',map,move,strict,e,elem,values,eq ω wW,p,n,f,g,real⟩

end YesMetaZFC.SetTheory.LargeCardinal
