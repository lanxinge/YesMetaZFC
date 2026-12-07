import YesMetaZFC.Model.Forcing.Proper.Elementary.FirstPreimage
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Projection
import YesMetaZFC.Model.Forcing.Proper.Master.Basic
import YesMetaZFC.Model.Forcing.TwoStep.Proper.Second
import YesMetaZFC.Model.Forcing.TwoStep.Proper.Composition

section _merged_0_Projection
/-! # 二步主条件的首阶段投影

提升 N 中的首阶段稠密集，在二步主条件下遇到其 N 内原像，再读取该条件的
第一坐标。共同加强的首坐标给出原偏序中的预稠密见证。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain}

theorem two_step_master_first_l (O : Cond_order_d M B R z) (hZF : M.Models ZF)
    {ω χ H c J d N K v q t} (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ)
    (hH : H_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) χ H)
    (hJ : ∀ x y, M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) x y J ↔
      M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) c d H J N K)
    (hElem : Selem_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω c d)
    (hC : M.mem C N) (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C)
    (hT : Name_d M B T) (hvq : KPair_d M v q t) (hm : Mstr_d M C S C N v) : Mstr_d M B R z N q := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  have hq := ((two_step_mem_l h hvq).mp hm.1).2.1
  refine ⟨hq.1, hq.2.1, fun D hDN hD r hr => ?_⟩
  obtain_dep ⟨F, hFN, hF⟩ := selem_fst_pull_l hZF hω hχ hH hJ hSub hElem hC hDN
  have hFdense : Dense_set_d M C S C F := by
    refine ⟨fun x hx => ⟨hF.1 x hx, fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) C (he ▸ hF.1 x hx)⟩,
      fun x hx _ => ?_⟩
    obtain_dep ⟨p, s, hxp, _, hp, _⟩ := (h.conditions x).mp hx
    obtain_dep ⟨a, hap, haD⟩ := hD.2 p hp.1 hp.2.1
    obtain_dep ⟨y, hya, hyx⟩ := two_step_lift_l O hZF h L hT hx hxp hap
    exact ⟨y, hyx, (hF.2 y hyx.1).mpr ⟨a, s, hya, haD⟩⟩
  obtain_dep ⟨w, hwr, hwv⟩ := two_step_lift_l O hZF h L hT hm.1 hvq hr
  obtain_dep ⟨x, hxF, hxN, j, hjw, hjx⟩ := hm.2.2 F hFN hFdense w hwv
  obtain_dep ⟨p, s, hxp, hpD⟩ := (hF.2 x (hF.1 x hxF)).mp hxF
  have hpN := (selem_kpair_coords_l I hZF hω (ZF.h_transitive_l I hZF hH) hJ hSub hElem hxN hxp).1
  obtain_dep ⟨a, u, hja, _, _, _⟩ := (h.conditions j).mp hjw.1
  have har := ((two_step_le_l h hjw.1 hwv.1 hja hwr).mp hjw.2.2).1
  have hap := ((two_step_le_l h hjw.1 (hF.1 x hxF) hja hxp).mp hjx).1
  exact_pack ⟨p, hpD, hpN, a, har, hap.2.2⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Projection

section _merged_1_Decomposition
/-! # 二步主条件的完整双向分解

(q,t) 是 N 的主条件，当且仅当 q 是 N 的主条件且 q 迫使 t 是 N[G] 的主条件。
自动入口同时构造规范 N[G] 名称，适用于任意外部非良基地模型。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain}
variable (O : Cond_order_d M B R z) (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kpair_interpretation_l M (And.left hZFC) (KP.exists_pair (ZF.modelsKP hZF))
include O

theorem two_step_master_iff_l {ω χ H c J d N K v q t μ} (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (hJ : ∀ x y, M.PairMember I x y J ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d I c d H J N K) (hElem : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N) (hC : M.mem C N) (hS : M.mem S N)
    (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (hT : Name_d M B T)
    (hv : M.mem v C) (hvq : KPair_d M v q t) (hμ : Ng_name_d M B N μ) :
    Mstr_d M C S C N v ↔ Mstr_d M B R z N q ∧ Forces_d M B R z mstr_body_m (mstr_env_l A T μ t) q :=
  ⟨fun hm => ⟨two_step_master_first_l O hZF hω hχ.isLimitOrdinal hH hJ hSub hElem hC h L hT hvq hm,
    two_step_master_second_l O hZFC hω hχ hωχ hH hJ hSub hElem hB hR hz hC hS h L hT hvq hm hμ⟩,
    fun hm => two_step_master_l O hZFC hω hχ hωχ hH hJ hSub hElem hB hR hz h L hT hv hvq hm.1 hμ hm.2⟩

/-- 一次构造 N[G] 名称及主条件的完整等价式，调用者无需额外名称选择。 -/
theorem two_step_master_decompose_l {ω χ H c J d N K v q t} (hω : M.IsOmega ω)
    (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (hJ : ∀ x y, M.PairMember I x y J ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d I c d H J N K) (hElem : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N) (hC : M.mem C N) (hS : M.mem S N)
    (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (hT : Name_d M B T)
    (hv : M.mem v C) (hvq : KPair_d M v q t) : ∃ μ, Ng_name_d M B N μ ∧
      (Mstr_d M C S C N v ↔ Mstr_d M B R z N q ∧ Forces_d M B R z mstr_body_m (mstr_env_l A T μ t) q) := by
  obtain ⟨μ, hμ⟩ := ng_name_exists_l M hZF B N
  exact ⟨μ, hμ, two_step_master_iff_l O hZFC hω hχ hωχ hH hJ hSub hElem hB hR hz hC hS h L hT hv hvq hμ⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Decomposition
