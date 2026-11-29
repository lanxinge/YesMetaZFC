import YesMetaZFC.SetTheory.Pmax.Condition.PreparationBadProjection
import YesMetaZFC.Model.Forcing.Proper.Hereditary.Correspondence
import YesMetaZFC.SetTheory.InaccessibleEnumeration

/-! # 从原 Woodin 预算选取承载坏壳的真实初段 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Prep Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 固定高于截断 δ 的地面不可达坐标 θ。初段坍缩保留 θ，且其地面 Vθ
    的名称值域恰为扩张的 Vθ。在这一实际值域上分离坏壳集，θ 同时是后段的坍缩预算。 -/
theorem co_lcoll_bad_hull_stage_l {ω κ δ θ V B R b : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsHartogsNumber I κ ω) (κδ : M.mem κ δ) (δθ : M.mem δ θ)
    (rθ : M.IsRegularCardinal I θ) (sθ : M.IsStrongLimitCardinal I θ) (rank : V_d I θ V)
    (col : Lcoll_d I ω κ δ B R) (O : Cond_order_d M B R B) (empty : ∀ x, ¬ M.mem x b)
    {G : M.Domain → Prop} (g : Generic_d M B R B G) (bg : G b)
    (e : M.Domain → (extension_l M Z B R B G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B R B G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ev : ∀ a s, Check_d M b a s → Qval_d M B R B G s (e a))
    {A : (extension_l M Z B R B G).Domain}
    (sub : ∀ B', (extension_l M Z B R B G).mem B' A → (extension_l M Z B R B G).MemberSubset B' (e κ))
    (bad : ¬ Sp_semiproper_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l O CM g)))) (e ω) (e κ) A) :
    let E := extension_l M Z B R B G
    let IE := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (preserves_zfc_l O CM g)))
    ∃ H D : E.Domain, V_d IE (e θ) H ∧ H_d IE (e θ) H ∧ E.MemberSubset (e κ) H ∧
        E.CardinalLessOrEqual IE H (e θ) ∧
        (∀ x, E.mem x H ↔ Ng_mem_d M B R B G V x) ∧
        (∀ Y, E.mem Y D ↔ Sp_bad_hull_d IE (e ω) (e κ) H A Y) ∧
        ∀ C, Cc_club_d IE (e ω) H C → ∃ Y, E.mem Y C ∧ E.mem Y D := by
  let E := extension_l M Z B R B G
  let CE := preserves_zfc_l O CM g
  let ZE := ZFC.models_zf_l CE
  let IE := kp_pair_l (ZF.modelsKP ZE)
  have κθ := rθ.isCardinal.1.transitive δ δθ κ κδ
  have wκ : M.mem ω κ := (hκ.2 ω (hw.isOrdinal K)).mpr
    (ZF.exists_inclusionInjection Z I (fun _ h => h))
  have wθ := rθ.isCardinal.1.transitive κ κθ ω wκ
  have BV := ((lcoll_on_inacc_v_mem_l CM hw wθ rθ sθ κθ rank).2 δ δ B R δθ (fun _ h => h) col).1
  obtain ⟨wE,wθE,rE,sE,_⟩ := budget_small_inaccessible_l CM hw wθ rθ sθ rank BV empty
    (g.proper b bg).1 O g bg e ei ef ev
  have eκθ : E.mem (e κ) (e θ) := (image_member_l e ei ef).mpr κθ
  have κord := rE.isCardinal.1.mem eκθ
  have wκE : E.mem (e ω) (e κ) := (image_member_l e ei ef).mpr wκ
  obtain ⟨ℓ,add,lim,_,ℓθ,_⟩ := ZF.oa_omega_bound_l ZE IE wE rE.isLimitOrdinal rE wθE eκθ
  obtain ⟨W,main⟩ := ZF.v_exists_l IE ZE lim.1
  obtain ⟨H,rH⟩ := ZF.v_exists_l IE ZE rE.isCardinal.1
  have hH := ZFC.inaccessible_hereditary_l IE CE wE wθE rE sE rH
  have WH := ZF.v_mem_l IE ZE main rH ℓθ
  obtain ⟨D,spec,stat⟩ := co_bad_hull_set_l CE wE κord wκE add main sub bad rE wθE hH WH
  obtain ⟨i,ii⟩ := ZFC.inaccessible_enumeration_l IE CE wE wθE rE sE rH
  obtain ⟨j,jj⟩ := ZF.exists_inverseBijection ZE IE ii
  have κH : E.MemberSubset (e κ) H := fun x hx => ZF.v_ordinal_mem_l IE ZE rH
    (rE.isCardinal.1.transitive (e κ) eκθ x hx)
  obtain ⟨Y,get⟩ := ng_set_l O Z g V
  have hV := ZFC.inaccessible_hereditary_l I CM hw wθ rθ sθ rank
  have hY := (h_generic_l O CM g hw rθ wθ hV BV bg e ei ef ev get).2
  have same := h_unique_l IE ZE.1 hY hH
  exact ⟨H,D,rH,hH,κH,⟨j,jj.1⟩,same ▸ get,spec,stat⟩

end YesMetaZFC.SetTheory.Pmax
