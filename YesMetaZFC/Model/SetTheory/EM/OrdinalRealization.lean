import YesMetaZFC.Model.SetTheory.EM.BlueprintQuotient
import YesMetaZFC.Model.SetTheory.EM.InitialSegment

/-! # 一个实际主蓝图的全部序数初段实现

原可测见证产生同一 U、不可分辨集 H、κ 长递增枚举 e 和实际主蓝图 D。
对每个 α≤κ，使用 e[α] 中的项，始终保留 D；该蓝图商与旧取值商中的
精确标准项像双射并保持成员关系。这里给出测度源的实例，不冒称塔极限 B_N。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 同一个真实蓝图同时实现所有指定序型的初段；所有数据均从原可测见证生产。 -/
theorem bp_ordinal_family_l (hM : M.Models ZFDC) {ω κ μ c X R B u : M.Domain}
    (hω : M.IsOmega ω)
    (meas : Measurable_d (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) κ)
    (hμκ : M.mem μ κ)
    (hμ : M.IsInfiniteCardinal (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) ω μ)
    (bound : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) B μ)
    (source : Smem_d (kp_pair_l (ZF.modelsKP (ZFDC.models_zf_l hM))) c X R)
    (transitive : M.TransitiveSet X) (hκX : M.MemberSubset κ X) (hBX : M.MemberSubset B X)
    (hu : M.mem u X) :
    let hZF := ZFDC.models_zf_l hM
    let I := kp_pair_l (ZF.modelsKP hZF)
    let ext := smem_ext_l I source.1 source.2 transitive hZF.1
    ∃ U H e Cf Q S P Tf J A Ff D Cw Sw T Dw K,
    ∃ weak : Wsk_d I ω c X u Cw Sw T Dw K,
    ∃ family : Mc_family_d (ZF.modelsKP hZF) ω κ c X B u Cf Q S P Tf J A Ff,
    ∃ blueprint : Bp_set_d I ω c X B u H J D,
    ∃ ind : Mc_indiscernible_d I ω c X B u H,
      (FilterZF.Maximal_d (ℳ := M) κ U ∧ Ed_nonprincipal_d U ∧ Ed_complete_d κ κ U ∧
        Nm_normal_d κ U ∧ M.mem H U ∧ M.IsSetBijectionFromTo I e κ H ∧ M.IsIncreasingOrdinalSequence I e κ) ∧
      ∀ α, M.IsOrdinal α → M.MemberSubset α κ → ∃ L f, ∃ sub : M.MemberSubset L H,
        Bp_initial_d I e α L ∧ M.IsSetBijectionFromTo I f α L ∧ M.IsIncreasingOrdinalSequence I f α ∧
        let Γ := bq_structure_l hZF hω meas.1.1 source.1 hκX hBX weak ext family blueprint ind sub
        let Δ := bq_image_structure_l hZF hω weak (R := R) (B := B) (κ := κ) (L := L)
        let v := bq_image_l hZF hω meas.1.1 source.1 hκX hBX weak ext family blueprint ind sub
        (Function.Injective v ∧ Function.Surjective v) ∧
          (∀ x y : Γ.Domain, Γ.mem x y ↔ Δ.mem (v x) (v y)) ∧
          (_root_.WellFounded
            (smdl_structure_l I (R := R) (And.left (And.right source.1))).mem →
              _root_.WellFounded Γ.mem) := by
  dsimp only
  let hZF := ZFDC.models_zf_l hM
  let I := kp_pair_l (ZF.modelsKP hZF)
  let ext := smem_ext_l I source.1 source.2 transitive hZF.1
  obtain_dep ⟨U, H, e, Cf, Q, S, P, Tf, J, A, Ff, D,
      hU, nonprincipal, complete, normal, hH, he, hei, ind, family, blueprint⟩ :=
    bp_measurable_exists_l hM I hω meas hμκ hμ c X B u bound
  obtain_dep ⟨Cw, Sw, T, Dw, K, weak⟩ := wsk_exists_l I hZF hω c hu
  refine_pack ⟨U, H, e, Cf, Q, S, P, Tf, J, A, Ff, D, Cw, Sw, T, Dw, K,
    weak, family, blueprint, ind, ⟨hU, nonprincipal, complete, normal, hH, he, hei⟩, ?_⟩
  intro α hα subα
  obtain_dep ⟨L, f, initial, sub, _, hf, hfi⟩ := bp_initial_exists_l I hZF hα subα he.1.1 hei
  refine_pack ⟨L, f, sub, initial, hf, hfi, ?_, ?_, ?_⟩
  · exact bq_image_bijective_l hZF hω meas.1.1 source.1 hκX hBX weak ext family blueprint ind sub
  · exact bq_image_member_l hZF hω meas.1.1 source.1 hκX hBX weak ext family blueprint ind sub
  · intro hw
    exact (bq_external_wf_l hZF hω meas.1.1 source.1 hκX hBX weak ext family blueprint ind sub hw).1

end YesMetaZFC.SetTheory.Internal
