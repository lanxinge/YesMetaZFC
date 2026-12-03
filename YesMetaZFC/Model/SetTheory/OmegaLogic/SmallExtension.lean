import YesMetaZFC.Model.SetTheory.OmegaLogic.RankImage
import YesMetaZFC.Model.SetTheory.Reflection.RankImage
import YesMetaZFC.Model.Forcing.Ground.RankExtension

/-! # 小力迫下的 Ω 秩层真值

同一泛型限制到地面不可达秩层。该秩层的名字商在全扩张中呈示为实际秩层，
规范参数按原地参数读取，全部内部理论与句码真值因而可在任一扩张中计算。
-/
namespace YesMetaZFC.SetTheory.OmegaLogic
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))
variable {X c R : M.Domain} (s : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) c X R)
local notation "N" => smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l C))) (R := R) (And.left (And.right (And.left s)))

/-- 在真实小泛型扩张中，原生秩模型与整个地模型给出同一 Ω 秩反例。 -/
theorem ol_small_extension_l {δ : M.Domain} (w : (N).Domain) (hw : M.IsOmega w.val) (above : M.mem w.val δ)
    (regular : M.IsRegularCardinal I δ) (strong : M.IsStrongLimitCardinal I δ) (rank : V_d I δ X)
    (zN : (N).Models ZF) {B S z : (N).Domain} (ON : Cond_order_d N B S z)
    {G : M.Domain → Prop} (g : Generic_d M B.val S.val z.val G) {b : M.Domain} (gb : G b)
    (e : M.Domain → (extension_l M Z B.val S.val z.val G).Domain) (ei : Function.Injective e)
    (ef : ∀ a y, (extension_l M Z B.val S.val z.val G).mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B.val S.val z.val G t (e a)) :
    let O := image_cond_order_l (ZF.modelsKP zN) Z.1 Subtype.val (fun _ _ h => Subtype.ext h)
      (smem_full_l I s (v_transitive_l I rank)) ON
    let gN := g.ground_pull_l (ZF.modelsKP zN) Z.1 Subtype.val (fun _ _ h => Subtype.ext h)
      (smem_full_l I s (v_transitive_l I rank))
    let L := extension_l N zN B S z (G ∘ Subtype.val)
    let J := kp_pair_l (ZF.modelsKP (preserves_zf_l O Z g))
    let K := kp_pair_l (ZF.modelsKP (preserves_zf_l ON zN gN))
    let bN : (N).Domain := ⟨b,v_transitive_l I rank B.val B.property b (g.proper b gb).1⟩
    ∃ k : (N).Domain → L.Domain, (∀ a t, Check_d N bN a t → Qval_d N B S z (G ∘ Subtype.val) t (k a)) ∧
      ∀ α, (N).IsOrdinal α → ∀ T a : (N).Domain,
        (Ol_rank_d K (k w) (k α) (k T) ↔ Ol_rank_d J (e w.val) (e α.val) (e T.val)) ∧
        (Ol_sentence_d K (k w) (k α) (k a) ↔ Ol_sentence_d J (e w.val) (e α.val) (e a.val)) := by
  let L := extension_l N zN B S z (G ∘ Subtype.val)
  have tr := v_transitive_l I rank
  have f := smem_full_l I s tr
  have inj : Function.Injective (Subtype.val : (N).Domain → M.Domain) := fun _ _ h => Subtype.ext h
  let O := image_cond_order_l (ZF.modelsKP zN) Z.1 Subtype.val inj f ON
  let gN := g.ground_pull_l (ZF.modelsKP zN) Z.1 Subtype.val inj f
  let ZE := preserves_zf_l O Z g
  let ZL := preserves_zf_l ON zN gN
  obtain ⟨Y,_,rY,j,ji,jY,jf,jv,_,_⟩ := rank_extension_l C s hw above regular strong rank zN ON g gb e ei ef ec
  let bN : (N).Domain := ⟨b,tr B.val B.property b (g.proper b gb).1⟩
  obtain ⟨k,kc,kf,ki⟩ := check_map_l ON zN gN (b := bN) gb
  have fixed a : j (k a) = e a.val := by
    obtain ⟨t,ct,_,_⟩ := zf_check_l N zN (gN.proper bN gb).1 a
    exact qval_unique_l (jv t (k a) (kc a t ct))
      (ec a.val t.val (image_check_l Subtype.val inj f (ZF.modelsKP zN) Z.1 ct))
  let nX : Nonempty {x // M.mem x X} := ⟨w⟩
  let ρ : Env (rt_model_l X nX) 1 := ⟨fun _ => w,fun _ => w⟩
  have wN : (N).IsOmega w := (Formula.satisfies_isOmega_iff _ .newest).mp
    ((smem_formula_l I s nX (Formula.isOmega .newest) ρ).mp
      ((Formula.satisfies_isOmega_iff ρ .newest).mpr (rt_omega_l tr nX Z.1 w hw)))
  have wL := image_omega_l (hEN := ZL.1) k ki kf zN (internal_foundation_l ON zN gN) wN
    (fun A => KP.difference_exists_d (ZF.modelsKP ZL) A (k w))
  refine ⟨k,kc,fun α oa T a => ?_⟩
  have αL := image_ordinal_l k ki kf zN.1 (internal_foundation_l ON zN gN) oa
  obtain ⟨V,rV⟩ := ZF.v_exists_l (kp_pair_l (ZF.modelsKP ZL)) ZL αL
  have rV' := image_v_of_rank_range_l (ZF.modelsKP ZL) (ZF.modelsKP ZE) j ji jf rY jY rV
  exact ⟨by simpa only [fixed] using ol_rank_image_l ZL ZE j ji jf (T := k T) wL rV rV',
    by simpa only [fixed] using ol_sentence_image_l ZL ZE j ji jf (a := k a) wL rV rV'⟩

end YesMetaZFC.SetTheory.OmegaLogic
