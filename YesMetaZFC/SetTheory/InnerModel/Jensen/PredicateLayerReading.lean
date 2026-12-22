import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeightImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalLayer
import YesMetaZFC.Model.SetTheory.Internal.QuotientFormula

/-! # 带谓词名字中可定义的实际高度初段

层级公式读出完整初段，序数截面公式核对它的实际高度。
只读取当前结构拥有的谓词迹，外部谓词不作参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable {N : Structure.{u}} {l : Nat} {σ : Env N l} {D₀ : UnarySchema l} {G₀ : BinarySchema l}
    {name : N.Domain → M.Domain → Prop} (dst : Spred_d I c X Q R)
local_alias "J" => smdl_structure_l I (R := R) dst.1.2.1

theoremₛ ja_layer_def_l (oa : M.IsOrdinal a) (lx : Ja_value_d A a X)
    (cut : Ra_cut_d A X Q) (read : Iq_read_d (N := J) D₀ G₀ σ (fun p x => name p x.val)) :
    Iq_def_d (N := J) σ (fun p x => name p x.val)
      (fun y : Fin 2 → J.Domain => Ra_layer_d A (y 0).val (y 1).val) := by
  have tx := ja_value_trans_l K lx
  have cl := ja_value_closed_l K oa (ja_value_trace_l K oa lx cut)
  let s : Formula 1 2 := ra_height_part_m (.bound 0) (.bound 1)
  have cs : s.FreeClosed := by simp -implicitDefEqProofs [s]
  have closed : (Definitional.Formula.conj (pr_level_m (.bound 1)) (pr_base_m s)).FreeClosed := by
    simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,cs]
  apply read.define_l _ closed
  intro η
  let U := (η.bound 1).val
  have same x (xu : M.mem x U) : M.mem x Q ↔ M.mem x A :=
    ⟨fun h => (cut.1 x h).2,cut.2 x (tx _ (η.bound 1).property _ xu)⟩
  have height : Formula.satisfies η (pr_base_m s) ↔ Ra_height_d (η.bound 0).val U := by
    apply (pr_base_sat_l I k dst tx η s (ra_height_part_delta_l ..)).trans
    exact (ra_height_part_sat_l k ..).trans ra_height_part_iff_l
  apply (Formula.satisfies_conj_iff ..).trans
  apply (and_congr (pr_level_sat_l I Z dst tx cl η (.bound 1)) height).trans
  exact ⟨fun ⟨⟨i,oi,h⟩,ht⟩ => ⟨i,oi,ja_value_congr_l K oi h same,ht⟩,
    fun ⟨i,oi,h,ht⟩ => ⟨⟨i,oi,ja_value_congr_l K oi h (fun x hx => (same x hx).symm)⟩,ht⟩⟩

end YesMetaZFC.SetTheory.InnerModel
