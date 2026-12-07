import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateSequence
import YesMetaZFC.SetTheory.Pmax.Hull.CollapsedAlphabet

/-! # 公式模板的有限固定参数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 配对表可以在选壳前一次选定。两个实际集合均属于原遗传片段。 -/
theorem kq_pair_hmem_l {ω θ K : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal θ)
    (wθ : M.mem ω θ) (hK : H_d I θ K) :
    ∃ L J, M.mem L K ∧ M.mem J K ∧ M.IsCartesianProduct I L ω ω ∧ M.IsSetFunctionFromTo I J L ω ∧
      ∀ a b k, Kq_pair_d L J a b k ↔ M.mem a ω ∧ M.mem b ω ∧ Oc_pair_d I a b k := by
  obtain_dep ⟨L,J,prod,fn,table⟩ := kq_pair_table_l Z hw
  have wK := ZF.h_ordinal_l I Z lim hK wθ
  have lK := ZF.h_product_limit_l Z hw lim wθ hK wK wK prod
  exact_pack ⟨L,J,lK,kq_function_hmem_l Z hw lim wθ hK lK wK fn,prod,fn,table⟩

/-- 有限种子进入坍塌图以后，配对定义域和表的原像就是原集合。 -/
theorem kq_pair_preimage_l {ω X c R Y d S j L J L' J' : M.Domain}
    (hw : M.IsOmega ω) (trX : M.TransitiveSet X) (trY : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (kx : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (ky : (smdl_structure_l I (R := S) dst.1.2.1).Models KP)
    (wX : M.mem ω X) (ll : Rd_entry_d L' L j) (jj : Rd_entry_d J' J j)
    (prod : M.IsCartesianProduct I L ω ω) (fn : M.IsSetFunctionFromTo I J L ω) :
    L' = L ∧ J' = J := by
  have ww := map.omega_l I Z hw trX trY src dst wX
  have pp := (mh_product_collapse_l Z hw src dst trX trY map kx ky ll ww ww).mpr prod
  have eq := Z.1.eq_of_same_members L' L fun p => (pp p).trans (prod p).symm
  subst L'
  have pre := (map.function_l Z hw trX trY src dst ll ww jj).mpr (fn0_of_function_l kp fn)
  have fix := (kq_pair_fixed_l Z hw trX trY src dst map wX (map.1.1.input_mem_of_pairMember ll)
    (map.1.1.input_mem_of_pairMember jj) prod (fn0_function_l kp pre)).2
  exact ⟨rfl,map.1.1.1.2 J' J' J fix jj⟩

end YesMetaZFC.SetTheory.Pmax
