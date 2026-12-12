import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCritical
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalNameRange

/-! # 单测度迭代中低序数参数的原像 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 迭代层中由原临界点以下的序数叶生成的对象沿实际箭头回到源层。 -/
theorem Dj_history_d.lower_code_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a Y W c R b N S d T f ω y P A : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a Y W c R) (sj : Dj_at_d Q K V j b N S d T)
    (cut : Ra_cut_d S N A) (p : Ra_pc_param_d (ZF.modelsKP Z) ω A N y P)
    (low : M.MemberSubset P a) : ∃ x, Rd_entry_d x y f := by
  let k := ZF.modelsKP Z
  let Kp := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨st, B, src⟩ := h.stages i a Y W c R si
  obtain_dep ⟨en, C, dst⟩ := h.stages j b N S d T sj
  have eq := ra_cut_unique_l Z.1 dst.1 cut
  subst C
  obtain_dep ⟨s, os, hs⟩ := st.level
  obtain_dep ⟨t, ot, ht⟩ := en.level
  have e := (h.elementary_l Z).arrows i j f c Y B R d N A T ij si.2.2.1 sj.2.2.1 src.2 dst.2
  exact ra_pc_param_range_l I Z os ot (ja_value_trace_l Kp os hs src.1) (ja_value_trace_l Kp ot ht cut)
    ⟨c, R, d, T, src.2, dst.2, e⟩ p (fun q hq => ⟨q, h.fixed_l Z ij si.1 (low q hq)⟩)

/-- 完整有限序数参数位于源临界点以下时，统一 Σ₁ 求值得到的值沿实际迭代箭头回拉。 -/
theorem Dj_history_d.lower_ordinal_name_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a Y W c R b N S d T f ω y p A E H : M.Domain}
    (hw : M.IsOmega ω) (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a Y W c R) (sj : Dj_at_d Q K V j b N S d T)
    (cut : Ra_cut_d S N A) (eN : M.mem E N) (hN : M.mem H N) (name : Ra_si_name_d A E H p y)
    (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω p) (low : M.MemberSubset p a) : ∃ x, Rd_entry_d x y f := by
  let k := ZF.modelsKP Z
  let Kp := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨st, B, src⟩ := h.stages i a Y W c R si
  obtain_dep ⟨en, C, dst⟩ := h.stages j b N S d T sj
  have eq := ra_cut_unique_l Z.1 dst.1 cut
  subst C
  obtain_dep ⟨s, os, hs⟩ := st.level
  obtain_dep ⟨t, ot, ht⟩ := en.level
  have e := (h.elementary_l Z).arrows i j f c Y B R d N A T ij si.2.2.1 sj.2.2.1 src.2 dst.2
  exact ra_si_name_range_l I Z hw os ot (ja_value_trace_l Kp os hs src.1) (ja_value_trace_l Kp ot ht cut)
    ⟨c, R, d, T, src.2, dst.2, e⟩ eN hN name fin (fun q hq => ⟨q, h.fixed_l Z ij si.1 (low q hq)⟩)

end YesMetaZFC.SetTheory.InnerModel
