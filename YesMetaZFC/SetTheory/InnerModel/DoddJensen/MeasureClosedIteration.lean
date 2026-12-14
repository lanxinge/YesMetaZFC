import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryClosed
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureInitial
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKey

/-! # 封闭初段与大层的迭代使用同一测度
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {D Y X U i a T N b H W : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "kp" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 在任意相同长度的迭代中，小层仍是大层的成员，临界点和测度迹完全相同。 -/
theoremₛ Dj_iterate_d.closed_l (init : Dj_initial_d Y U X U) (yx : M.mem Y X)
    (closed : Dj_low_closed_d D Y X) (left : Dj_iterate_d k D Y U i a T N)
    (right : Dj_iterate_d k D X U i b H W) :
    a = b ∧ N = W ∧ M.mem T H ∧ Dj_low_closed_d b T H := by
  obtain_dep ⟨α, L₀, Q₀, G₀, K₀, V₀, c, R, ia, rec₀, si⟩ := left
  obtain_dep ⟨β, L, Q, G, K, V, d, S, ib, rec', ti⟩ := right
  obtain rfl := ia.eq Z.1 ib
  have s := (dj_history0_iff_l k).mp rec₀
  have h := (dj_history0_iff_l k).mp rec'
  obtain rfl := dj_copy_order_l k (s.elementary_l Z) (h.elementary_l Z)
  obtainₛ z, zero := ⟪∅[M]⟫
  have hi := ia.predecessor_mem
  have hz := h.diagram.order.ordinal.empty_mem_of_nonempty k ⟨i, hi⟩ zero
  obtain_dep ⟨c₀, R₀, s₀⟩ := s.root_at_l ⟨i, hi⟩ zero
  obtain_dep ⟨d₀, S₀, t₀⟩ := h.root_at_l ⟨i, hi⟩ zero
  obtain_dep ⟨sy, _, src⟩ := s.stages z D Y U c₀ R₀ s₀
  obtain_dep ⟨sx, _, dst⟩ := h.stages z D X U d₀ S₀ t₀
  obtain_dep ⟨p, m, inc, dd⟩ := dj_initial_embedding_l Z init sy.index src dst
  obtain_dep ⟨J, rec⟩ := dj_copy_record_exists_l Z s h sy sx src dst m dd
  obtain_dep ⟨_, _, _, _, _, ly, lx, cut⟩ := init
  have ty := ja_value_trans_l kp ly
  have uy : M.MemberSubset U Y := fun x hx => (cut.1 x hx).1
  have ux : M.MemberSubset U X := fun x hx => ja_value_trans_l kp lx Y yx x (uy x hx)
  have copy := (dj_copy_check_iff_l Z s h).mp rec.1
  obtain_dep ⟨q, iq⟩ := (copy.domain i).mp hi
  have zi := (h.diagram.order.ordinal.compare_eq_l Z.1 hz hi).elim Or.inl
    (fun r => r.elim Or.inr (fun iz => (zero i iz).elim))
  obtain_dep ⟨f, map⟩ := h.map_l hz hi zi
  obtain_dep ⟨A, ah, ya⟩ := (h.arrow_function_l map t₀ ti).2.2 Y yx
  obtain ⟨eq, ab, fixed⟩ := rec.identify_l Z s h hz zero yx ty inc si ti map ya iq
    (rec.covers_l Z s h hz zero yx ty inc closed i f A q map ya iq)
  subst A
  have lower := h.low_closed_l Z t₀ ti map ya closed
  have st := s.trace_model_l Z uy si
  have ht := h.trace_model_l Z ux ti
  have g := copy.stages i q c T N R d H W S iq si.2.2.1 ti.2.2.1 st.2 ht.2
  refine ⟨ab, Z.1.eq_of_same_members N W fun x => ?_, ah, lower⟩
  have test (xt : M.mem x T) := g.pred_l k st.2 ht.2 (fixed x xt)
  refine ⟨fun xn => (test (st.2.2.1 x xn)).mp xn, fun xw => ?_⟩
  have sub := (h.stages i b H W d S ti).1.ultra.base.bounds x xw
  exact (test (lower x (ht.2.2.1 x xw) (.inl sub))).mpr xw

end YesMetaZFC.SetTheory.InnerModel
