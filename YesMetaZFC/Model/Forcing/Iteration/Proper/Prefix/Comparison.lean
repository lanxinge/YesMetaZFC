import YesMetaZFC.Model.Forcing.Iteration.Names.ProjectionName
import YesMetaZFC.Model.Forcing.Iteration.Names.QuotientOrder
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 变动主前缀对旧商名称的逐阶段比较

在决定原名称的每个分支上，当前主前缀加强旧条件的当前阶段限制。
当前前缀尚不覆盖整个旧条件的支撑，因此比较必须保留目标限制的阶段参数。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_cut_lower_d / row_cut_lower_m (α B R b D N τ p β V q) in M using I :=
  ⟪∀ r a v c, row_dec_sat_l(α, B, R, b, D, N, τ, c, r, a, v) → below_sat_l(B, R, B, c, p) →
    (∀ w t, row_splice_sat_l(α, c, q, w) → Formula.satisfies_isRestriction_iff(t, r, β) →
    entry_sat_l(w, t, V))⟫


/-- 原主前缀本身给出比较的起点；不需要主性或集合论公理。 -/
theorem row_cut_base_l (hE : Extensional M) (hP : ∀ a b, ∃ p, Pair_d M p a b) {α B R b D N τ p}
    (h : Row_stage_d M α B R b) (hp : M.mem p B) :
    Row_cut_lower_d (kpair_interpretation_l M hE hP) α B R b D N τ p α R p := by
  intro r a v c hc _ w t hw ht
  obtain_dep ⟨_, _, _, har, _, hca, _⟩ := hc
  have he := har.eq hE ht
  have hwc := row_splice_absorb_l hE (h.rows p hp) hw
  subst t; subst w
  exact hca.2.2

/-- 实际投影名称之下的尾部加强，正是对原名称的当前阶段限制的比较。 -/
theorem row_cut_project_l (hZF : M.Models ZF) {ω χ H c J d N S α B R b D τ p β E T f σ q}
    (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ)
    (hH : H_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) χ H)
    (hJ : ∀ x y, M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) x y J ↔
      M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) c d H J N S)
    (hElem : Selem_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω c d)
    (hβN : M.mem β N) (hαβ : M.MemberSubset α β) (h : Row_stage_d M α B R b)
    (hf : Row_proj_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β D E f)
    (hApp : Check_app_d M B R B b f τ σ)
    (hl : Row_quot_lower_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R b E T N σ p q) :
    Row_cut_lower_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R b D N τ p β T q := by
  intro r a v c hc hcp w t hw ht
  obtain_dep ⟨hr, hrN, ha, har, hrv, hca, heq⟩ := hc
  obtain_dep ⟨x, hx, hrx⟩ := hf.1.2.2 r hr
  have hxr := ((hf.2 r x).mp hrx).2
  have hxN := selem_restriction_l hZF hω hχ hH hJ hSub hElem hβN hrN hxr
  obtain_dep ⟨u, hxu, _, _⟩ := zf_check_l M hZF h.base x
  have hσu := hApp c r x v u ⟨hcp.1, hcp.2.1, h.top c hcp.1⟩ hrx hrv hxu heq
  have hxt := hxr.eq hZF.1 ht
  exact hxt ▸ hl x a u c ⟨hx, hxN, ha, hxr.trans har hαβ, hxu, hca, hσu⟩ hcp w hw

end YesMetaZFC.Model.Forcing.Internal
