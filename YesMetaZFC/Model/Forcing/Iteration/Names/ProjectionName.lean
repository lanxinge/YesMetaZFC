import YesMetaZFC.Model.Forcing.Proper.Elementary.Restriction
import YesMetaZFC.Model.Forcing.Check.Order
import YesMetaZFC.Model.Forcing.Iteration.Names.Quotient
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 旧条件名称的前缀投影

限制映射是模型内唯一确定的集合函数。将它应用于任意商条件名称后，得到
较短阶段的商条件名称；内部初等性保证投影仍取值于同一个 N。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_proj_d / row_proj_m (β D E f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, D, E) ∧ (∀ r a, entry_sat_l(r, a, f) ↔ r ∈ D ∧
    Formula.satisfies_isRestriction_iff(a, r, β))⟫


theorem row_proj_exists_l (hZF : M.Models ZF) {β E S D V}
    (k : Row_link_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β E S D V) :
    ∃ f, Row_proj_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β D E f := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let ρ : Env M 1 := ⟨fun _ => β, fun _ => β⟩
  let φ : BinarySchema 1 := { code := closedₛ Formula.isRestriction kpair_convention_l .newest (.bound 1) (.bound 2) }
  have hφ r a : φ.denote ρ r a ↔ M.IsRestrictionOf I a r β := readₛ Formula.satisfies_isRestriction_iff I _ _ _ _
  obtain_dep ⟨f, hf, he⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := D) (target := E)
    (fun r hr => (k.restrict r hr).elim fun a ha => ⟨a, (hφ r a).mpr ha.2⟩)
    (fun r _ a b ha hb => ((hφ r a).mp ha).eq hZF.1 ((hφ r b).mp hb)) (by
      intro r a hr ha
      obtain_dep ⟨b, hb, hbr⟩ := k.restrict r hr
      exact (((hφ r a).mp ha).eq hZF.1 hbr).symm ▸ hb)
  exact ⟨f, hf, fun r a => (he r a).trans (and_congr_right fun _ => hφ r a)⟩

/-- 自动构造前缀名称、实际限制函数及其函数值力迫；p 和 N 始终保持不变。 -/
theorem row_project_name_l (hZF : M.Models ZF) {ω χ H c J d N S α B R b β E T D V τ p K}
    (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ)
    (hH : H_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) χ H)
    (hJ : ∀ x y, M.PairMember (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) x y J ↔
      M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) c d H J N S)
    (hElem : Selem_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) ω c d)
    (hβN : M.mem β N) (hαβ : M.MemberSubset α β) (h : Row_stage_d M α B R b)
    (k : Row_link_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β E T D V)
    (hK : Row_quot_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B b D N K)
    (hτ : Name_d M B τ) (hτK : Mem_force_d M B R B p τ K) : ∃ σ K' f F,
    Name_d M B σ ∧ Row_quot_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B b E N K' ∧
    Row_proj_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β D E f ∧ Check_d M b f F ∧
    Check_app_d M B R B b f τ σ ∧
    Mem_force_d M B R B p σ K' ∧ Rel_force_d M B R B F p τ σ := by
  obtain ⟨f, hf⟩ := row_proj_exists_l hZF k
  obtain_dep ⟨σ, c', d', F, hσ, hc', _, hF, hForce, hApp⟩ := check_apply_l h.order hZF h.base hf.1 hτ
  obtain ⟨K', hK'⟩ := row_quot_exists_l hZF h.base α E N
  have hτc := row_quot_subset_l hZF h.order h.base hK (fun _ hr _ => hr) hc' (h.top p hτK.1) hτK
  have hrel := (hForce p ⟨hτK.1, (fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ hτK.1)), h.top p hτK.1⟩ hτc).2
  refine_pack ⟨σ, K', f, F, hσ, hK', hf, hF, hApp, mem_force_dense_l h.order hτK.1 (fun q hq => ?_), hrel⟩
  obtain_dep ⟨r, hrq, s, a, v, hs, hsN, ha, has, hsv, hra, heq⟩ := row_quot_decide_l hK hτK q hq
  obtain_dep ⟨x, hx, hsx⟩ := hf.1.2.2 s hs
  have hxs := ((hf.2 s x).mp hsx).2
  have hxN := selem_restriction_l hZF hω hχ hH hJ hSub hElem hβN hsN hxs
  obtain_dep ⟨u, hxu, hun, _⟩ := zf_check_l M hZF h.base x
  have hσu := hApp r s x v u ⟨hrq.1, hrq.2.1, h.top r hrq.1⟩ hsx hsv hxu heq
  have huK := mem_force_entry_l h.order hZF hrq.1 hun ha
    ((hK'.2 u a).mpr ⟨ha, x, hx, hxN, hxs.trans has hαβ, hxu⟩) hra.2.2
  exact ⟨r, hrq, mem_force_left_l h.order hZF hun hσ hK'.1 (eq_force_symm_l hZF hσ hun hσu) huK⟩

end YesMetaZFC.Model.Forcing.Internal
