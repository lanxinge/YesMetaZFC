import YesMetaZFC.Model.SetTheory.ReducedPower.Projection
import YesMetaZFC.Model.SetTheory.ReducedPower.RelationNormalize

/-! # 分量映射的恒等、复合及常值交换律

证明只读取实际图的代表方程与商投影，不重新选择商代表。坐标复合的结合律
在代表层成立后，函数图单值性将它下降到全部等价类。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ rs_projection_id_l {D X U G p C K j t}
    (hp : Rp_map_d I D X U G p C) (hj : M.IsSetFunctionFromTo I j C C)
    (ht : ∀ v w, Rd_entry_d v w t ↔ M.mem v D ∧ v = w)
    (hK : ∀ f g, M.PairMember I f g K ↔ M.mem f G ∧ M.mem g G ∧ Cp0_d D D X t f g)
    (hl : Rp_lift_d I K p p j) : ∀ B A, M.PairMember I B A j ↔ M.mem B C ∧ B = A := by
  have fixed B (hB : M.mem B C) : M.PairMember I B B j := by
    obtainₛ f from (hp.range B).mp hB
    chaseₛ [hp.projection] as hfG : M.mem f G
    have hF := hp.functions f hfG
    have hcp : Cp0_d D D X t f f := ⟨hF, fun v hv => by
      chaseₛ⟩
    exact hl f f B B ((hK f f).mpr ⟨hfG, hfG, hcp⟩) hf hf
  chaseₛ

theoremₛ rs_projection_comp_l {D₀ D₁ D₂ X U₀ U₁ U₂ G₀ G₁ G₂ p₀ p₁ p₂ C₀ C₁ C₂ K₀₁ K₁₂ K₀₂ j₀₁ j₁₂ j₀₂ t s u}
    (hp₀ : Rp_map_d I D₀ X U₀ G₀ p₀ C₀) (hp₁ : Rp_map_d I D₁ X U₁ G₁ p₁ C₁) (hp₂ : Rp_map_d I D₂ X U₂ G₂ p₂ C₂)
    (ht : Fn0_d D₁ D₀ t) (hs : Fn0_d D₂ D₁ s) (hu : Cp0_d D₂ D₁ D₀ s t u)
    (hK₀₁ : M.IsSetFunctionFromTo I K₀₁ G₀ G₁) (hK₁₂ : M.IsSetFunctionFromTo I K₁₂ G₁ G₂)
    (k₀₁ : ∀ f g, M.PairMember I f g K₀₁ → Cp0_d D₁ D₀ X t f g)
    (k₁₂ : ∀ f g, M.PairMember I f g K₁₂ → Cp0_d D₂ D₁ X s f g)
    (k₀₂ : ∀ f g, M.mem f G₀ → M.mem g G₂ → Cp0_d D₂ D₀ X u f g → M.PairMember I f g K₀₂)
    (hj₀₁ : M.IsSetFunctionFromTo I j₀₁ C₀ C₁) (hj₁₂ : M.IsSetFunctionFromTo I j₁₂ C₁ C₂)
    (hj₀₂ : M.IsSetFunctionFromTo I j₀₂ C₀ C₂)
    (l₀₁ : Rp_lift_d I K₀₁ p₀ p₁ j₀₁) (l₁₂ : Rp_lift_d I K₁₂ p₁ p₂ j₁₂) (l₀₂ : Rp_lift_d I K₀₂ p₀ p₂ j₀₂) :
    ∀ B C, M.PairMember I B C j₀₂ ↔ M.mem B C₀ ∧ ∃ A, M.PairMember I B A j₀₁ ∧ M.PairMember I A C j₁₂ := by
  have triangle B (hB : M.mem B C₀) : ∃ A C,
      M.PairMember I B A j₀₁ ∧ M.PairMember I A C j₁₂ ∧ M.PairMember I B C j₀₂ := by
    obtainₛ f from (hp₀.range B).mp hB
    chaseₛ [hp₀.projection] as hfG : M.mem f G₀
    chaseₛ [hK₀₁] at f as ⟨g, hg, hfg⟩
    chaseₛ [hK₁₂] at g as ⟨h, hh, hgh⟩
    chaseₛ [hp₁.projection] at g as ⟨A, _, hgp⟩
    chaseₛ [hp₂.projection] at h as ⟨C, _, hhp⟩
    haveₛ hfh := k₀₂ via [Cp0_d.assoc_l ht hs hu (hp₀.functions f hfG) (k₀₁ f g hfg) (k₁₂ g h hgh)]
    exact ⟨A, C, by balance [l₀₁] , by balance [l₁₂] , by balance [l₀₂]⟩
  chaseₛ

theoremₛ rs_projection_constant_l {D E X U V F G p q C N K j i₀ i₁ t}
    (hp : Rp_map_d I D X U F p C) (hq : Rp_map_d I E X V G q N)
    (ht : Fn0_d E D t) (hK : M.IsSetFunctionFromTo I K F G)
    (hk : ∀ f g, M.PairMember I f g K → Cp0_d E D X t f g)
    (hj : M.IsSetFunctionFromTo I j C N) (hl : Rp_lift_d I K p q j)
    (hi₁ : M.IsSetFunctionFromTo I i₁ X N)
    (h₀ : ∀ x B, M.PairMember I x B i₀ ↔ M.mem x X ∧ ∃ f, M.mem f F ∧ Rs_const_d D x f ∧ M.PairMember I f B p)
    (h₁ : ∀ x B, M.PairMember I x B i₁ ↔ M.mem x X ∧ ∃ f, M.mem f G ∧ Rs_const_d E x f ∧ M.PairMember I f B q) :
    ∀ x B A, M.PairMember I x B i₀ → (M.PairMember I B A j ↔ M.PairMember I x A i₁) := by
  intro x B A hxB
  obtain_dep ⟨hx, f, hf, hconst, hfp⟩ := (h₀ x B).mp hxB
  chaseₛ [hK] at f as ⟨g, hg, hfg⟩
  chaseₛ [hq.projection] at g as ⟨C, _, hgq⟩
  have constant : Rs_const_d E x g := fun v hv => by
    chaseₛ [ht] at v as ⟨w, hw, hvw⟩
    exact ((hk f g hfg).value_l ht (hp.functions f hf) hvw).mpr (hconst w hw)
  have hxC := (h₁ x C).mpr ⟨hx, g, hg, constant, hgq⟩
  have hBC := hl f g B C hfg hfp hgq
  chaseₛ

end YesMetaZFC.SetTheory.Internal
