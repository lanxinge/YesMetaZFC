import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseCompareHull
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryMeasureTrace
import YesMetaZFC.SetTheory.Collapse.Uniqueness

/-! # 同一比较层中的鼠模型识别

公共临界点与公共谓词迹给定后，相同的生成界和参数像确定同一个壳。
它的传递坍塌及逆图同时确定原载体、原临界点、测度和生成参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem dj_generator_unique_l (Z : M.Models ZF)
    {ω δ N ρ p q r : M.Domain} (hw : M.IsOmega ω)
    {D X₀ U₀ α L Q G K V i j a X U c R A e T f : M.Domain}
    {E Y₀ W₀ β l P H J F u v b Y W d S B e' T' g : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X₀ U₀ α L Q G K V)
    (k' : Dj_history_d (ZF.modelsKP Z) E Y₀ W₀ β l P H J F)
    (ij : It_map_d G i j f) (uv : It_map_d H u v g)
    (si : Dj_at_d Q K V i a X U c R) (sj : Dj_at_d Q K V j δ N A e T)
    (su : Dj_at_d P J F u b Y W d S) (sv : Dj_at_d P J F v δ N B e' T')
    (x : Dj_gen1_d (ZF.modelsKP Z) ω a X U ρ p) (y : Dj_gen1_d (ZF.modelsKP Z) ω b Y W ρ q)
    (subU : M.MemberSubset U X) (subW : M.MemberSubset W Y)
    (agree : ∀ z, M.mem z N → (M.mem z A ↔ M.mem z B))
    (pr : Rd_entry_d p r f) (qr : Rd_entry_d q r g) : a = b ∧ X = Y ∧ U = W ∧ p = q := by
  let k := ZF.modelsKP Z
  let Kp := ZF.models_kpi_l Z
  obtain_dep ⟨r₁,C,γ,L₁,T₁,H₁,F₁,_,pr₁,_,_,cut₁,oγ,ord₁,seed₁,hull₁,_,iso₁,inv₁⟩ :=
    h.generator_range_l Z hw ij si sj x
  obtain_dep ⟨r₂,C',η,L₂,T₂,H₂,F₂,_,qr₂,_,_,cut₂,oη,ord₂,seed₂,hull₂,_,iso₂,inv₂⟩ :=
    k'.generator_range_l Z hw uv su sv y
  have eq₁ := iso₁.injective r₁ r p ((inv₁ p r₁).mpr pr₁) ((inv₁ p r).mpr pr)
  have eq₂ := iso₂.injective r₂ r q ((inv₂ q r₂).mpr qr₂) ((inv₂ q r).mpr qr)
  subst r₁ r₂
  have cc : C = C' := Z.1.eq_of_same_members _ _ fun z =>
    ((ra_cut_iff_l.mp cut₁) z).trans ((and_congr_right fun hz => agree z hz).trans ((ra_cut_iff_l.mp cut₂) z).symm)
  subst C'
  have γη : γ = η := by
    rcases KP.ordinal_trichotomy_l k oγ oη with e | lt | gt
    · exact e
    · exact (KP.mem_irrefl_d k N (ra_order_mem_l Kp oη lt ord₁ ord₂)).elim
    · exact (KP.mem_irrefl_d k N (ra_order_mem_l Kp oγ gt ord₂ ord₁)).elim
  subst η
  obtain rfl := (ra_order_value_unique_l Kp ord₁ ord₂).2
  have t : T₁ = T₂ := Z.1.eq_of_same_members _ _ fun z => (seed₁ z).trans (seed₂ z).symm
  subst T₂
  obtain rfl := hull₁.unique_l k hull₂
  obtain_dep ⟨_,_,hX⟩ := (h.stages i a X U c R si).1.level
  obtain_dep ⟨_,_,hY⟩ := (k'.stages u b Y W d S su).1.level
  obtain ⟨rfl,rfl⟩ := mc_map_unique_l Kp iso₁.toMc_map_d iso₂.toMc_map_d
    (ja_value_trans_l Kp hX) (ja_value_trans_l Kp hY)
  have read := fn0_function_l k iso₁.function
  have aδ := (inv₁ a δ).mpr (h.critical i j f a δ ij si.1 sj.1)
  have bδ := (inv₂ b δ).mpr (k'.critical u v g b δ uv su.1 sv.1)
  have eq : U = W := Z.1.eq_of_same_members _ _ fun z => by
    have measure (zx : M.mem z X) : M.mem z U ↔ M.mem z W := by
      obtain_dep ⟨w,zw⟩ := iso₁.onto z zx
      exact (h.measure_iff_l ij si sj ((inv₁ z w).mp zw)).trans
        ((agree w (hull₁.2.1.1 w (iso₁.function.bound_l zw).1)).trans
        (k'.measure_iff_l uv su sv ((inv₂ z w).mp zw)).symm)
    exact ⟨fun hz => (measure (subU z hz)).mp hz,fun hz => (measure (subW z hz)).mpr hz⟩
  exact ⟨read.1.2 δ a b aδ bδ,rfl,eq,read.1.2 r p q ((inv₁ p r).mpr pr) ((inv₂ q r).mpr qr)⟩

end YesMetaZFC.SetTheory.InnerModel
