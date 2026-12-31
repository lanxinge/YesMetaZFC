import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Formula

/-! # 在原内部力迫关系上判定新鲜函数公式 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}

open InnerModel
variable {I : kpair_convention_l.Interpretation M} {ω J F B R κ X A t w a p : M.Domain}
variable {U : M.Domain → Prop}
theoremₛ Lv_order_d.cofinal_of_force_l (O : Lv_order_d M B R) (z : M.Models ZF)
    (v : Lf_verdict_d I ω F B R κ) (ord : M.IsOrdinal X)
    (d : Lf_params_d M F κ X A t w a) (m : M.mem p B) (h : Lf_force_d M B R p t w a) :
    M.IsCofinality I ω κ := by
  apply Classical.byContradiction
  intro ne
  have neg := (negative_read_l z.1).mp ((v X A t w a ord d p m).1 ne)
  exact (forces_neg_l z.1 _ _ _).mp neg p (O.below_l z m m (sub_refl_l _))
    ((force_read_l z.1).mp h)

namespace World
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
variable (W : World z B R U F e)
include W

theoremₛ body_truth_l (h : Lf_params_d M F κ X A t w a) :
    (∃ P, U P ∧ Forces_d M B R B lf_body_m (fn_env_l w a t) P) ↔
      Lf_body_d (kp_pair_l (ZF.modelsKP W.zf)) (e κ) (e X) (e A) := by
  let η := fn_env_l (M := extension_l M z B R B U) (e X) (e A) (e κ)
  have v : Env_val_d z (fn_env_l w a t) η := by
    intro i
    cases i with
    | free _ => exact W.checks A a h.2.2.2
    | bound j => revert j; rowₛ [W.checks κ t h.2.1, W.checks X w h.2.2.1, W.checks A a h.2.2.2]
  exact (forcing_truth_l W.cond z W.generic lf_body_m lf_body_m_freeClosed _ _ v).trans
    (lf_body_sat_l _ W.zf.1 η)

/-- 展开原力迫关系。等价式右侧的条件必须属于同一个给定泛型。
结论适用于任意内部包含序，证明只用 ZF 和该泛型的真值定理。 -/
theoremₛ native_iff_l (κ : M.Domain) :
    InGeneric_l z W.cond W.generic κ ↔
      ∃ X A t w a, M.IsOrdinal X ∧ Lf_params_d M F κ X A t w a ∧
        ∃ p, U p ∧ Forces_d M B R B lf_body_m (fn_env_l w a t) p := by
  constructor
  · rintro ⟨f, fresh⟩
    obtain ⟨⟨X, ord, h⟩, cut⟩ := W.fresh_iff_l.mp fresh
    obtain ⟨A, t, w, a, d⟩ := params_l z W.inB κ X
    exact ⟨X, A, t, w, a, ord, d, (W.body_truth_l d).mpr
      ((W.pool_iff_l d.1).mpr ⟨f, h, cut⟩)⟩
  · rintro ⟨X, A, t, w, a, ord, d, forced⟩
    obtain ⟨f, h, cut⟩ := (W.pool_iff_l d.1).mp ((W.body_truth_l d).mp forced)
    exact ⟨f, W.fresh_iff_l.mpr ⟨⟨X, ord, h⟩, cut⟩⟩

end World

namespace View
variable (L : View I ω J F B) (O : Lv_order_d M B R)
include L O

theoremₛ top_world_l (G : Generic_d M B R B U) : ∃ e, World L.zf B R U F e := by
  obtain ⟨P, h⟩ := G.inhabited
  have m := (G.proper _ h).1
  have g := G.upward P F h L.full_l ((O.2 P F).mpr ⟨m, L.full_l, L.top _ m⟩)
  obtain ⟨e, c, f, i⟩ := check_map_l (O.cond_l L.zf) L.zf G g
  exact ⟨e, O, G, g, c, f, i⟩

/-- 统一把三个地面参数的规范名称送进实际泛型。 -/
private theorem force_three_l (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (φ : Formula 1 3) (closed : φ.FreeClosed) (m : M.mem p B)
    (u : Check_d M F κ t) (v : Check_d M F X w) (y : Check_d M F A a)
    (valid : ∀ U e, World L.zf B R U F e → ∀ η : Env (extension_l M L.zf B R B U) 3,
      η.bound 0 = e κ → η.bound 1 = e X → η.bound 2 = e A → Formula.satisfies η φ) :
    Forces_d M B R B φ (fn_env_l w a t) p := by
  have z := L.zf
  have ne : p ≠ B := fun r => KP.mem_irrefl_d L.kp B (r ▸ m)
  have name {i x} (c : Check_d M F i x) := check_name_l M (check_range_l M z) L.full_l c
  apply forces_countable_l (O.cond_l z) z enum surj φ closed _
    (fun i => fn_env_names_l (name v) (name y) (name u) (.bound i)) m ne
  intro G g _ η val
  obtain ⟨e, W⟩ := L.top_world_l O g
  exact valid G e W η (qval_unique_l (val 0) (W.checks κ t u))
    (qval_unique_l (val 1) (W.checks X w v)) (qval_unique_l (val 2) (W.checks A a y))

theoremₛ countable_approx_l (enum : Nat → M.Domain) (surj : Function.Surjective enum) :
    La_verdict_d I ω F B R := by
  intro D P S t w a h p m
  apply (approx_force_read_l L.ext).mpr
  apply L.force_three_l O enum surj la_body_m la_body_m_freeClosed m h.2.1 h.2.2.1 h.2.2.2
  intro G e W η e₀ e₁ e₂
  apply (la_body_sat_l η).mpr
  change La_body_d _ (η.bound 0) (η.bound 1) (η.bound 2)
  rw [e₀, e₁, e₂]
  exact W.approx_body_l L h.1

/-- 只在可数反射的中间步骤枚举模型。每个正条件都可放进一个实际泛型。 -/
theoremₛ countable_verdict_l (enum : Nat → M.Domain) (surj : Function.Surjective enum)
    (domain : M.IsOrdinal κ) : Lf_verdict_d I ω F B R κ := by
  intro X A t w a ord h p m
  have z := L.zf
  have ne : p ≠ B := fun r => KP.mem_irrefl_d L.kp B (r ▸ m)
  constructor
  · intro diff
    apply (negative_read_l L.ext).mpr
    apply (forces_neg_l L.ext _ _ _).mpr
    intro Q q forced
    obtain ⟨G, g, hq⟩ := internal_generic_l (O.cond_l z) enum surj q.1 q.2.1
    obtain ⟨e, W⟩ := L.top_world_l O g
    have v := (W.body_truth_l h).mp ⟨Q, hq, forced⟩
    exact diff (W.body_upper_l L domain ord h.1 v)
  · intro cf sub
    apply (force_read_l L.ext).mpr
    apply L.force_three_l O enum surj lf_body_m lf_body_m_freeClosed m h.2.1 h.2.2.1 h.2.2.2
    intro G e W η e₀ e₁ e₂
    apply (lf_body_sat_l (kp_pair_l (ZF.modelsKP W.zf)) W.zf.1 η).mpr
    change Lf_body_d _ (η.bound 0) (η.bound 1) (η.bound 2)
    rw [e₀, e₁, e₂]
    exact W.body_lower_l L cf sub h.1

theoremₛ force_length_of_l (v : Lf_verdict_d I ω F B R κ) :
    Lf_spectrum_d M F B R κ ↔ M.IsCofinality I ω κ := by
  constructor
  · rintro ⟨X, A, t, w, a, o, d, p, m, h⟩
    exact O.cofinal_of_force_l L.zf v o d m h
  · intro cf
    obtain ⟨A, t, w, a, d⟩ := params_l L.zf L.full_l κ ω
    exact ⟨ω, A, t, w, a, L.ord, d, F, L.full_l,
      (v ω A t w a L.ord d F L.full_l).2 cf (sub_refl_l _)⟩

omit O in
/-- 从任意序数上的判据得到正则基数上的原文定义。 -/
theoremₛ regular_spectrum_l {P : M.Domain → Prop}
    (length : ∀ d, M.IsOrdinal d → (P d ↔ M.IsCofinality I ω d)) (κ : M.Domain) :
    M.IsRegularCardinal I κ ∧ P κ ↔ κ = ω := by
  constructor
  · rintro ⟨reg, h⟩
    exact reg.eq ((length κ reg.isLimitOrdinal.1).mp h)
  · rintro rfl
    exact ⟨L.omega_regular_l, (length _ L.ord).mpr L.omega_regular_l⟩

end View

/-- 对指定的 Laver 泛型直接对接函数本身和真正的力迫关系。
此处不使用共尾度分类，也不预设扩张中存在所需见证。 -/
theoremₛ Lv_site_d.generic_forcing_iff_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
    (G : Generic_d M B R B U) (κ : M.Domain) :
    let z := ZFC.models_zf_l Z
    InGeneric_l z (site.order_l.cond_l z) G κ ↔
      ∃ X A t w a, M.IsOrdinal X ∧ Lf_params_d M F κ X A t w a ∧
        ∃ p, U p ∧ Forces_d M B R B lf_body_m (fn_env_l w a t) p := by
  obtain ⟨e, W⟩ := (site.site_l Z).top_world_l site.order_l G
  exact W.native_iff_l κ

end YesMetaZFC.Model.Forcing.Internal.Laver
