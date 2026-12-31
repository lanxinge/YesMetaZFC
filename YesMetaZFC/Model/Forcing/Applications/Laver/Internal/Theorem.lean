import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Forces
import YesMetaZFC.Model.SetTheory.ProjectCompleteness

/-! # 任意 ZFC 地模型的逐条件判据与原 ZFC 推导 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open InnerModel SetTheory.Ideal

private theorem countable_l (Z : M.Models ZFC) (I : kpair_convention_l.Interpretation M)
    (enum : Nat → M.Domain) (surj : Function.Surjective enum) : Lf_statement_d I := by
  intro ω J o j n
  refine ⟨full_presentation_l Z I o j n, ?_⟩
  intro F B R h
  have L := h.site_l Z
  have v (d) (ord : M.IsOrdinal d) :=
    L.countable_verdict_l h.order_l enum surj ord
  have params : Lf_available_d I ω F B :=
    ⟨L.full_l, approx_params_l Z I h.1 L.full_l, params_l L.zf L.full_l⟩
  refine ⟨params, L.countable_approx_l h.order_l enum surj, ?_⟩
  intro κ
  have matrix (d) (ord : M.IsOrdinal d) := L.length_iff_l ord
  have name (d) (ord : M.IsOrdinal d) := L.force_length_of_l h.order_l (v d ord)
  exact ⟨fun ord => ⟨v κ ord, matrix κ ord, name κ ord⟩,
    L.regular_spectrum_l (P := Lv_spectrum_d M B) matrix κ,
    L.regular_spectrum_l (P := Lf_spectrum_d M F B R) name κ⟩

/-- 对整个闭句作原语言初等反射。临时模型中的可数枚举不出现在结论中。 -/
theoremₛ statement_l (Z : M.Models ZFC) (I : kpair_convention_l.Interpretation M) :
    Lf_statement_d I := by
  obtain ⟨x⟩ := M.nonempty
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => x⟩
  obtain ⟨N, ext, models, η, tr, f, h⟩ := FirstOrderSemantics.countable_env_l M Z.1 ρ
  have z := (models ZFC).mpr Z
  let K := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
  exact (lf_statement_sat_l I Z.1 ρ).mp ((tr lf_statement_m lf_statement_m_freeClosed).mpr
    ((lf_statement_sat_l K ext η).mpr (countable_l z K f h)))

theoremₛ entails_l : SetTheory.SemanticallyEntails.{u} ZFC fresh_sentence_m := by
  intro N Z
  let K := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l Z))
  apply (Structure.satisfiesSentence_iff _ _).mpr
  intro ρ
  exact (lf_statement_sat_l K Z.1 ⟨Fin.elim0, ρ⟩).mpr (statement_l Z K)

/-- 原 ZFC 在 Project 推导核中的闭句证明。没有添加新公理。 -/
theoremₛ fresh_d : Definitional.Project.Derives ZFC fresh_sentence_m := by
  apply FirstOrderSemantics.complete_l
    (Logic.FirstOrder.Derives.theory_axiom ⟨_, .zf .extensionality, rfl⟩)
  exact entails_l

variable {I : kpair_convention_l.Interpretation M} {ω J F B R κ X A t w a p : M.Domain}
theoremₛ Lv_site_d.exact_l (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R) :
    Lf_exact_d I ω F B R :=
  (statement_l Z I ω J site.1 site.2.1 site.2.2.1).2 F B R site

namespace Lv_site_d

variable (Z : M.Models ZFC) (site : Lv_site_d I ω J F B R)
include Z site

/-- 每个条件都迫使扩张满足相对于地面的可数近似性质。 -/
theoremₛ forces_approximation_l {D P S} (d : La_params_d I ω F D P S t w a) (m : M.mem p B) :
    Forces_d M B R B la_body_m (fn_env_l w a t) p := by
  exact (approx_force_read_l Z.1).mp ((site.exact_l Z).2.1 D P S t w a d p m)

theoremₛ name_spectrum_l (κ : M.Domain) :
    M.IsRegularCardinal I κ ∧ Lf_spectrum_d M F B R κ ↔ κ = ω :=
  (site.exact_l Z).2.2 κ |>.2.2

theoremₛ verdict_l (dom : M.IsOrdinal κ) : Lf_verdict_d I ω F B R κ :=
  (((site.exact_l Z).2.2 κ).1 dom).1

/-- 若地面共尾度不为 ω，每个条件都迫使不存在，目标序数可以任意小。 -/
theoremₛ forces_no_length_l (dom : M.IsOrdinal κ) (ne : ¬ M.IsCofinality I ω κ)
    (ord : M.IsOrdinal X) (d : Lf_params_d M F κ X A t w a) (m : M.mem p B) :
    Forces_d M B R B (.neg lf_body_m) (fn_env_l w a t) p :=
  (negative_read_l Z.1).mp ((site.verdict_l Z dom X A t w a ord d p m).1 ne)

/-- 逐条件的任意序数版本。定义域允许为奇异基数。 -/
theoremₛ forces_length_iff_l (dom : M.IsOrdinal κ) (ord : M.IsOrdinal X) (sub : ω ⊑ X)
    (d : Lf_params_d M F κ X A t w a) (m : M.mem p B) :
    Forces_d M B R B lf_body_m (fn_env_l w a t) p ↔ M.IsCofinality I ω κ := by
  rw [← force_read_l Z.1]
  have v := site.verdict_l Z dom
  exact ⟨site.order_l.cofinal_of_force_l (ZFC.models_zf_l Z) v ord d m,
    fun cf => (v X A t w a ord d p m).2 cf sub⟩

/-- 存在条件迫使某个目标序数上有新鲜函数，当且仅当地面共尾度为 ω。 -/
theoremₛ name_length_l (dom : M.IsOrdinal κ) :
    Lf_spectrum_d M F B R κ ↔ M.IsCofinality I ω κ :=
  (((site.exact_l Z).2.2 κ).1 dom).2.2

/-- 任意地面正则不可数 κ、任意地面序数值域、任意条件都迫使否定。 -/
theoremₛ forces_not_l (reg : M.IsRegularCardinal I κ) (ne : κ ≠ ω)
    (ord : M.IsOrdinal X) (d : Lf_params_d M F κ X A t w a) (m : M.mem p B) :
    Forces_d M B R B (.neg lf_body_m) (fn_env_l w a t) p :=
  site.forces_no_length_l Z reg.isLimitOrdinal.1 (fun cf => ne (reg.eq cf)) ord d m

/-- 在 ω 上任意条件都迫使存在，甚至可取目标序数恰为 ω。 -/
theoremₛ forces_omega_l (ord : M.IsOrdinal X) (sub : ω ⊑ X)
    (d : Lf_params_d M F ω X A t w a) (m : M.mem p B) :
    Forces_d M B R B lf_body_m (fn_env_l w a t) p :=
  (site.forces_length_iff_l Z (site.site_l Z).ord ord sub d m).mpr (site.site_l Z).omega_regular_l

/-- 地面正则基数上的确切判据。旧图池和三个规范名称均由 params_l 在地面构造。 -/
theoremₛ forces_iff_l (reg : M.IsRegularCardinal I κ) (ord : M.IsOrdinal X) (sub : ω ⊑ X)
    (d : Lf_params_d M F κ X A t w a) (m : M.mem p B) :
    Forces_d M B R B lf_body_m (fn_env_l w a t) p ↔ κ = ω := by
  rw [site.forces_length_iff_l Z reg.isLimitOrdinal.1 ord sub d m]
  exact ⟨fun cf => reg.eq cf, fun eq => eq ▸ reg⟩

end Lv_site_d

end YesMetaZFC.Model.Forcing.Internal.Laver
