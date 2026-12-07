import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerSeed
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullLow
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.RankMeasureFiber

/-! # 普通超幂中低秩常值的全部前驱

把任意成员代表在大集外截为指定默认值，再对真实小值域函数使用原测度
的完备性。由此得到 J(x) 的全部前驱都是常值像；不要求超幂外部良基。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem nu_small_member_l {κ U X μ e : M.Domain}
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (complete : Ed_complete_d κ κ U)
    (hμ : M.mem μ κ) (small : M.IsSetInjectionFromTo I e X μ)
    {c : Nu_rep_m I κ} (constant : Nu_const_d I X c) (f : Nu_rep_m I κ) :
    Nu_mem_d I U f c ↔ ∃ x, M.mem x X ∧ ∃ d : Nu_rep_m I κ,
      Nu_const_d I x d ∧ Nu_eq_d I U f d := by
  constructor
  · rintro ⟨A, hA, member⟩
    have values ξ (hξ : M.mem ξ A) : ∃ x, Rd_entry_d ξ x f.graph ∧ M.mem x X := by
      obtain_dep ⟨x, y, hx, hy, hxy⟩ := member ξ hξ
      exact ⟨x, hx, c.function.2 ξ y X hy (constant ξ (hU.1.1 A hA ξ hξ)) ▸ hxy⟩
    obtain ⟨ξ, hξ⟩ := hU.2.1 A hA
    obtain_dep ⟨a, _, ha⟩ := values ξ hξ
    obtain_dep ⟨R, range⟩ := ZF.exists_range_of_setFunction hZF I f.function f.domain
    have fn : M.IsSetFunctionFromTo I f.graph κ R :=
      ⟨f.function, f.domain, fun ξ hξ => (f.total_l I hξ).imp fun x hx => ⟨(range x).mpr ⟨ξ, hx⟩, hx⟩⟩
    obtain_dep ⟨g, cut⟩ := mh_cut_exists_l hZF (fn0_of_function_l (ZF.modelsKP hZF) fn) ha
    obtain_dep ⟨x, B, hx, hB, fiber, _⟩ := nm_small_fiber_l hZF hU complete hμ small cut.1
    obtain_dep ⟨d, hd⟩ := nu_const_exists_l I hZF (κ := κ) x
    obtain_dep ⟨C, hC, ca, cb⟩ := hU.1.2.2.2 A B hA hB
    refine_pack ⟨x, hx, d, hd, C, hC, fun ζ hζ => ?_⟩
    obtain_dep ⟨y, fy, hy⟩ := values ζ (ca ζ hζ)
    have gy := cut.2.1 ζ (hU.1.1 C hC ζ hζ) y hy fy
    have gx := ((fiber ζ).mp (cb ζ hζ)).2
    exact ⟨y, x, fy, hd ζ (hU.1.1 C hC ζ hζ),
      (fn0_function_l (ZF.modelsKP hZF) cut.1).1.2 ζ y x gy gx⟩
  · rintro ⟨x, hx, d, hd, eq⟩
    have member : Nu_mem_d I U d c := (nu_const_atom_l I hU.1 hU.2.1 hd constant).mpr hx
    exact member.left_l I hU.1 (eq.symm_l I)

theorem nu_small_pred_l {κ U X μ e : M.Domain}
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (complete : Ed_complete_d κ κ U)
    (hμ : M.mem μ κ) (small : M.IsSetInjectionFromTo I e X μ)
    {q : Nu_raw_m I hU.1} (image : Nu_image_d I hU.1 X q) :
    ∀ p, nu_member_d I hU.1 p q ↔ ∃ x, M.mem x X ∧ Nu_image_d I hU.1 x p := by
  obtain ⟨c, hc, rfl⟩ := image
  intro p
  refine Quotient.inductionOn p (fun f => ?_)
  change Nu_mem_d I U f c ↔ ∃ x, M.mem x X ∧ Nu_image_d I hU.1 x (nu_class_l I hU.1 f)
  refine (nu_small_member_l hZF hU complete hμ small hc f).trans ?_
  exact ⟨fun ⟨x, hx, d, hd, eq⟩ => ⟨x, hx, d, hd, ((nu_class_eq_l I hU.1 f d).mpr eq).symm⟩,
    fun ⟨x, hx, d, hd, eq⟩ => ⟨x, hx, d, hd, (nu_class_eq_l I hU.1 f d).mp eq.symm⟩⟩

/-- 同一可测见证实际给出每个低秩集合的小性，再读出全部前驱。 -/
theorem nu_rank_pred_l (hZFC : M.Models ZFC) {ω κ U V x : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsOrdinal κ)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (hn : Ed_nonprincipal_d U)
    (complete : Ed_complete_d κ κ U) (rank : V_d I κ V) (hx : M.mem x V)
    {q : Nu_raw_m I hU.1} (image : Nu_image_d I hU.1 x q) :
    ∀ p, nu_member_d I hU.1 p q ↔ ∃ y, M.mem y x ∧ Nu_image_d I hU.1 y p := by
  have measurable : Measurable_d I κ :=
    ⟨ed_cardinal_l I hZF hκ hU hn complete, ω, U, hω, hωκ, hU, hn, complete⟩
  have regular := measurable.regular_l I hZF
  obtain_dep ⟨α, W, hα, hW, hxW⟩ := (ZF.v_limit_mem_l I hZF rank regular.isLimitOrdinal.2.2 x).mp hx
  obtain_dep ⟨μ, hμ, e, he⟩ := ZFC.inaccessible_level_small_l I hZFC hω hωκ regular
    (measurable.strong_limit_l I hZFC) hα hW
  obtain_dep ⟨i, hi⟩ := ZF.exists_inclusionInjection hZF I ((v_transitive_l I hW) x hxW)
  obtain_dep ⟨j, hj⟩ := ZF.exists_compositionInjection hZF I hi he
  exact nu_small_pred_l hZF hU complete hμ hj image

end YesMetaZFC.SetTheory.LargeCardinal
