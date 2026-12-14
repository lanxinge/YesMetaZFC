import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreIndex
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreAbsolute

/-! # 小模型恢复的初段本身属于 K

把待恢复的初段放在一个完整秩段里。生成界条件和比较次序对 K 绝对，
所以在 K 内按最小遗漏点分离取得的恰是原初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theoremₛ Im_d.dj_short_l {e} (h : Im_d (M := M) (N := N) e)
    (W : N.Models ZF) (Z : M.Models ZF) {o θ s} (ho : N.IsOmega o) (hw : M.IsOmega (e o)) :
    Dj_short_d (ZF.modelsKP W) o θ s ↔ Dj_short_d (ZF.modelsKP Z) (e o) (e θ) (e s) := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  have ei := h.inj
  have full := h.full
  constructor
  · rintro ⟨d, x, u, γ, ρ, p, ⟨v, xu, dv⟩, m, rt, step, gen⟩
    exact ⟨e d, e x, e u, e γ, e ρ, e p, ⟨e v, image_kpair_l e full xu, image_kpair_l e full dv⟩,
      (h.dj_mouse1_l W Z ho hw).mp m, h.mem_l.mpr rt, (image_successor_iff_l l k.1 e ei full).mp step,
      by balance [gen.image_l]⟩
  · rintro ⟨D, X, U, γ, ρ, p, ⟨v, xu, dv⟩, m, rt, step, gen⟩
    obtain_dep ⟨d, t, dt, rfl, rfl⟩ := image_kpair_pull_l l k.1 e ei full dv
    obtain_dep ⟨x, u, xx, rfl, rfl⟩ := image_kpair_pull_l l k.1 e ei full xu
    obtain_dep ⟨r, rfl⟩ := h.under_l rt
    obtain_dep ⟨g, rfl⟩ := h.under_l step.predecessor_mem
    obtain_dep ⟨q, rfl⟩ := h.under_l gen.parameter_mem_l
    exact ⟨d, x, u, g, r, q, ⟨t, xx, dt⟩, (h.dj_mouse1_l W Z ho hw).mpr m, h.mem_l.mp rt,
      (image_successor_iff_l l k.1 e ei full).mpr step, by balance [h.dj_gen_l]⟩

variable (k : M.Models KP) in
private set_predicate Dj_before_d / dj_before_m (ω U r t s) in M using k, k.1 :=
  ⟪Dj_short_d(ω,r,s) ∧ (esp_eq(t,U) ∨ ¬ (esp_eq(t,s) ∨ Dj_mouse_lt_d(ω,t,s)))⟫

theoremₛ dj_cut_exists_l (Z) (ω U r t : M.Domain) :
    ∃ A, Dj_cut_d (ZF.modelsKP Z) ω U r t A := by
  obtainₛ A, sep := ⟪s ∈ U | Dj_before_d(ω, U, r, t, s)⟫
  exact ⟨A, sep⟩

theoremₛ Im_d.dj_cut_l .. (h W) (C : M.Models ZFC) {o U r t} {A}
    (ho hw) (tu : N.mem t U ∨ t = U)
    (fam : ∀ s, N.mem s U → Dj_mouse_code_d (ZF.modelsKP W) o s)
    (cut : Dj_cut_d (ZF.modelsKP (ZFC.models_zf_l C)) (e o) (e U) (e r) (e t) A) : ∃ a, e a = A := by
  let Z := ZFC.models_zf_l C
  let l := ZF.modelsKP W
  obtain_dep ⟨D, sep⟩ := dj_cut_exists_l W o U r t
  have test s : N.mem s D ↔ M.mem (e s) A := by
    rw [sep s, cut (e s), h.mem_l]
    refine and_congr_right fun su => and_congr (h.dj_short_l W Z ho hw) ?_
    rcases tu with ht | rfl
    · exact or_congr h.inj.eq_iff.symm (not_congr (or_congr h.inj.eq_iff.symm
        (h.dj_lt_l W Z C ho hw (fam t ht) (fam s su))))
    · exact iff_of_true (.inl rfl) (.inl rfl)
  refine ⟨D, Z.1.eq_of_same_members _ _ (fun x => ?_)⟩
  constructor
  · intro xd
    obtain_dep ⟨s, sd, rfl⟩ := (h.full D x).mp xd
    exact (test s).mp sd
  · intro xa
    obtain_dep ⟨s, rfl⟩ := h.under_l ((cut x).mp xa).1
    exact h.mem_l.mpr ((test s).mpr xa)

variable (C : M.Models ZFC) {ω r A : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω

theoremₛ Dj_cut_d.core_l {U t} (hw : M.IsOmega ω) (hr : M.IsOrdinal r)
    (hu : Dj_core_d k ω U) (tu : M.mem t U ∨ t = U) (all : ∀ s, M.mem s U → Dj_mouse_code_d k ω s)
    (cut : Dj_cut_d k ω U r t A) : Dj_core_d k ω A := by
  let W := dj_core_zf_l Z hw
  let u : D.Domain := ⟨U, hu⟩
  let d : D.Domain := ⟨r, dj_core_ordinal_l Z r hr⟩
  let z : D.Domain := ⟨t, tu.elim (fun ht => hu.transitive_l Z ht) (fun eq => eq.symm ▸ hu)⟩
  have inner := dj_core_inner_l Z ω
  obtainₛ o, ho := ⟪ωₛ[D]⟫
  have eq : o.val = ω := KP.kp_omega_image_eq_l (ZF.modelsKP W) k Subtype.val inner.inj inner.full ho hw
  have wo : M.IsOmega o.val := eq.symm ▸ hw
  have fam (s : D.Domain) (su : D.mem s u) : Dj_mouse_code_d (ZF.modelsKP W) o s :=
    (inner.dj_mouse_l W Z ho wo).mpr (eq.symm ▸ all s.val su)
  have mark : D.mem z u ∨ z = u := tu.imp id (fun eq => Subtype.ext eq)
  have cut' : Dj_cut_d k o.val u.val d.val z.val A := eq.symm ▸ cut
  obtain_dep ⟨a, ha⟩ := inner.dj_cut_l W C ho wo mark fam cut'
  exact ha ▸ a.property

theoremₛ Dj_front_d.core_l (hw hr) (h : Dj_front_d k ω r A) :
    Dj_core_d k ω A := by
  obtain_dep ⟨b, V, hv, av⟩ := ZF.v_cover_l I Z A
  obtain_dep ⟨U, slice⟩ := dj_slice_l Z ω (v_ordinal_l I hv)
  have hu : Dj_core_d k ω U := ⟨b, U, slice, dj_mouse_construct_self_l Z U⟩
  obtain_dep ⟨V', hv', read⟩ := slice
  obtain rfl := ZF.v_unique_l I Z hv hv'
  have sub : M.MemberSubset A U := fun s sa =>
    (read s).mpr ⟨by balance [v_transitive_l] , (h s sa).1.mouse_l⟩
  obtain_dep ⟨t, tu, cut⟩ := h.index_l C hw sub (fun s su => ((read s).mp su).2)
  exact cut.core_l C hw hr hu tu (fun s su => ((read s).mp su).2)

theoremₛ Dj_basis_d.front_l {l} (h : Dj_basis_d l ω r A) : Dj_front_d l ω r A :=
  fun s sa => ⟨(h s).mp sa, fun t ht _ => (h t).mpr ht⟩

end YesMetaZFC.SetTheory.InnerModel
