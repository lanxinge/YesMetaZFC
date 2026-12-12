import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseOrderRelative
import YesMetaZFC.Model.SetTheory.LevyReflection.Closure

/-! # 最小鼠模型生成元

对任一集合参数，先取一个对更早生成元见证封闭的秩层。该层的候选集合
有实际良序，因而其最小元也是整个类中的最小生成元。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

theorem dj_generator_least_l (Z : M.Models ZFC) {ω x : M.Domain} (hw : M.IsOmega ω)
    (h : ∃ t, Dj_mouse_code_d (ZF.modelsKP (ZFC.models_zf_l Z)) ω t ∧ Dj_mouse_construct_d t x) :
    let k := ZF.modelsKP (ZFC.models_zf_l Z)
    ∃ s, Dj_mouse_code_d k ω s ∧ Dj_mouse_construct_d s x ∧
      ∀ t, Dj_mouse_code_d k ω t → Dj_mouse_construct_d t x → s = t ∨ Dj_mouse_lt_d k ω s t := by
  let z := ZFC.models_zf_l Z
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  obtain_dep ⟨t, ht, hx⟩ := h
  let ψ : UnarySchema 3 := ⟨closedₛ (.conj (dj_mouse_code_m (.bound 2) .newest)
    (.conj (dj_mouse_construct_m .newest (.bound 3)) (dj_mouse_lt_m (.bound 2) .newest (.bound 1))))⟩
  let φ : UnarySchema 2 := ⟨closedₛ (.conj (dj_mouse_code_m (.bound 1) .newest)
    (dj_mouse_construct_m .newest (.bound 2)))⟩
  let ρ : Env M 2 := ⟨Fin.cases ω (fun _ => x), fun _ => x⟩
  have sat s : φ.denote ρ s ↔ Dj_mouse_code_d k ω s ∧ Dj_mouse_construct_d s x := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, dj_mouse_code_sat_l k, dj_mouse_construct_sat_l k]
    rfl
  have earlier s b : ψ.denote (ρ.push b) s ↔ Dj_mouse_code_d k ω s ∧ Dj_mouse_construct_d s x ∧ Dj_mouse_lt_d k ω s b := by
    simp only [ψ, schema_eval, Formula.satisfies_conj_iff, dj_mouse_code_sat_l k, dj_mouse_construct_sat_l k, dj_mouse_lt_sat_l k]
    rfl
  obtain_dep ⟨B, hB⟩ := KP.exists_pair k ω x
  obtain_dep ⟨A, hA⟩ := KP.exists_insert k B t
  obtain_dep ⟨δ, V, hV, _, aV, closed⟩ := ZF.lr_closed_layer_l I z hw [⟨3, ψ⟩] A
  have inside y (hy : M.mem y A) := v_transitive_l I hV A aV y hy
  have tV := inside t ((hA t).mpr (.inr rfl))
  have params : ∀ i, M.mem (ρ.bound i) V := Fin.cases
    (inside ω ((hA ω).mpr (.inl ((hB ω).mpr (.inl rfl)))))
    (fun _ => inside x ((hA x).mpr (.inl ((hB x).mpr (.inr rfl)))))
  obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d z φ ρ V
  have read s : M.mem s C ↔ M.mem s V ∧ Dj_mouse_code_d k ω s ∧ Dj_mouse_construct_d s x :=
    (hC s).trans (and_congr Iff.rfl (sat s))
  obtain_dep ⟨R, order, rel⟩ := dj_mouse_wellorder_l Z hw (fun s hs => ((read s).mp hs).2.1)
  obtain_dep ⟨s, hs, least⟩ := order.least C (fun _ h => h) ⟨t, (read t).mpr ⟨tV, ht, hx⟩⟩
  obtain ⟨sV, sm, sx⟩ := (read s).mp hs
  refine ⟨s, sm, sx, fun b bm bx => ?_⟩
  rcases dj_mouse_compare_l Z hw sm bm with eq | lt | gt
  · exact .inl eq
  · exact .inr lt
  · have bound := closed ⟨3, ψ⟩ (List.mem_cons_self ..)
    obtain_dep ⟨c, cV, hc⟩ := bound (ρ.push s) (Fin.cases sV params) ⟨b, (earlier b s).mpr ⟨bm, bx, gt⟩⟩
    obtain ⟨cm, cx, cs⟩ := (earlier c s).mp hc
    have hc₀ := (read c).mpr ⟨cV, cm, cx⟩
    have e := (rel c s).mpr ⟨hc₀, hs, cs⟩
    rcases least c hc₀ with eq | sc
    · exact (order.irrefl hs ((z.1.eq_of_same_members s c eq).symm ▸ e)).elim
    · exact (order.irrefl hs (order.trans hs hc₀ hs sc e)).elim

section
universe v
variable {N : Structure.{v}} {e : N.Domain → M.Domain}
theorem Im_d.dj_construct_l (h : Im_d (M := M) (N := N) e) (W : N.Models ZF) (Z : M.Models ZF)
    {s x : N.Domain} : Dj_mouse_construct_d s x ↔ Dj_mouse_construct_d (e s) (e x) := by
  let l := ZF.modelsKP W
  let k := ZF.modelsKP Z
  let L := ZF.models_kpi_l W
  let K := ZF.models_kpi_l Z
  have ei := h.inj
  have full := h.full
  constructor
  · rintro ⟨T, tc, a, Y, ⟨oa, lev⟩, hx⟩
    have out := Relative.ja_value_image_l e ei full lev
    exact ⟨e T, tc.image_l L K e ei full, e a, e Y, ⟨(KP.kp_ord_image_l l k e ei full).mp oa, out⟩, h.mem_l.mpr hx⟩
  · rintro ⟨T, tc, a, Y, ⟨oa, lev⟩, hx⟩
    obtain_dep ⟨T₀, tc₀⟩ := ZF.tc_exists_l (kp_pair_l l) W s
    obtain rfl := tc_unique_l Z.1 (tc₀.image_l L K e ei full) tc
    obtain_dep ⟨a₀, rfl⟩ := h.ord a oa
    have oa₀ := (KP.kp_ord_image_l l k e ei full).mpr oa
    obtain_dep ⟨Y₀, lev₀⟩ := Relative.ja_value_exists_l T₀ L a₀
    have out := Relative.ja_value_image_l e ei full lev₀
    have eqY := Relative.ja_value_unique_l (e T₀) K out lev
    exact ⟨T₀, tc₀, a₀, Y₀, ⟨oa₀, lev₀⟩, h.mem_l.mp (eqY.symm ▸ hx)⟩

end

namespace Relative
variable {S : M.Domain} (Z : M.Models ZF) (tr : M.TransitiveSet S)
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "Nₛ" => la_model_l S K₀
local_alias "W" => la_model_zf_l S Z tr
local_alias "l" => ZF.modelsKP W
local_alias "e" => (Subtype.val : Nₛ.Domain → M.Domain)
include tr

/-- 若相对模型已有一个生成元，背景中的最小生成元也在该模型中，且内部排序读取同一个最小元。 -/
theorem la_generator_least_l (C : M.Models ZFC) {o t x : Nₛ.Domain} (ho : Nₛ.IsOmega o) (hw : M.IsOmega (e o))
    (ht : Dj_mouse_code_d l o t) (hx : Dj_mouse_construct_d t x) :
    ∃ s : Nₛ.Domain, Dj_mouse_code_d l o s ∧ Dj_mouse_construct_d s x ∧
      (∀ b, Dj_mouse_code_d l o b → Dj_mouse_construct_d b x → s = b ∨ Dj_mouse_lt_d l o s b) ∧
      ∀ b, Dj_mouse_code_d k (e o) b → Dj_mouse_construct_d b (e x) → e s = b ∨ Dj_mouse_lt_d k (e o) (e s) b := by
  have tm := ((la_inner_l Z tr).dj_mouse_l W Z ho hw).mp ht
  have tx := ((la_inner_l Z tr).dj_construct_l W Z).mp hx
  obtain_dep ⟨s, sm, sx, least⟩ := dj_generator_least_l C hw ⟨e t, tm, tx⟩
  have hs : La_d S s := by
    rcases least (e t) tm tx with eq | lt
    · exact eq.symm ▸ t.property
    · obtain_dep ⟨B, hB, hs⟩ := lt.construct_l Z hw
      balance [la_seed_mono_l, la_tc_l, t.property]
  let s₀ : Nₛ.Domain := ⟨s, hs⟩
  have sm₀ : Dj_mouse_code_d l o s₀ := ((la_inner_l Z tr).dj_mouse_l W Z ho hw).mpr sm
  have sx₀ : Dj_mouse_construct_d s₀ x := ((la_inner_l Z tr).dj_construct_l W Z).mpr sx
  refine ⟨s₀, sm₀, sx₀, ?_, least⟩
  intro b bm bx
  exact (least (e b) (((la_inner_l Z tr).dj_mouse_l W Z ho hw).mp bm) (((la_inner_l Z tr).dj_construct_l W Z).mp bx)).imp
    (fun eq => Subtype.ext eq) ((la_inner_l Z tr).dj_lt_l W Z C ho hw sm₀ bm).mpr

end Relative
end YesMetaZFC.SetTheory.InnerModel
