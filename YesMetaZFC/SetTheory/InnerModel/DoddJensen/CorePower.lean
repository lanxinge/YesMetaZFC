import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreModel
import YesMetaZFC.SetTheory.InnerModel.Relative.OrdinalCode

/-! # 生成鼠模型并类的序数幂集判据

把每个生成元的传递闭包编码成并类内的序数子集。一族生成元若成集，
所有编码就有共同的序数界。这个序数的内部幂集一旦存在，构造它的单个
鼠模型也能恢复整族生成元，从而排除严格共尾的情形。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

variable (k : M.Models KP) in
set_predicate Dj_oc_d / dj_oc_m (ω s a) in M using k :=
  ⟪KP.ord0_sat_l(a) ∧ ∃ D, D ⊆ a ∧ Dj_constructible_d(ω,D) ∧ Dj_mouse_construct_d(D,s)⟫

section
variable (Z : M.Models ZF) {ω : M.Domain}
local_alias "k" => ZF.modelsKP Z
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "N" => dj_model_l Z ω

theorem Dj_mouse_code_d.ordinal_code_l {s : M.Domain} (m : Dj_mouse_code_d k ω s) :
    ∃ a, Dj_oc_d k ω s a := by
  obtain_dep ⟨T, tc⟩ := ZF.tc_exists_l I Z s
  obtain_dep ⟨d, X, U, code, mouse⟩ := m
  have base := (dj_stage0_iff_l.mp mouse.1).la_zfc_l Z mouse.2.2.1 code tc
  obtain_dep ⟨a, D, oa, da, dt, recover⟩ :=
    Relative.la_ordinal_code_l Z tc.1 base (Relative.la_seed_l T K₀) tc.1
  obtain_dep ⟨B, bc⟩ := ZF.tc_exists_l I Z D
  have db := Relative.la_transitive_l B K₀ bc.1 (Relative.la_seed_l B K₀) bc.2.1
  exact ⟨a, oa, D, da, .inr ⟨s, ⟨d, X, U, code, mouse⟩, T, tc, dt⟩,
    B, bc, Relative.la_transitive_l B K₀ bc.1 (recover B bc.1 db) tc.2.1⟩

/-- 先收集各个编码所需的序数界，再取并。无需在并类内预设替代。 -/
theorem dj_family_code_l {A : M.Domain} (fam : ∀ s, M.mem s A → Dj_mouse_code_d k ω s) :
    ∃ a, M.IsOrdinal a ∧ ∀ s, M.mem s A → Dj_oc_d k ω s a := by
  let η : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  let φ : BinarySchema 1 := ⟨closedₛ dj_oc_m (.bound 2) (.bound 1) .newest⟩
  have sat s b : φ.denote η s b ↔ Dj_oc_d k ω s b := readₛ dj_oc_sat_l k ..
  obtain_dep ⟨B, cover⟩ := ZF.collection_exists_d Z φ η A (fun s sa =>
    ((fam s sa).ordinal_code_l Z).imp fun b hb => (sat s b).mpr hb)
  let ψ : Delta0UnarySchema 0 := {code := closedₛ KP.ord0_m .newest, delta0 := deltaₛ KP.ord0_delta_l _}
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => B⟩
  obtain_dep ⟨J, sep⟩ := KP.separation_exists_d k ψ ρ B
  have read b : M.mem b J ↔ M.mem b B ∧ M.IsOrdinal b :=
    (sep b).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l k ..)
  obtain_dep ⟨a, un⟩ := KP.exists_union k J
  have oa := Structure.IsOrdinal.of_union k un (fun b hb => ((read b).mp hb).2)
  refine ⟨a, oa, fun s sa => ?_⟩
  obtain_dep ⟨b, bb, hb⟩ := cover s sa
  obtain_dep ⟨ob, D, db, hd, ds⟩ := (sat s b).mp hb
  exact ⟨oa, D, fun i hi => (un i).mpr ⟨b, (read b).mpr ⟨bb, ob⟩, db i hi⟩, hd, ds⟩

/-- 严格共尾族的共同编码界及以上的每个序数都缺少内部幂集。 -/
theorem Dj_cofinal_d.no_powers_l {V A R : M.Domain} (h : Dj_cofinal_d k ω V A R) :
    ∃ a, M.IsOrdinal a ∧ ∀ b, ∀ ob : M.IsOrdinal b, M.MemberSubset a b →
      ¬ ∃ P : N.Domain, N.IsPowerSetOf P ⟨b, dj_constructible_ordinal_l Z ob⟩ := by
  obtain_dep ⟨a, oa, all⟩ := dj_family_code_l Z (A := A) (ω := ω) (fun s sa =>
    (h.generators s sa).elim fun _ q => q.2.1)
  refine ⟨a, oa, fun b ob ab => ?_⟩
  rintro ⟨P, pow⟩
  obtain_dep ⟨t, ta, pt⟩ := (h.union P.val).mp P.property
  obtain_dep ⟨_, _, mt, _⟩ := h.generators t ta
  obtain_dep ⟨s, sa, _, miss⟩ := h.cofinal t mt
  obtain_dep ⟨_, D, da, hd, ds⟩ := all s sa
  have dp : M.mem D P.val := (pow ⟨D, hd⟩).mpr (fun x hx => ab x.val (da x.val hx))
  balance [miss, Dj_mouse_construct_d.mono_l, pt.transitive_l]

end

/-- 并类的 ZFC 等价于任意高的序数在并类中有幂集。 -/
theorem dj_model_zfc_iff_powers_l (C : M.Models ZFC) {ω : M.Domain} (hw : M.IsOmega ω) :
    let z := ZFC.models_zf_l C
    let N := dj_model_l z ω
    N.Models ZFC ↔ ∀ a, M.IsOrdinal a → ∃ b, ∃ ob : M.IsOrdinal b, M.MemberSubset a b ∧
      ∃ P : N.Domain, N.IsPowerSetOf P ⟨b, dj_constructible_ordinal_l z ob⟩ := by
  intro z N
  constructor
  · exact fun base a oa => ⟨a, oa, (fun _ ha => ha), ZF.exists_powerSet (ZFC.models_zf_l base) _⟩
  · intro powers
    rcases dj_model_zfc_or_cofinal_l C hw with base | ⟨_, _, _, _, _, h⟩
    · exact base
    · obtain_dep ⟨a, oa, no⟩ := h.no_powers_l z
      obtain_dep ⟨b, ob, ab, pow⟩ := powers a oa
      exact (no b ob ab pow).elim

end YesMetaZFC.SetTheory.InnerModel
