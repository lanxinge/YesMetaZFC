import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreCondensation

/-! # 用最小遗漏的鼠模型编号初段

若无遗漏，以母集本身作标记。给定生成界、这个标记和层号，相对构造层
唯一确定。这种编号不要求初段本身属于更小的鼠模型。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω r A U μ i t : M.Domain}

variable (k : M.Models KP) in
set_predicate Dj_cut_d / dj_cut_m (ω U r t A) in M using k, k.1 :=
  ⟪∀ s, s ∈ A ↔ s ∈ U ∧ Dj_short_d(ω,r,s) ∧
    (esp_eq(t,U) ∨ ¬ (esp_eq(t,s) ∨ Dj_mouse_lt_d(ω,t,s)))⟫

variable (k : M.Models KP) in
set_predicate Dj_block_d / dj_block_m (ω μ U i Y) in M using k, k.1, (kp_pair_l k) :=
  ⟪∃ r α t A T, Rd_triple_d(i,r,α,t) ∧ Dj_cut_d(ω,U,r,t,A) ∧ Tc_d(A,T) ∧
    Relative.ja_value_sat_l(T,α,Y) ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,μ)⟫

variable (k : M.Models KP) in
set_predicate Dj_block_mem_d / dj_block_mem_m (ω μ U i x) in M using k :=
  ⟪∃ Y, Dj_block_d(ω,μ,U,i,Y) ∧ x ∈ Y⟫

theorem Dj_block_d.unique_l (Z : M.Models ZF) {X Y : M.Domain}
    (a : Dj_block_d (ZF.modelsKP Z) ω μ U i X) (b : Dj_block_d (ZF.modelsKP Z) ω μ U i Y) :
    X = Y := by
  obtain_dep ⟨r, α, t, A, T, c, front, tc, lx, _⟩ := a
  obtain_dep ⟨_, _, _, B, S, d, front', sc, ly, _⟩ := b
  obtain ⟨rfl, rfl, rfl⟩ := rd_triple_injective_l c d
  have eq := Z.1.eq_of_same_members A B fun s => (front s).trans (front' s).symm
  subst B
  obtain rfl := tc_unique_l Z.1 tc sc
  balance [Relative.ja_value_unique_l, ZF.models_kpi_l]

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

theorem Dj_front_d.index_l (hw : M.IsOmega ω) (front : Dj_front_d k ω r A)
    (sub : M.MemberSubset A U) (fam : ∀ s, M.mem s U → Dj_mouse_code_d k ω s) :
    ∃ t, (M.mem t U ∨ t = U) ∧ Dj_cut_d k ω U r t A := by
  classical
  let η : Env M 2 := ⟨Fin.cases r (fun _ => ω), fun _ => ω⟩
  let φ : UnarySchema 2 := ⟨closedₛ dj_short_m (.bound 2) (.bound 1) .newest⟩
  have sat s : φ.denote η s ↔ Dj_short_d k ω r s := readₛ dj_short_sat_l k ..
  obtain_dep ⟨D, sep⟩ := ZF.separation_exists_d Z φ η U
  have read s : M.mem s D ↔ M.mem s U ∧ Dj_short_d k ω r s :=
    (sep s).trans (and_congr Iff.rfl (sat s))
  obtain_dep ⟨E, diff⟩ := KP.difference_exists_d k A D
  by_cases ne : ∃ s, M.mem s E
  · obtain_dep ⟨R, wo, rel⟩ := dj_mouse_wellorder_l C hw fam
    obtain_dep ⟨t, te, min⟩ := wo.least E (fun s se => ((read s).mp ((diff s).mp se).1).1) ne
    obtain ⟨td, nt⟩ := (diff t).mp te
    obtain ⟨tu, ht⟩ := (read t).mp td
    refine ⟨t, .inl tu, fun s => ⟨?_, ?_⟩⟩
    · intro sa
      obtain ⟨hs, low⟩ := front s sa
      exact ⟨sub s sa, hs, .inr (fun h => nt (h.elim (fun eq => eq.symm ▸ sa) (low t ht)))⟩
    · rintro ⟨su, hs, same | high⟩
      · exact (KP.mem_irrefl_d k U (same ▸ tu)).elim
      apply Classical.byContradiction
      intro ns
      have se := (diff s).mpr ⟨(read s).mpr ⟨su, hs⟩, ns⟩
      exact high ((min s se).imp (Z.1.eq_of_same_members t s) (fun h => ((rel t s).mp h).2.2))
  · refine ⟨U, .inr rfl, fun s => ⟨fun sa => ⟨sub s sa, (front s sa).1, .inl rfl⟩, ?_⟩⟩
    rintro ⟨su, hs, _⟩
    exact Classical.byContradiction fun ns => ne ⟨s, (diff s).mpr ⟨(read s).mpr ⟨su, hs⟩, ns⟩⟩

theorem dj_block_bound_l {κ D : M.Domain} (mk : M.mem μ κ) (ok : M.IsOrdinal κ)
    (all : ∀ x, M.mem x D → Dj_block_mem_d k ω μ U i x) : M.CardinalLessOrEqual I D κ := by
  classical
  by_cases ne : ∃ x, M.mem x D
  · obtain_dep ⟨x, xd⟩ := ne
    obtain_dep ⟨Y, block, _⟩ := all x xd
    have sub : M.MemberSubset D Y := by
      intro y yd
      obtain_dep ⟨W, b, yw⟩ := all y yd
      exact b.unique_l Z block ▸ yw
    obtain_dep ⟨_, _, _, _, _, _, _, _, _, f, fi⟩ := block
    obtain_dep ⟨_, inc⟩ := ZF.exists_inclusionInjection Z I sub
    obtain_dep ⟨_, g⟩ := ZF.exists_inclusionInjection Z I (ok.transitive μ mk)
    obtain_dep ⟨_, fg⟩ := ZF.exists_compositionInjection Z I fi g
    balance [ZF.exists_compositionInjection Z]
  · exact ZF.exists_inclusionInjection Z I (fun x hx => (ne ⟨x, hx⟩).elim)

end YesMetaZFC.SetTheory.InnerModel
