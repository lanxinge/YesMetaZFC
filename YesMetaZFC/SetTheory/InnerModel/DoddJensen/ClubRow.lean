import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ClubColumn
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetAgreement

/-! # 用单个临界点子集同时记录一段测度值
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ X U F P f : M.Domain} (C : M.Models ZFC)
open Ideal
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

section
variable (e : Extensional M)

set_predicate Dj_row_d / dj_row_m (κ Q h r x) in M using e :=
  ⟪(∃ u ∈ x, u ∈ κ) ∧ ∃ i ∈ κ, ∀ j ∈ κ,
    j ∈ x ↔ ∃ p ∈ Q, kpair0_sat_l(p,i,j) ∧ ∃ v ∈ r, rd_entry0_sat_l(p,v,h)⟫

private set_predicate Dj_row_bit_d / dj_row_bit_m (κ Q h A g v) in M using e :=
  ⟪∃ i ∈ κ, ∃ j ∈ κ, ∃ p ∈ Q, kpair0_sat_l(p,i,j) ∧ rd_entry0_sat_l(p,v,h) ∧
    ∃ x ∈ A, rd_entry0_sat_l(i,x,g) ∧ j ∈ x⟫
end

theoremₛ dj_row_delta_l {n} (κ Q h r x : Term n) : (dj_row_m κ Q h r x).IsDelta0 :=
  .conj (.existsMem _ (.mem ..)) (.existsMem _ (.forallMem _ (.iff (.mem ..)
    (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))))

/-- 每一行对应枚举中的一个元素。负例所在的行留空，滤子真性排除了空的正例。 -/
theoremₛ Dj_stage_d.row_l {Q h t} (st : Dj_stage_d κ X U)
    (en : Ra_enumerable_d κ X) (sq : M.IsCartesianProduct I Q κ κ)
    (inj : M.IsSetInjectionFromTo I h Q κ) (qx : M.mem Q X) (hx : M.mem h X) (tx : M.mem t X) :
    ∃ r, M.mem r X ∧ M.MemberSubset r κ ∧
      (∀ x, M.mem x t → M.mem x U → Dj_row_d κ Q h r x) ∧
      ∀ x, M.MemberSubset x κ → Dj_row_d κ Q h r x → M.mem x U := by
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨T, g, tx', tt, inT, gx, fn, onto⟩ := en t tx
  obtain_dep ⟨A, ca⟩ := ra_cut_exists_l k U T
  have ax := (ja_value_closed_l K oa lx).2 T tx' A ca
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ dj_row_bit_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))))) }
  let ρ : Env M 5 := ⟨Fin.cases κ (Fin.cases Q (Fin.cases h (Fin.cases A (fun _ => g)))), fun _ => g⟩
  have read v : φ.denote ρ v ↔ Dj_row_bit_d κ Q h A g v := readₛ dj_row_bit_sat_l Z.1 ..
  obtain_dep ⟨r, rx, sep⟩ := ja_separation_l Z oa lx st.index φ ρ
    (Fin.cases st.index (Fin.cases qx (Fin.cases hx (Fin.cases ax (fun _ => gx)))))
  have bit {i j} (ik : M.mem i κ) (jk : M.mem j κ) :
      (∃ p, M.mem p Q ∧ KPair_d M p i j ∧ ∃ v, M.mem v r ∧ Rd_entry_d p v h) ↔
      ∃ x, M.mem x A ∧ Rd_entry_d i x g ∧ M.mem j x := by
    constructor
    · rintro ⟨p, _, pair, v, vr, pv⟩
      obtain_dep ⟨a, _, b, _, q, _, tag, qv, ex⟩ := (read v).mp ((sep v).mp vr).2
      obtain rfl := inj.2 p q v pv qv
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair tag
      exact ex
    · intro ex
      obtain_dep ⟨p, pair⟩ := I.total i j
      have pq := (sq p).mpr ⟨i, ik, j, jk, pair⟩
      obtain_dep ⟨v, vk, pv⟩ := inj.1.2.2 p pq
      exact ⟨p, pq, pair, v, (sep v).mpr ⟨vk, (read v).mpr ⟨i, ik, j, jk, p, pq, pair, pv, ex⟩⟩, pv⟩
  have uniq := (fn0_function_l k fn).1.2
  refine ⟨r, rx, fun v hv => ((sep v).mp hv).1, ?_, ?_⟩
  · intro x xt xu
    have xT := tt t inT x xt
    obtain_dep ⟨i, ix⟩ := onto x xT
    obtain_dep ⟨u, ux⟩ := st.ultra.proper x xu
    have ik := (fn.bound_l ix).1
    refine ⟨⟨u, ux, st.ultra.base.bounds x xu u ux⟩, i, ik, fun j jk => Iff.trans ?_ (bit ik jk).symm⟩
    exact ⟨fun jx => ⟨x, ca.2 x xT xu, ix, jx⟩, fun ⟨y, _, iy, jy⟩ => uniq i y x iy ix ▸ jy⟩
  · rintro x xk ⟨⟨u, ux, uk⟩, i, ik, eq⟩
    obtain_dep ⟨y, ya, iy, _⟩ := (bit ik uk).mp ((eq u uk).mp ux)
    have yu := (ca.1 y ya).2
    have e : x = y := by
      apply Z.1.eq_of_same_members
      intro j
      constructor
      · intro jx
        have jk := xk j jx
        obtain_dep ⟨z, _, iz, jz⟩ := (bit ik jk).mp ((eq j jk).mp jx)
        exact uniq i z y iz iy ▸ jz
      · intro jy
        have jk := st.ultra.base.bounds y yu j jy
        exact (eq j jk).mpr ((bit ik jk).mpr ⟨y, ya, iy, jy⟩)
    exact e.symm ▸ yu

end YesMetaZFC.SetTheory.InnerModel
