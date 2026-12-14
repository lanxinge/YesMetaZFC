import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ClubRowBounds
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSmallMembers
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalCompression

/-! # 从小规模的低部幂集回读共尾迭代的 club 测度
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

variable (e : Extensional M) in
private set_predicate Dj_verified_row_d / dj_verified_row_m (κ Q h P f γ δ v x) in M using e :=
  ⟪∃ r ∈ P, (∃ i ∈ γ, rd_entry0_sat_l(r,i,f)) ∧ Dj_row_d(κ,Q,h,r,x) ∧
    ∀ y ∈ P, Dj_row_d(κ,Q,h,r,y) → (∃ j ∈ δ, rd_entry0_sat_l(y,j,f)) → v ∈ y⟫

variable (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
  (club : Oc_club_filter_d κ F) (cut : Ra_cut_d F X U) (it : Dj_iterable_d k κ X U)
  (pow : ∀ x, M.mem x P ↔ M.MemberSubset x κ ∧ M.mem x X)
include hw wk reg club cut it pow

/-- 迭代层可由严格小于 κ 的源层共尾覆盖，又有 K 中的低部幂集编号。
正确的候选全都通过有界检验，错误的候选至少被一个反例淘汰。 -/
theoremₛ dj_club_recover_l {A j} (mk : M.mem μ κ)
    (size : M.CardinalLessOrEqual I A μ) (fn : Fn0_d A X j) (cof : Ra_cofinal_d X j)
    (en : Ra_enumerable_d κ X) (small : Dj_small_d k ω κ P) : Dj_core_d k ω U := by
  have st := it.stage_l Z
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨Q, h, qx, hx, sq, pair⟩ := ja_square_into_l Z hw oa lx st.limit_l st.index
  obtain_dep ⟨cp, f, cf, inj⟩ := small
  obtain_dep ⟨γ, gk, good⟩ := dj_section_bound_l C reg inj st pow (fun x xu => (cut.1 x xu).1)
    en mk size fn cof sq pair qx hx
  obtain_dep ⟨δ, dk, bad⟩ := dj_bad_bound_l C reg inj gk Q h U
  obtain_dep ⟨v, vk, column⟩ := dj_club_column_l C hw wk reg club cut st pow inj dk
  let φ : Delta0UnarySchema 8 := {
    code := closedₛ dj_verified_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8) .newest
    delta0 := deltaₛ .existsMem _ (.conj (.existsMem _ (rd_entry0_delta_l ..)) (.conj
      (dj_row_delta_l ..) (.forallMem _ (.imp (dj_row_delta_l ..)
        (.imp (.existsMem _ (rd_entry0_delta_l ..)) (.mem ..)))))) }
  let ρ : Env M 8 := ⟨Fin.cases κ (Fin.cases Q (Fin.cases h (Fin.cases P
    (Fin.cases f (Fin.cases γ (Fin.cases δ (fun _ => v))))))), fun _ => κ⟩
  have ck := dj_core_ordinal_l Z (ω := ω) κ st.ordinal
  have cq := ck.product_l Z hw ck sq
  have ch := (it.small_member_l C hw wk en hx).1
  have read x : φ.denote ρ x ↔ Dj_verified_row_d κ Q h P f γ δ v x := readₛ dj_verified_row_sat_l Z.1 ..
  obtain_dep ⟨E, ce, sep⟩ := cp.sep_l Z hw φ ρ
    (Fin.cases ck (Fin.cases cq (Fin.cases ch (Fin.cases cp (Fin.cases cf
      (Fin.cases (ck.transitive_l Z gk) (Fin.cases (ck.transitive_l Z dk) (fun _ => ck.transitive_l Z vk))))))))
  have same : E = U := by
    apply Z.1.eq_of_same_members
    intro x
    rw [sep, read]
    constructor
    · rintro ⟨xp, r, _, ⟨i, ig, ri⟩, row, pass⟩
      apply Classical.byContradiction
      intro no
      obtain_dep ⟨y, w, yp, ry, miss, yw, wd⟩ := bad r i ri ig ⟨x, xp, row, no⟩
      exact miss ((column y w yw wd).mp (pass y yp ry ⟨w, wd, yw⟩))
    · intro xu
      obtain_dep ⟨r, i, rp, ri, ig, row, all⟩ := good x xu
      refine ⟨(pow x).mpr ⟨st.ultra.base.bounds x xu, (cut.1 x xu).1⟩,
        r, rp, ⟨i, ig, ri⟩, row, ?_⟩
      rintro y yp ry ⟨w, wd, yw⟩
      exact (column y w yw wd).mpr (all y yp ry)
  exact same ▸ ce

end YesMetaZFC.SetTheory.InnerModel
