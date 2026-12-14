import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverEmbedding

/-! # 由二元关系恢复派生测度的迹

以 κ 为指标给 K 中的小集合编号。把它所含的 κ 子集写成关系的行，
在关系的像中读取第 κ 列，便在 K 内分离出整族的测度迹。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ κ τ η B j A Q U : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_matrix_d / dj_matrix_m (κ T f p) in M using e :=
  ⟪∃ i ∈ κ, ∃ a ∈ κ, kpair0_sat_l(p,i,a) ∧ ∃ x ∈ T, rd_entry0_sat_l(x,i,f) ∧ a ∈ x⟫

variable (e : Extensional M) in
private set_predicate Dj_seed_column_d / dj_seed_column_m (κ f R x) in M using e :=
  ⟪x ⊆ κ ∧ ∃ i ∈ κ, rd_entry0_sat_l(x,i,f) ∧ rd_entry0_sat_l(i,κ,R)⟫

/-- A 已含 K 的全部临界点子集和二元关系。 -/
def Dj_agree_d (k : M.Models KP) (ω κ Q A : M.Domain) : Prop :=
  ∀ R, Dj_core_d k ω R → (M.MemberSubset R κ ∨ M.MemberSubset R Q) → M.mem R A

def Dj_amen_d (k : M.Models KP) (ω κ U : M.Domain) : Prop :=
  ∀ T, Dj_small_d k ω κ T → ∃ V, Dj_core_d k ω V ∧ Ra_cut_d U T V

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

theoremₛ dj_matrix_l {T f} (ok : M.IsOrdinal κ) (sq : M.IsCartesianProduct I Q κ κ)
    (tk : Dj_core_d k ω T) (fk : Dj_core_d k ω f) (fi : M.IsSetInjectionFromTo I f T κ) :
    ∃ R, Dj_core_d k ω R ∧ M.MemberSubset R Q ∧ ∀ x i, Rd_entry_d x i f →
      ∀ a, M.mem a κ → (M.mem a x ↔ Rd_entry_d i a R) := by
  have hk := dj_core_ordinal_l Z (ω := ω) κ ok
  have qk := hk.product_l Z hw hk sq
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases T (fun _ => f)), fun _ => f⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ dj_matrix_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (.mem ..))))) }
  have sat p : φ.toUnarySchema.denote ρ p ↔ Dj_matrix_d κ T f p := readₛ dj_matrix_sat_l Z.1 ..
  obtain_dep ⟨R, rk, sep⟩ := qk.sep_l Z hw φ ρ (Fin.cases hk (Fin.cases tk (fun _ => fk)))
  refine ⟨R, rk, fun p hp => ((sep p).mp hp).1, ?_⟩
  intro x i xi a ak
  constructor
  · intro ax
    obtain_dep ⟨p, pair⟩ := I.total i a
    have ik := fi.1.output_mem_of_pairMember xi
    exact ⟨p, pair, (sep p).mpr ⟨(sq p).mpr ⟨i, ik, a, ak, pair⟩, (sat p).mpr
      ⟨i, ik, a, ak, pair, x, fi.1.input_mem_of_pairMember xi, xi, ax⟩⟩⟩
  · rintro ⟨p, pair, pr⟩
    obtain_dep ⟨t, _, b, _, code, y, _, yt, by'⟩ := (sat p).mp ((sep p).mp pr).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair code
    exact (fi.2 x y i xi yt).symm ▸ by'

/-- 只需在 K 中找到一张矩阵，其 κ 列读出给定族的滤子判定。 -/
theoremₛ dj_column_cut_l {T f S} (ok : M.IsOrdinal κ)
    (tk : Dj_core_d k ω T) (fk : Dj_core_d k ω f) (sk : Dj_core_d k ω S)
    (fn : Fn0_d T κ f) (bound : ∀ x, M.mem x U → M.MemberSubset x κ)
    (test : ∀ x i, Rd_entry_d x i f → M.MemberSubset x κ → (M.mem x U ↔ Rd_entry_d i κ S)) :
    ∃ V, Dj_core_d k ω V ∧ Ra_cut_d U T V := by
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases f (fun _ => S)), fun _ => S⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ dj_seed_column_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .conj (.atom ..) (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))) }
  have read x : φ.toUnarySchema.denote ρ x ↔ Dj_seed_column_d κ f S x := readₛ dj_seed_column_sat_l Z.1 ..
  obtain_dep ⟨V, vk, cut⟩ := tk.sep_l Z hw φ ρ
    (Fin.cases (dj_core_ordinal_l Z κ ok) (Fin.cases fk (fun _ => sk)))
  refine ⟨V, vk, ra_cut_iff_l.mpr (fun x => (cut x).trans (and_congr_right fun xt => (read x).trans ?_))⟩
  constructor
  · rintro ⟨xk, i, _, xi, ik⟩
    exact (test x i xi xk).mpr ik
  · intro xu
    obtain_dep ⟨i, ik, xi⟩ := fn.2.1 x xt
    have xk := bound x xu
    exact ⟨xk, i, ik, xi, (test x i xi xk).mp xu⟩

variable {Φ : List Lr_formula} (h : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include h

theoremₛ Dj_lift_d.column_l {R S x i} (u : Ed_filter_d I j κ κ U)
    (rs : Rd_entry_d R S j) (xb : M.mem x B) (xk : M.MemberSubset x κ) (ik : M.mem i κ)
    (row : ∀ a, M.mem a κ → (M.mem a x ↔ Rd_entry_d i a R)) :
    M.mem x U ↔ Rd_entry_d i κ S := by
  have m := h.toLr_map_d
  obtain_dep ⟨y, xy⟩ := m.value_l xb
  let ρ (L a t : M.Domain) : Env M 4 := ⟨Fin.cases L (Fin.cases a (Fin.cases i (fun _ => t))), fun _ => i⟩
  let p : Formula 1 4 := Formula.forallMem .newest (.iff (.mem .newest (.bound 2))
    (rd_entry0_m (.bound 3) .newest (.bound 4)))
  have read L a t : Formula.satisfies (ρ L a t) p ↔
      ∀ z, M.mem z L → (M.mem z a ↔ Rd_entry_d i z t) := by
    simp only [p, Formula.satisfies_forallMem_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      rd_entry0_sat_l Z.1]
    rfl
  have tr := m.delta_l Z hw p (by simp -implicitDefEqProofs [p, Definitional.Formula.FreeClosed])
    (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..))) (ρ κ x R) (ρ δ y S)
    (Fin.cases h.move (Fin.cases xy (Fin.cases (h.fixed i ik) (fun _ => rs))))
  have val := (read δ y S).mp (tr.mp ((read κ x R).mpr row)) κ h.upper
  exact (u x).trans (Iff.trans ⟨fun ⟨_, _, xz, kz⟩ => m.unique_l xz xy ▸ kz,
    fun ky => ⟨xk, y, xy, ky⟩⟩ val)

theoremₛ Dj_lift_d.amen_l (u sq)
    (agree : Dj_agree_d k ω κ Q A) : Dj_amen_d k ω κ U := by
  rintro T ⟨tk, f, fk, fi⟩
  obtain_dep ⟨R, rk, rq, row⟩ := dj_matrix_l Z hw h.limit.1 sq tk fk fi
  have ra := agree R rk (.inr rq)
  obtain_dep ⟨S, rs⟩ := h.toLr_map_d.value_l (h.subLevel R ra)
  refine dj_column_cut_l Z hw h.limit.1 tk fk (h.target R S ra rs) (fn0_of_function_l k fi.1)
    (fun x xu => ((u x).mp xu).1) (fun x i xi xk => ?_)
  have xt := fi.1.input_mem_of_pairMember xi
  exact h.column_l Z hw u rs (h.subLevel x (agree x (tk.transitive_l Z xt) (.inl xk)))
    xk (fi.1.output_mem_of_pairMember xi) (row x i xi)

end YesMetaZFC.SetTheory.InnerModel
