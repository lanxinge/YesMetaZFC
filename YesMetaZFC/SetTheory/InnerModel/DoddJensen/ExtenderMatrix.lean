import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderDecision
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreOperations

/-! # K 中的函数族和逐点二元关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω κ X A δ Y B j T G H f g : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
/-- A 可为原模型在另一个传递层中的像。只要求代表函数自身属于 K。 -/
set_predicate Dj_pool_d / dj_pool_m (ω κ A G) in M using l, l.1 :=
  ⟪∀ f, f ∈ G ↔ Fn0_d(κ,A,f) ∧ Dj_core_d(ω,f)⟫

theoremₛ dj_pool_exists_l (ω κ A : M.Domain) : ∃ G, Dj_pool_d k ω κ A G := by
  obtainₛ S, space := ⟪κ ⟶ A⟫ using I
  obtainₛ G, sep := ⟪f ∈ S | Dj_core_d(ω, f)⟫
  exact ⟨G, fun f => (sep f).trans (and_congr
    ((space f).trans ⟨fn0_of_function_l k, fn0_function_l k⟩) Iff.rfl)⟩

def Dj_apply_d (f g : M.Domain) (P : M.Domain → M.Domain → Prop) (i l : M.Domain) : Prop :=
  ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d l y g ∧ P x y

theoremₛ dj_apply_iff_l {i l x y} (ff : Fn0_d κ A f) (fg : Fn0_d κ A g)
    (ix : Rd_entry_d i x f) (ly : Rd_entry_d l y g) (P : M.Domain → M.Domain → Prop) :
    Dj_apply_d f g P i l ↔ P x y := by
  refine ⟨?_, fun h => ⟨x, y, ix, ly, h⟩⟩
  rintro ⟨u, v, iu, lv, uv⟩
  exact ff.2.2 i (ff.bound_l iu).1 u (ff.bound_l iu).2 x (ff.bound_l ix).2 iu ix ▸
    fg.2.2 l (fg.bound_l lv).1 v (fg.bound_l lv).2 y (fg.bound_l ly).2 lv ly ▸ uv

/-- 先在 K 中构造矩阵。编号对的所有 K 子集都在底层时，矩阵可用于迭代坐标检验。 -/
theoremₛ Dj_pool_d.matrix_l {Q} (hw : M.IsOmega ω) (ok : M.IsOrdinal κ)
    (sq : M.IsCartesianProduct I Q κ κ)
    (full : ∀ R, M.MemberSubset R Q → Dj_core_d k ω R → M.mem R X)
    (pool : Dj_pool_d k ω κ A G) (ct : Dj_core_d k ω T) (at' : M.MemberSubset A T)
    (fg : M.mem f G) (gg : M.mem g G) {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (par : ∀ i, Dj_core_d k ω (ρ.bound i)) :
    Dj_matrix_in_d κ X (Dj_apply_d f g (φ.denote ρ)) := by
  have ck := dj_core_ordinal_l Z (ω := ω) κ ok
  have cq := ck.product_l Z hw ck sq
  obtain ⟨fn, cf⟩ := (pool f).mp fg
  obtain ⟨gn, cg⟩ := (pool g).mp gg
  let η := (((ρ.push g).push f).push T).push κ
  let e (i : Fin n) : Term (n+9) := .bound ⟨i.val + 9, by omega⟩
  let ψ : Delta0UnarySchema (n+4) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed, e]]
      Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
        (.conj (kpair0_m (.bound 2) (.bound 1) .newest) (Formula.existsMem (.bound 4)
          (Formula.existsMem (.bound 5) (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 7))
            (.conj (rd_entry0_m (.bound 2) .newest (.bound 8))
              (binary_pred_m φ.toBinarySchema e (.bound 1) .newest)))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _
      (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (φ.delta0.bind_l _))))))) }
  have read p : ψ.denote η p ↔ ∃ i, M.mem i κ ∧ ∃ l, M.mem l κ ∧ KPair_d M p i l ∧
      ∃ x, M.mem x T ∧ ∃ y, M.mem y T ∧ Rd_entry_d i x f ∧ Rd_entry_d l y g ∧ φ.denote ρ x y := by
    simp only [schema_read, ψ, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, kpair0_sat_l Z.1,
      rd_entry0_sat_l Z.1, binary_pred_sat_l]
    rfl
  obtain_dep ⟨R, cr, sep⟩ := cq.sep_l Z hw ψ η
    (Fin.cases ck (Fin.cases ct (Fin.cases cf (Fin.cases cg par))))
  refine ⟨R, full R (fun p hp => ((sep p).mp hp).1) cr, fun i ik l lk => ⟨?_, ?_⟩⟩
  · rintro ⟨p, pair, pr⟩
    obtain_dep ⟨a, _, b, _, tag, x, _, y, _, ix, ly, val⟩ := (read p).mp ((sep p).mp pr).2
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair tag
    exact ⟨x, y, ix, ly, val⟩
  · rintro ⟨x, y, ix, ly, val⟩
    obtain_dep ⟨p, pair⟩ := I.total i l
    exact ⟨p, pair, (sep p).mpr ⟨(sq p).mpr ⟨i, ik, l, lk, pair⟩, (read p).mpr
      ⟨i, ik, l, lk, pair, x, at' x (fn.bound_l ix).2, y, at' y (gn.bound_l ly).2, ix, ly, val⟩⟩⟩

end YesMetaZFC.SetTheory.InnerModel
