import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderDecision
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderGround

/-! # 指定层内的函数族和逐点二元关系
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X A δ Y B j T G H f g : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (l : M.Models KP) in
/-- 代表函数在 Λ 内取，而值域 A 可以是外部的像集。 -/
set_predicate Dj_pool_d / dj_pool_m (Λ κ A G) in M using l, l.1 :=
  ⟪Dj_host_d(κ,Λ) ∧ ∀ f, f ∈ G ↔ Fn0_d(κ,A,f) ∧ f ∈ Λ⟫

/-- P 可以是某个相对构造层的成员关系，也可以是整个 K。
只在 κ 上作选择，值域 A 只需被一个 P 中的集合包住。 -/
structure Dj_family_ops_d (κ : M.Domain) (P : M.Domain → Prop) : Prop where
  index : P κ
  sep : ∀ ⦃D⦄, P D → ∀ {n} (φ : Delta0UnarySchema n) (ρ : Env M n),
    (∀ i, P (ρ.bound i)) → ∃ S, P S ∧ ∀ x, M.mem x S ↔ M.mem x D ∧ φ.denote ρ x
  select : ∀ ⦃T⦄, P T → ∀ {n} (φ : Delta0BinarySchema n) (ρ : Env M n),
    (∀ i, P (ρ.bound i)) → (∀ i, M.mem i κ → ∃ v, M.mem v T ∧ φ.denote ρ v i) →
    ∃ f, P f ∧ Fn0_d κ T f ∧ ∀ i v, Rd_entry_d i v f → φ.denote ρ v i

structure Dj_stock_d (κ A G : M.Domain) (P : M.Domain → Prop) : Prop extends Dj_family_ops_d κ P where
  read : ∀ f, M.mem f G ↔ Fn0_d κ A f ∧ P f

include Z in
theoremₛ Dj_pool_d.stock_l (p : Dj_pool_d Λ κ A G) : Dj_stock_d κ A G (fun x => M.mem x Λ) := by
  obtain_dep ⟨_,_,oa,lev⟩ := p.1.2
  exact ⟨⟨p.1.1,fun _ ax => ja_separation_l Z oa lev ax,
    fun _ tx => ja_uniform_l Z oa lev p.1.1 tx⟩,p.2⟩

include Z

theoremₛ dj_pool_exists_l (host : Dj_host_d κ Λ) (A : M.Domain) : ∃ G, Dj_pool_d Λ κ A G := by
  obtainₛ S, space := ⟪κ ⟶ A⟫ using I
  obtainₛ G, sep := ⟪f ∈ S | f ∈ Λ⟫
  exact ⟨G, host, fun f => (sep f).trans (and_congr
    ((space f).trans ⟨fn0_of_function_l k, fn0_function_l k⟩) Iff.rfl)⟩

def Dj_apply_d (f g : M.Domain) (P : M.Domain → M.Domain → Prop) (i l : M.Domain) : Prop :=
  ∃ x y, Rd_entry_d i x f ∧ Rd_entry_d l y g ∧ P x y

omit Z in
theoremₛ dj_apply_iff_l {i l x y} (ff : Fn0_d κ A f) (fg : Fn0_d κ A g)
    (ix : Rd_entry_d i x f) (ly : Rd_entry_d l y g) (P : M.Domain → M.Domain → Prop) :
    Dj_apply_d f g P i l ↔ P x y := by
  refine ⟨?_, fun h => ⟨x, y, ix, ly, h⟩⟩
  rintro ⟨u, v, iu, lv, uv⟩
  exact ff.2.2 i (ff.bound_l iu).1 u (ff.bound_l iu).2 x (ff.bound_l ix).2 iu ix ▸
    fg.2.2 l (fg.bound_l lv).1 v (fg.bound_l lv).2 y (fg.bound_l ly).2 lv ly ▸ uv

/-- 先用代表函数构造矩阵，再用低部的一致性将它放入原层。 -/
theoremₛ Dj_stock_d.matrix_l {P : M.Domain → Prop} {Q}
    (sq : M.IsCartesianProduct I Q κ κ)
    (cq : P Q) (full : ∀ R, M.MemberSubset R Q → P R → M.mem R X)
    (pool : Dj_stock_d κ A G P) (ct : P T) (at' : M.MemberSubset A T)
    (fg : M.mem f G) (gg : M.mem g G) {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (par : ∀ i, P (ρ.bound i)) :
    Dj_matrix_in_d κ X (Dj_apply_d f g (φ.denote ρ)) := by
  have ck := pool.index
  obtain ⟨fn, cf⟩ := (pool.read f).mp fg
  obtain ⟨gn, cg⟩ := (pool.read g).mp gg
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
  obtain_dep ⟨R, cr, sep⟩ := pool.sep cq ψ η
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
