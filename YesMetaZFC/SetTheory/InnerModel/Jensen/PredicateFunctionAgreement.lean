import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateImageAgreement
open scoped YesMetaZFC.Tactic.Slim

/-! # 子集的一致性推出短函数的一致性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ Y X V U a b : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Ra_family_row_d / ra_family_row_m (κ Y f g i) in M using e :=
  ⟪∃ T ∈ Y, Formula.satisfies_isTransitive_iff(T) ∧ fn0_sat_l(κ,T,g) ∧
    (∀ x ∈ T, ∃ j ∈ κ, rd_entry0_sat_l(j,x,g)) ∧ ∃ x ∈ T, rd_entry0_sat_l(i,x,f)⟫

variable (e : Extensional M) in
private set_predicate Ra_family_val_d / ra_family_val_m (κ Y G v p) in M using e :=
  ⟪∃ i ∈ κ, ∃ j ∈ κ, kpair0_sat_l(p,i,j) ∧
    ∃ g ∈ Y, rd_entry0_sat_l(i,g,G) ∧ rd_entry0_sat_l(j,v,g)⟫

namespace Ra_agree_d
variable (ob : M.IsOrdinal b) (ly : Ja_value_d V b Y)
  (oa : M.IsOrdinal a) (lx : Ja_value_d U a X) (h : Ra_agree_d κ Y X)
include Z ob ly oa lx h

variable (yx : M.mem Y X)
include yx

omit ob in
/-- 同时枚举各个函数值的传递容器，得到定义域为 κ × κ 的单张表。 -/
private theoremₛ table_l {f Q} (fx : M.mem f X) (fn : Fn0_d κ Y f)
    (qy : M.mem Q Y) (sq : M.IsCartesianProduct I Q κ κ) :
    ∃ g T, M.mem g X ∧ Fn0_d Q T g ∧ Rd_fun_d .range g g g T ∧ M.TransitiveSet T ∧
      ∀ i x, Rd_entry_d i x f → M.mem x T := by
  have kx := h.sub κ h.index
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ set! (i g κ Y f) ⟪⌜ra_family_row_m⌝ₚ(κ, Y, f, g, i)⟫
    delta0 := deltaₛ .existsMem _ (.conj (Formula.isTransitive_delta0 _) (.conj (fn0_delta_l ..)
      (.conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))) (.existsMem _ (rd_entry0_delta_l ..))))) }
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases Y (fun _ => f)), fun _ => f⟩
  have row g i : φ.denote ρ g i ↔ Ra_family_row_d κ Y f g i := readₛ ra_family_row_sat_l Z.1 ..
  haveₛ⟨G, gx, rows, choose⟩ := ja_uniform_l Z oa lx kx yx φ ρ (by rowₛ) (by
      intro i ik
      chaseₛ [fn, ik] at i as ⟨x, xy, ix⟩
      haveₛ⟨T, g, ty, tr, xt, gy, fg, onto⟩ := h.small x xy
      exact ⟨g, gy, (row g i).mpr ⟨T, ty, tr, fg, fun u hu =>
        (onto u hu).imp (fun _ q => ⟨(fg.bound_l q).1, q⟩), x, xt, ix⟩⟩)
  let ψ : Delta0BinarySchema 3 := {
    code := closedₛ set! (p v κ Y G) ⟪⌜ra_family_val_m⌝ₚ(κ, Y, G, v, p)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) }
  let η := envₛ[κ, Y, G]
  have val v p : ψ.denote η v p ↔ Ra_family_val_d κ Y G v p := readₛ ra_family_val_sat_l Z.1 ..
  haveₛ⟨g, gX, graph, get⟩ := ja_uniform_l Z oa lx (h.sub Q qy) yx ψ η (by rowₛ) (by
      intro p pq
      haveₛ⟨i, ik, j, jk, pair⟩ := (sq p).mp pq
      chaseₛ [rows] at i as ⟨u, uy, iu⟩
      haveₛ⟨T, ty, _, gu, _⟩ := (row u i).mp (choose i u iu)
      chaseₛ [gu] at j as ⟨v, vt, jv⟩
      exact ⟨v, ja_value_trans_l K ly T ty v vt, (val v p).mpr ⟨i, ik, j, jk, pair, u, uy, iu, jv⟩⟩)
  haveₛ⟨T, _, ran⟩ := (ja_value_closed_l K oa lx).1.exists_l k .range gX gX gX
  have put {i u j v} (iu : Rd_entry_d i u G) (jv : Rd_entry_d j v u) : M.mem v T := by
    haveₛ⟨_, _, _, gu, _⟩ := (row u i).mp (choose i u iu)
    haveₛ⟨p, pair⟩ := I.total i j
    have pq := (sq p).mpr ⟨i, (rows.bound_l iu).1, j, (gu.bound_l jv).1, pair⟩
    chaseₛ [graph] at p as ⟨w, _, pw⟩
    haveₛ⟨a, _, b, _, pair', s, _, as', bw⟩ := (val w p).mp (get p w pw)
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
    obtain rfl := (fn0_function_l k rows).1.2 i u s iu as'
    exact (ran v).mpr ⟨p, (fn0_function_l k gu).1.2 j w v bw jv ▸ pw⟩
  refine ⟨g, T, gX, graph.retarget_l (fun i v iv => (ran v).mpr ⟨i, iv⟩), ran, ?_, ?_⟩
  · intro v vt x xv
    haveₛ⟨p, pv⟩ := (ran v).mp vt
    haveₛ⟨i, _, j, _, _, u, _, iu, jv⟩ := (val v p).mp (get p v pv)
    haveₛ⟨A, _, tr, gu, onto, _⟩ := (row u i).mp (choose i u iu)
    balance [put] via [onto x (tr v (gu.bound_l jv).2 x xv)]
  · intro i x ix
    chaseₛ [rows] at i as ⟨u, _, iu⟩
    haveₛ⟨_, _, _, _, onto, z, zt, iz⟩ := (row u i).mp (choose i u iu)
    chaseₛ

/-- 每个从 κ 映入小层的函数都在小层内。 -/
theoremₛ function_l (coll : ∀ D, M.mem D Y → Ra_collect_d Y D)
    .. (fx fn) : M.mem f Y := by
  have cl := (ja_value_closed_l K ob ly).1
  haveₛ⟨Q, qy, sq⟩ := ja_prod_l k cl h.index h.index
  haveₛ⟨g, T, gx, fg, ran, tr, inc⟩ := h.table_l via []
  have ty := (h.image_l Z ob ly oa lx (coll Q qy) qy gx fg ran tr).1
  haveₛ⟨P, py, prod⟩ := ja_prod_l k cl h.index ty
  apply h.subset_l k cl (ja_value_closed_l K oa lx).1 py fx
  intro p pf
  haveₛ⟨i, ik, v, _, pair⟩ := fn.1 p pf
  exact (prod p).mpr ⟨i, ik, v, inc i v ⟨p, pair, pf⟩, pair⟩

end Ra_agree_d

end YesMetaZFC.SetTheory.InnerModel
