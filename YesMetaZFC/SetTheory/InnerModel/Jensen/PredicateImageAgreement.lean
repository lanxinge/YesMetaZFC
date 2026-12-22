import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetAgreement

/-! # 子集一致的两层中枚举图的还原
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {κ Y X V U a b : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (e : Extensional M) in
private set_predicate Ra_image_edge_d / ra_image_edge_m (D T g p) in M using e :=
  ⟪∃ i ∈ D, ∃ j ∈ D, kpair0_sat_l(p,i,j) ∧ ∃ x ∈ T, ∃ y ∈ T,
    rd_entry0_sat_l(i,x,g) ∧ rd_entry0_sat_l(j,y,g) ∧ x ∈ y⟫

/-- 将任意编号的隶属关系拉回到该编号的定义域。允许同一元素有多个编号。 -/
theoremₛ ja_image_edge_l {D T g Q} (oa : M.IsOrdinal a) (lx : Ja_value_d U a X)
    (dx : M.mem D X) (gx : M.mem g X) (fn : Fn0_d D T g) (ran : Rd_fun_d .range g g g T)
    (qx : M.mem Q X) (sq : M.IsCartesianProduct I Q D D) :
    ∃ R, M.mem R X ∧ M.MemberSubset R Q ∧ ∀ {i j x y},
      Rd_entry_d i x g → Rd_entry_d j y g → (Rd_entry_d i j R ↔ M.mem x y) := by
  have tx := (ja_value_closed_l K oa lx).1 .range g g g gx gx gx T ran
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ra_image_edge_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))))) }
  let ρ : Env M 3 := ⟨Fin.cases D (Fin.cases T (fun _ => g)), fun _ => g⟩
  have read p : φ.denote ρ p ↔ Ra_image_edge_d D T g p := readₛ ra_image_edge_sat_l Z.1 ..
  obtain_dep ⟨R, rx, sep⟩ := ja_separation_l Z oa lx qx φ ρ
    (Fin.cases dx (Fin.cases tx (fun _ => gx)))
  have f := fn0_function_l k fn
  have edge {i j x y} (ix : Rd_entry_d i x g) (jy : Rd_entry_d j y g) :
      Rd_entry_d i j R ↔ M.mem x y := by
    constructor
    · rintro ⟨p, pair, pr⟩
      obtain_dep ⟨a, _, b, _, pair', u, _, v, _, au, bv, uv⟩ := (read p).mp ((sep p).mp pr).2
      obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair pair'
      exact f.1.2 i u x au ix ▸ f.1.2 j v y bv jy ▸ uv
    · intro xy
      obtain_dep ⟨p, pair⟩ := I.total i j
      obtain ⟨id', xt⟩ := fn.bound_l ix
      obtain ⟨jd, yt⟩ := fn.bound_l jy
      exact ⟨p, pair, (sep p).mpr ⟨(sq p).mpr ⟨i, id', j, jd, pair⟩,
        (read p).mpr ⟨i, id', j, jd, pair, x, xt, y, yt, ix, jy, xy⟩⟩⟩
  exact ⟨R,rx,fun p hp => ((sep p).mp hp).1,edge⟩

namespace Ra_agree_d
variable (ob : M.IsOrdinal b) (ly : Ja_value_d V b Y)
  (oa : M.IsOrdinal a) (lx : Ja_value_d U a X) (h : Ra_agree_d κ Y X)
include Z ob ly oa lx h

/-- 编号允许重复。同一个传递值域上的隶属矩阵唯一确定全部值。 -/
theoremₛ image_l {D T g} (coll : Ra_collect_d Y D) (dy : M.mem D Y)
    (gx : M.mem g X) (fn : Fn0_d D T g) (ran : Rd_fun_d .range g g g T)
    (tr : M.TransitiveSet T) : M.mem T Y ∧ M.mem g Y := by
  obtain_dep ⟨Q, qy, sq⟩ := ja_prod_l k (ja_value_closed_l K ob ly).1 dy dy
  obtain_dep ⟨R,rx,rq,edge⟩ := ja_image_edge_l Z oa lx (h.sub D dy) gx fn ran (h.sub Q qy) sq
  have ry := h.subset_l k (ja_value_closed_l K ob ly).1 (ja_value_closed_l K oa lx).1 qy rx rq
  have f := fn0_function_l k fn
  have graph : Wc_graph_d D R g := by
    refine ⟨f.1.1, fun i x ix => ⟨(fn.bound_l ix).1, fun j jd _ => ?_, fun y => ?_⟩⟩
    · exact (fn.2.1 j jd).imp fun _ hz => hz.2
    · constructor
      · intro yx
        obtain_dep ⟨j, jy⟩ := (ran y).mp (tr x (fn.bound_l ix).2 y yx)
        exact ⟨j, (fn.bound_l jy).1, (edge jy ix).mpr yx, jy⟩
      · balance via [edge]
  exact coll.collapse_l Z ob ly dy ry (wf_of_collapse_l Z fn graph) fn graph (fun y => (ran y).mp)

end Ra_agree_d

end YesMetaZFC.SetTheory.InnerModel
