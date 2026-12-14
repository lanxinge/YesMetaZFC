import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShift
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MouseKey
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSubsetAgreement

/-! # 迭代保留临界点枚举，并给出原层大小的共尾集
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω D X U i a Y V : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

namespace Dj_iterate_d
variable (hw : M.IsOmega ω) (p : Dj_iterate_d k D X U i a Y V)
include hw p

/-- 同一根箭头既是共尾映射，又把每个传递容器的满射一起送到新层。 -/
theoremₛ enumerable_l (en : Ra_enumerable_d D X) :
    Ra_enumerable_d a Y ∧ ∃ f, Fn0_d X Y f ∧ Ra_cofinal_d Y f := by
  obtain_dep ⟨α, L, Q, G, D', U', d, S, si, hist, sj⟩ := p
  have h := (dj_history0_iff_l k).mp hist
  obtainₛ o, zero := ⟪∅[M]⟫
  have hi := si.predecessor_mem
  have ord := h.diagram.order.ordinal
  have ho := ord.empty_mem_of_nonempty k ⟨i, hi⟩ zero
  obtain_dep ⟨c, R, so⟩ := h.root_at_l ⟨i, hi⟩ zero
  obtain_dep ⟨f, of'⟩ := h.map_l ho hi ((ord.compare_eq_l Z.1 ho hi).imp_right
    fun t => t.resolve_right (zero i))
  have cof := h.cofinal_l Z hw of' so sj
  have fn := h.arrow_function_l of' so sj
  have da := h.critical o i f D a of' so.1 sj.1
  refine ⟨?_, f, fn0_of_function_l k fn, cof⟩
  intro y hy
  obtain_dep ⟨x, z, xz, yz⟩ := cof y hy
  obtain_dep ⟨T, g, tx, tr, xt, gx, fg, onto⟩ := en x (fn.input_mem_of_pairMember xz)
  obtain_dep ⟨B, by', tb⟩ := fn.2.2 T tx
  obtain_dep ⟨r, ry, gr⟩ := fn.2.2 g gx
  have bt := h.trans_image_l Z so sj of' tb tr
  have fr := (h.fn_image_l Z of' so sj da tb gr).mp fg
  refine ⟨B, r, by', bt, bt z ((h.mem_iff_l of' xz tb).mp xt) y yz, ry, fr, ?_⟩
  let ρ (v w : M.Domain) : Env M 2 := ⟨Fin.cases v (fun _ => w), fun _ => v⟩
  let φ := rd_graph_m .range (.bound 0 : Term 2) (.bound 0) (.bound 0) (.bound 1)
  have read u v : Formula.satisfies (ρ u v) φ ↔ Rd_fun_d .range u u u v := rd_graph_sat_l k ..
  have ran : Rd_fun_d .range g g g T := fun t => ⟨onto t, fun ⟨_, it⟩ => (fg.bound_l it).2⟩
  have abs := h.delta_l Z of' so sj (p := φ) (rd_graph_delta_l ..)
    (by balance [rd_graph_closed_l, Eq.refl]) (ρ g T) (ρ r B)
    (Fin.cases gr (fun _ => tb))
  have out := (read r B).mp (abs.mp ((read g T).mpr ran))
  exact fun t => (out t).mp

end Dj_iterate_d

end YesMetaZFC.SetTheory.InnerModel
