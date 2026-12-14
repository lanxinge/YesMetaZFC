import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateRegion
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSpan
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverElementary

/-! # 固定有界关系谓词后的 Jensen 层映射

只反射层值这一条公式，同时得到所有较低层上的原像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ κ δ τ η i R P Q T E A j B X Y x f : M.Domain} {Φ : List Lr_formula}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
include hw

theoremₛ Dj_hull_map_d.fix_relation_l (h : Dj_hull_map_d k ω μ δ κ B j Φ) (id' : M.mem i δ) (rel : M.IsSetRelationOn I R i)
    (hi : ∃ x, Rd_entry_d x i j) (hr : ∃ y, Rd_entry_d y R j) :
    M.mem i κ ∧ Rd_entry_d R R j := by
  have m := h.toLr_map_d
  obtain_dep ⟨x,xi⟩ := hi
  have xk := (m.mem_l Z hw xi h.move).mpr id'
  have ik : M.mem i κ := m.unique_l (h.fixed x xk) xi ▸ xk
  obtain_dep ⟨y,yr⟩ := hr
  obtain_dep ⟨_,_,_,_,_,tr,src,dst,map,_⟩ := m.graph
  have eq := map.relation_preimage_l Z hw m.trans tr src dst (h.fixed i ik)
    (fun a ai => h.fixed a (h.limit.1.transitive i ik a ai)) yr rel
  exact ⟨ik,eq ▸ yr⟩

variable (read : (⟨3,ja_value_m .newest (.bound 1) (.bound 2),
    by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ) (rr : Rd_entry_d R R j)
include read rr

theoremₛ lr_predicate_map_l {a b} (m : Lr_map_d k ω B j Φ) (ab : Rd_entry_d a b j) (level : Ja_value_d R a X) :
    ∃ Y, Rd_entry_d X Y j ∧ Ja_value_d R b Y := by
  let N := rt_model_l B m.ne_l
  let r : N.Domain := ⟨R,m.src_l rr⟩
  let u : N.Domain := ⟨a,m.src_l ab⟩
  obtain_dep ⟨L,lev⟩ := ja_value_exists_l m.native r u
  have raw : Ja_value_d R a L.val := Ja_value_d.image_l (M := N) (N := M) Subtype.val
    (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l) (A := r) (a := u) (Y := L) lev
  obtain rfl := ja_value_unique_l K level raw
  obtain_dep ⟨Y,ly⟩ := m.value_l L.property
  let ρ : Env N 3 := ⟨Fin.cases r (Fin.cases u (fun _ => L)),fun _ => r⟩
  let σ : Env M 3 := ⟨Fin.cases R (Fin.cases b (fun _ => Y)),fun _ => R⟩
  have eq := m.sat_l Z hw read ρ σ (Fin.cases rr (Fin.cases ab (fun _ => ly)))
  exact ⟨Y,ly,(ja_value_sat_l σ .newest (.bound 1) (.bound 2)).mp
    (eq.mp ((ja_value_sat_l ρ .newest (.bound 1) (.bound 2)).mpr lev))⟩

include g in
theoremₛ Dj_lift_d.predicate_low_l (cr : Dj_core_d k ω R) (level : Ja_value_d R η X)
    (sq : M.IsCartesianProduct I Q κ κ) (missing : Dj_missing_d k ω κ Q A) :
    ∃ x, Dj_core_d k ω x ∧ (M.MemberSubset x κ ∨ M.MemberSubset x Q) ∧ ¬ M.mem x X := by
  obtain_dep ⟨Y,xy,lev⟩ := lr_predicate_map_l Z hw read rr g.toLr_map_d g.image level
  obtain_dep ⟨_,_,_,_,lim,_⟩ := g.slice
  have cy := cr.jensen_l Z hw lim.1 lev
  obtain_dep ⟨x,cx,loc,out⟩ := missing
  refine ⟨x,cx,loc,fun xx => ?_⟩
  have m := g.toLr_map_d
  obtain_dep ⟨z,xz⟩ := m.value_l (m.trans X (m.src_l xy) x xx)
  exact out (g.low_code_l Z hw g.above sq loc xz (cy.transitive_l Z ((m.mem_l Z hw xz xy).mp xx)))

end YesMetaZFC.SetTheory.InnerModel
