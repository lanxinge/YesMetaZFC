import YesMetaZFC.SetTheory.LargeCardinal.Extender.NamePredicateFormula
import YesMetaZFC.Model.SetTheory.Internal.QuotientRestriction

/-! # 低名字上的被动序列谓词

只带上原被动谓词在取值集 C 上的迹。以这个迹为询问实参，
就能判定目标的对角标记。普通隶属边仍由两个名字的原子比较给出。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {A W R e S χ β X Y j L F E B d' : M.Domain}
variable (hs : Spred_d I e W R S)
local_alias "N" => smdl_structure_l I (R := S) hs.1.2.1
variable (ρ : Env N 4)
local_alias "ω" => (ρ.bound 0).val
local_alias "V" => (ρ.bound 1).val
local_alias "d" => (ρ.bound 2).val
local_alias "C" => (ρ.bound 3).val
variable (hw : M.IsOmega ω) (ht : Ra_height_d χ W) (cw : Rd_closed_d W)
    (tw : M.TransitiveSet W) (lc : M.IsLimitOrdinal χ)
    (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V)

variable (agree : Ra_agree_d d V X) (cv : M.mem C V)
    (src : Eg_source_d ω d X) (emb : Ra_delta_map_d k X Y j) (crit : Wd_crit_d I X j d d')
    (ty : M.TransitiveSet Y) (span : Eg_hull_d ω X j d L Y) (ce : Rd_entry_d C E j)
    (cd : M.MemberSubset χ d') (ol : M.IsOrdinal L) (cl : M.MemberSubset χ L)
    (bound : Eg_bound_d ω X j d L χ) (trace : Eg_trace_d ω d L X j F)
    (piece : Eg_piece_d ω χ F V R)
include hw ht cw tw lc ob lv agree cv src emb crit ty span ce cd ol cl bound trace piece


variable {Q e' S' : M.Domain}

theoremₛ eg_passive_l (fin : Ra_fin_map_d k X A Y B j) (cut : Ra_cut_d B E Q)
    (dst : Spred_d I e' E Q S') :
    ∃ P : N.Domain, M.mem P.val V ∧ Ra_cut_d A C P.val ∧
      ∃ D G, Iq_read_d (N := smdl_structure_l I (R := S') dst.1.2.1) D G (ρ.push P)
        (fun p y => Eg_denote_d ω V j d χ C p.val y.val) := by
  obtain_dep ⟨P,part⟩ := ra_cut_exists_l k A C
  have pv := (ja_value_closed_l K ob lv).2 C cv P part
  let z : N.Domain := ⟨P,tw _ (ρ.bound 1).property _ pv⟩
  obtain_dep ⟨Q',_,pq⟩ := emb.inject.1.2.2 P (agree.sub _ pv)
  obtain rfl := ra_cut_unique_l Z.1 cut (fin.cut ce pq part)
  let ne : Nonempty {x // M.mem x E} := (smdl_structure_l I (R := S') dst.1.2.1).nonempty
  obtain_dep ⟨D,G,read⟩ := eg_interpretation_l Z hs ρ hw ht cw tw lc ob lv agree cv src emb crit ty
    span ce cd ol cl bound trace piece ne
  obtain_dep ⟨H,eq⟩ := fillₛ eg_compare_formula_l via [agree.index, agree.sub, true]
  obtain_dep ⟨J,ask⟩ := eg_request_formula_l Z hs ρ hw tw ob lv agree.index cv agree.sub emb trace cl piece
  let D' : UnarySchema 5 := {
    code := closedₛ pred_m D (fun i => .bound i.succ.succ) .newest }
  let v : Fin 4 → Term 7 := fun i => .bound i.succ.succ.succ
  have hv (i) : (v i).freeSupport = [] := rfl
  let G' : BinarySchema 5 := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed,hv]]
      .disj (binary_pred_m G v (.bound 1) .newest)
        (.conj (binary_pred_m H v (.bound 1) .newest) (binary_pred_m J v (.bound 1) (.bound 2))) }
  refine ⟨z,pv,part,D',G',fun p => ?_,read.onto,?_⟩
  · apply Iff.trans _ (read.domain p)
    exact readₛ pred_sat_l ..
  · intro p t x y px ty'
    have law : G'.denote (ρ.push z) p t ↔ G.denote ρ p t ∨ H.denote ρ p t ∧ J.denote ρ p z := by
      simp only [G',schema_read,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,binary_pred_sat_l]
      rfl
    have same : H.denote ρ p t ↔ x.val = y.val := eq p t x.val y.val px ty'
    have mark := ask p z x.val Q px pv pq
    exact law.trans ((or_congr (read.edge px ty') (and_congr same mark)).trans
      ((dst.2.2 x.val y.val).trans ((and_iff_right x.property).trans (and_iff_right y.property))).symm)

end YesMetaZFC.SetTheory.LargeCardinal
