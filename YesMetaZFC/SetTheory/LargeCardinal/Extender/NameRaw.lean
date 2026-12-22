import YesMetaZFC.SetTheory.LargeCardinal.Extender.NamePassive
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryInterpretation

/-! # 低名字解释原始被动载体

先解释整个取值集的像，保留谓词迹。再取一份 χ 的低名字，
用同一个名字参数截出目标的遗传大小初段。两个参数都由实际低层产生。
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


variable {U Q e' S' : M.Domain}

theoremₛ eg_raw_l (fin : Ra_fin_map_d k X A Y B j)
    (te : M.TransitiveSet E) (xe : M.mem χ E) (sel : ∀ x, M.mem x U ↔ Ra_hered_d χ E x)
    (cut : Ra_cut_d B U Q) (dst : Spred_d I e' U Q S') :
    ∃ P r : N.Domain, M.mem P.val V ∧ Ra_cut_d A C P.val ∧
      Eg_denote_d ω V j d χ C r.val χ ∧
      ∃ D G, Iq_read_d (N := smdl_structure_l I (R := S') dst.1.2.1) D G ((ρ.push P).push r)
        (fun p y => Eg_denote_d ω V j d χ C p.val y.val) := by
  obtain_dep ⟨P,pe⟩ := ra_cut_exists_l k B E
  obtain_dep ⟨a,T,big⟩ := spred_exists_l I Z ⟨χ,xe⟩ (fun x h => (pe.1 x h).1)
  obtain_dep ⟨z,zv,part,_,_,read⟩ := fillₛ eg_passive_l via []
  obtain_dep ⟨r,name,di⟩ := Spred_d.hereditary_interpret_l Z big
    (name := fun (p : N.Domain) y => Eg_denote_d ω V j d χ C p.val y) dst te pe cut xe sel read
  exact ⟨z,r,zv,part,name,di⟩

end YesMetaZFC.SetTheory.LargeCardinal
