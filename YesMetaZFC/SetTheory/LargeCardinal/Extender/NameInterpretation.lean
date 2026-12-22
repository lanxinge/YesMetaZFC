import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameFormula
import YesMetaZFC.Model.SetTheory.Internal.QuotientInterpretation

/-! # 通过低名字解释临界点像处的集合结构

同一份低片段提供量词域和隶属图。每条公式的译文仅量化压扁层中的对象。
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
    (piece : Eg_piece_d ω χ F V R) (ne : Nonempty {y // M.mem y E})
include hw ht cw tw lc ob lv agree cv src emb crit ty span ce cd ol cl bound trace piece

theoremₛ eg_interpretation_l :
    ∃ D G, Iq_read_d (N := rt_model_l E ne) D G ρ
      (fun p y => Eg_denote_d ω V j d χ C p.val y.val) := by
  obtain_dep ⟨D,dom⟩ := eg_domain_formula_l Z hs ρ hw ht cw tw lc ob lv agree.index
  obtain_dep ⟨G,edge⟩ := eg_compare_formula_l Z hs ρ hw ht cw tw lc ob lv agree.index cv
    src emb crit agree.sub cd trace cl piece false
  refine ⟨D,G,fun p => (dom p).trans ?_,?_,?_⟩
  · constructor
    · rintro ⟨n,q,f,tag,name⟩
      obtain_dep ⟨y,ye,val,_⟩ := name.value_l Z hw src emb crit.image agree.sub cd ce
      exact ⟨⟨y,ye⟩,n,q,f,tag,name,val⟩
    · balance via []
  · intro y
    obtain_dep ⟨n,q,f,name,val⟩ :=
      (span.names_iff_l Z hw src emb crit ty cd ol bound ob lv agree cv ce y.val).mp y.property
    obtain_dep ⟨p,tag⟩ := pc_triple_exists_l k n q f
    have pw := Eg_word_d.mem_l Z hw ht cw lc (tw _ (ρ.bound 1).property)
      (show Eg_word_d ω V d χ C p from ⟨n,q,f,tag,name⟩)
    exact ⟨⟨p,pw⟩,n,q,f,tag,name,val⟩
  · exact fun p t x y hx hy => edge p t x.val y.val hx hy

/-- 对每个普通一阶式，给出压扁结构上的实际公式和逐赋值的真值等价。 -/
theoremₛ eg_truth_formula_l {n} (p : Formula 1 n) (cp : p.FreeClosed) :
    ∃ q : Formula 1 (4+n), q.FreeClosed ∧
      ∀ (x : Fin n → N.Domain) (η : Env (rt_model_l E ne) n),
        (∀ i, Eg_denote_d ω V j d χ C (x i).val (η.bound i).val) →
        (Formula.satisfies (rt_push_d ρ n x) q ↔ Formula.satisfies η p) := by
  obtain_dep ⟨_,_,read⟩ := eg_interpretation_l Z hs ρ hw ht cw tw lc ob lv agree cv src emb crit ty
    span ce cd ol cl bound trace piece ne
  exact read.truth_l p cp

end YesMetaZFC.SetTheory.LargeCardinal
