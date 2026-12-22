import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameCertificate
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative

/-! # 低名字域的实际一阶公式

参数按 ω、低层、临界点、取值集排列。量词只在给定的带谓词结构中运行，
不把它的序数高度加进参数表。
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
    (ob : M.IsOrdinal β) (lv : InnerModel.Ja_value_d A β V) (dv : M.mem d V)
include hw ht cw tw lc ob lv dv

theoremₛ eg_domain_formula_l :
    ∃ φ : UnarySchema 4, ∀ p : N.Domain, φ.denote ρ p ↔ Eg_word_d ω V d χ C p.val := by
  let body : Formula 1 7 := eg_word_at_m (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    (.bound 2) (.bound 1) .newest
  have closed : body.FreeClosed := by simp -implicitDefEqProofs [body]
  let φ : UnarySchema 4 := {
    code := closedₛ[pr_base_closed_l body closed] .existsE (.existsE (pr_base_m body)) }
  refine ⟨φ,fun p => ?_⟩
  have test (i q : N.Domain) :
      Formula.satisfies (((ρ.push p).push i).push q) (pr_base_m body) ↔
        Eg_word_at_d ω V d C p.val i.val q.val := by
    apply (pr_base_sat_l I k hs tw _ body (eg_word_at_delta_l ..)).trans
    exact eg_word_at_sat_l k ..
  apply Iff.trans _ (eg_word_iff_l Z hw ht cw lc ob lv dv).symm
  simp only [φ,schema_read,Formula.satisfies_exists_iff,test]
  exact ⟨fun ⟨i,q,h⟩ => ⟨i.val,q.val,i.property,q.property,h⟩,
    fun ⟨i,q,iw,qw,h⟩ => ⟨⟨i,iw⟩,⟨q,qw⟩,h⟩⟩


variable (cv : M.mem C V) (src : Eg_source_d ω d X) (emb : Ra_delta_map_d k X Y j)
    (crit : Wd_crit_d I X j d d') (vx : M.MemberSubset V X) (cd : M.MemberSubset χ d')
    (trace : Eg_trace_d ω d L X j F) (cl : M.MemberSubset χ L) (piece : Eg_piece_d ω χ F V R)
include cv src emb crit vx cd trace cl piece

/-- 公式先读一个对角谓词位，再在真正的隶属语言内核验证书。 -/
theoremₛ eg_compare_formula_l (o : Bool) :
    ∃ φ : BinarySchema 4, ∀ (p t : N.Domain) (x y : M.Domain),
      Eg_denote_d ω V j d χ C p.val x → Eg_denote_d ω V j d χ C t.val y →
        (φ.denote ρ p t ↔ if o then x = y else M.mem x y) := by
  let body : Formula 1 16 := eg_match_m o (.bound 12) (.bound 13) (.bound 14) (.bound 15)
    (.bound 11) (.bound 10) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9)
  have closed : body.FreeClosed := by simp -implicitDefEqProofs [body]
  let test : Formula 1 16 := .conj (.mem .newest .newest) (pr_base_m body)
  have ct : test.FreeClosed := ⟨⟨rfl,rfl⟩,pr_base_closed_l _ closed⟩
  let φ : BinarySchema 4 := { code := closedₛ[(rt_exists_closed_l (d := 6) (n := 10) test).mpr ct] rt_exists_m 10 test }
  refine ⟨φ,fun p t x y left right => ?_⟩
  apply Iff.trans _ (left.match_iff_l Z hw ht cw lc (ρ.bound 0).property (ρ.bound 1).property tw
    ob lv dv cv src emb crit vx cd trace cl piece o right).symm
  simp only [φ,schema_read,rt_exists_sat_l]
  apply exists_congr
  intro v
  let η := rt_push_d ((ρ.push p).push t) 10 v
  refine (Formula.satisfies_conj_iff η _ _).trans (and_congr ?_ ?_)
  · exact (Formula.satisfies_mem_iff η .newest .newest).trans
      (spred_read_l I k hs (v 0).val (v 0).val).1
  · apply (pr_base_sat_l I k hs tw η body (eg_match_delta_l ..)).trans
    exact eg_match_sat_l o k ..

end YesMetaZFC.SetTheory.LargeCardinal
