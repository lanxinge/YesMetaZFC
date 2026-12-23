import YesMetaZFC.SetTheory.Ord.TerminalComparison

/-! # 有限参数与末界的字典序最小元
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}
variable {o : M.Domain}
variable {ω P i a b δ V h D F u B Q U θ C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (od : M.IsOrdinal δ)
include Z hw od

theoremₛ Ot_lt_d.asymm_l (hp : Ot_pair_d k ω δ P a) (hq : Ot_pair_d k ω δ Q b)
    (lt : Ot_lt_d P a Q b) : ¬ Ot_lt_d Q b P a := by
  haveₛ⟨o,empty,_⟩ := hw.1.1
  haveₛ⟨θ,tag⟩ := oc_pair_exists_l I Z od od
  haveₛ⟨C,left,_⟩ := hp.code_l Z empty od hw tag
  haveₛ⟨D,right,_,sub⟩ := hq.code_l Z empty od hw tag
  have hit := (ot_compare_l Z empty od hp hq left right).mp lt
  exact fun rev => hit.asymm_l k (fun _ h => (oc_pair_types_l I Z tag).2.2.mem (sub _ h))
    ((ot_compare_l Z empty od hq hp right left).mp rev)

/-- 直接在有限码族中取最小元。排序发生在模型内部，适用于非标准长度的参数列。 -/
theoremₛ ot_least_l (ne : ∃ P a, Rd_entry_d P a F)
    (fam : ∀ P a, Rd_entry_d P a F → Ot_pair_d k ω δ P a) :
    ∃ P a, Rd_entry_d P a F ∧ ∀ Q b, Rd_entry_d Q b F →
      (P = Q ∧ a = b) ∨ Ot_lt_d P a Q b := by
  haveₛ⟨o,empty,_⟩ := hw.1.1
  haveₛ⟨θ,tag⟩ := oc_pair_exists_l I Z od od
  obtainₛ B,cut := ⟪C ∈ 𝒫(θ) | ∃ P a, rd_entry0_sat_l(P,a,F) ∧ Ot_word_d(o,P,a,C)⟫ using I
  have existsCode {P a} (pa : Rd_entry_d P a F) : ∃ C, M.mem C B ∧ Ot_word_d k o P a C := by
    haveₛ⟨C,word,_,sub⟩ := (fam _ _ pa).code_l Z empty od hw tag
    exact ⟨C,(cut _).mpr ⟨sub,P,a,pa,word⟩,word⟩
  haveₛ⟨P,a,pa⟩ := ne
  haveₛ⟨C,cb,_⟩ := existsCode pa
  have bound i (ib : M.mem i B) : Finite_d I ω i ∧ M.MemberSubset i θ := by
    haveₛ⟨sub,_,_,hit,key⟩ := (cut _).mp ib
    haveₛ⟨_,code,fin,_⟩ := (fam _ _ hit).code_l Z empty od hw tag
    exact ⟨code.unique_l Z key ▸ fin,sub⟩
  haveₛ⟨D,db,least⟩ := op_least_l Z I hw (oc_pair_types_l I Z tag).2.2 ⟨C,cb⟩ bound
  haveₛ⟨_,U,u,hit,left⟩ := (cut _).mp db
  refine ⟨U,u,hit,fun Q b qb => ?_⟩
  haveₛ⟨V,vb,right⟩ := existsCode qb
  rcases least V vb with rfl | lt
  · exact .inl (left.injective_l Z empty od (fam _ _ hit) (fam _ _ qb) right)
  exact .inr ((ot_compare_l Z empty od (fam _ _ hit) (fam _ _ qb) left right).mpr lt)

end YesMetaZFC.SetTheory
