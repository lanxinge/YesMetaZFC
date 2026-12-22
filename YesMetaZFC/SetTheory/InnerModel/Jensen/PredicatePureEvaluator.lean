import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureMatrix

/-! # 把逐行核验编入同一列

矩阵只有一个地方使用解释谓词，即原程序的二元关系原子。按结构码的约定，
它是普通隶属，或两实参相等且该点带标记。所有其余检查都在有界纯语言中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ rth_eval_query_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (cl : Rd_closed_d X)
    (wx : M.MemberSubset ω X) (hs : Spred_d I c X A R) :
    ∃ t, M.mem t X ∧ Rth_query_d k ω c X t (Rth_eval_d k X R) := by
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let slot (i : Fin 12) : Term 14 := .bound ⟨i.val,by omega⟩
  let a := rth_head_m (.bound 12) (.bound 13) slot
  let b := rth_rel_m slot
  let f := rth_rest_m (.bound 13) slot
  let e := Formula.extensionalEq (slot 7) (slot 8)
  let rel : Formula 1 14 := .disj (pr_mem_m (slot 7) (slot 8))
    (.conj (pr_base_m e) (.mem (slot 7) (slot 7)))
  let ψ : Formula 1 14 := .conj (pr_base_m a) (.disj (.conj (pr_base_m b) rel) (pr_base_m f))
  have da : a.IsDelta0 := rth_head_delta_l ..
  have db : b.IsDelta0 := rth_rel_delta_l ..
  have df : f.IsDelta0 := rth_rest_delta_l ..
  have de : e.IsDelta0 := .atom ..
  have ca : a.FreeClosed := by balance [rth_head_m_freeClosed, Eq.refl]
  have cb : b.FreeClosed := by balance [rth_rel_m_freeClosed, Eq.refl]
  have cf : f.FreeClosed := by balance [rth_rest_m_freeClosed, Eq.refl]
  have ce : e.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  have cr : rel.FreeClosed := ⟨pr_mem_closed_l _ _ rfl rfl,pr_base_closed_l _ ce,rfl,rfl⟩
  have hψ : Pr_delta_d ψ := .conj (.pure da) (.disj
    (.conj (.pure db) (.disj (.member ..) (.conj (.pure de) (.predicate _)))) (.pure df))
  have cψ : ψ.FreeClosed := ⟨pr_base_closed_l _ ca,⟨pr_base_closed_l _ cb,cr⟩,pr_base_closed_l _ cf⟩
  refine rth_query_l Z hw tr cl wx hs (φ := rt_exists_m 12 ψ)
    ((Pr_sigma1_d.bounded hψ).rt_exists_l (n := 12)) ((rt_exists_closed_l _).mpr cψ) ?_
  intro ρ
  have row (v : Fin 12 → N.Domain) :
      Formula.satisfies (rt_push_d ρ 12 v) ψ ↔
      Rth_head_d (ρ.bound 0).val (ρ.bound 1).val (fun i => (v i).val) ∧
        ((Rth_rel_d k (fun i => (v i).val) ∧ Rd_entry_d (v 7).val (v 8).val R) ∨
          Rth_rest_d k (ρ.bound 1).val (fun i => (v i).val)) := by
    let σ := rt_push_d ρ 12 v
    have eq i : (slot i).eval σ = v i := rt_push_new_l ρ v i
    have raw : Formula.satisfies σ rel ↔ Rd_entry_d (v 7).val (v 8).val R := by
      simp only [rel,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,pr_mem_sat_l I k hs,
        pr_base_sat_l I k hs tr _ _ de,e,Formula.satisfies_extensionalEq_iff_eq Z.1,pr_eval_l,
        Formula.satisfies_mem_iff,eq]
      change M.mem (v 7).val (v 8).val ∨ (v 7).val = (v 8).val ∧
        M.PairMember I (v 7).val (v 7).val R ↔ M.PairMember I (v 7).val (v 8).val R
      rw [(spred_read_l I k hs (v 7).val (v 8).val).1,hs.2.2,and_iff_right (v 7).property,and_iff_right (v 8).property]
    change Formula.satisfies σ ψ ↔ _
    simp only [ψ,Formula.satisfies_conj_iff,Formula.satisfies_disj_iff,raw,
      pr_base_sat_l I k hs tr _ _ da,pr_base_sat_l I k hs tr _ _ db,pr_base_sat_l I k hs tr _ _ df,
      a,b,f,rth_head_sat_l Z.1,rth_rel_sat_l k,rth_rest_sat_l k,pr_eval_l,eq]
    rfl
  rw [rt_exists_sat_l]
  exact ⟨fun ⟨v,h⟩ => ⟨_,fun j => (v j).property,(row v).mp h⟩,
    fun ⟨v,h,p⟩ => ⟨fun j => ⟨v j,h j⟩,(row _).mpr p⟩⟩

end YesMetaZFC.SetTheory.InnerModel
