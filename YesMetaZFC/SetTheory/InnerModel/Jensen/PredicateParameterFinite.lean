import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterAdjoin

/-! # 低有限参数的整表代入
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R S g P a δ A V n z h D q p α η B Q T : M.Domain}
variable {U W ξ ρ θ K : M.Domain}

variable (e : Extensional M) in
/-- h 存放此前各级的常量，P 是本级的有限序数参数。 -/
set_predicate Rp_data_d / rp_data_m (D ξ P h) in M using e :=
  ⟪∃ p T, kpair0_sat_l(p,P,h) ∧ Rth_at_d(D,ξ,p,T)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (wx : M.mem ω X)
    (lev : Rth_level_d k ω c X θ n D ρ)
include Z hw oa lx ht hs wx lev

theoremₛ Rp_data_d.insert_l (data : Rp_data_d D ξ P h)
    (dx : M.mem δ ξ) (ins : Rp_insert_d Q P δ) : Rp_data_d D ξ Q h := by
  have ot := (ht.nonempty_limit_l Z oa lx wx).1
  have tr := ja_value_trans_l K lx
  have cl := (ja_value_closed_l K oa lx).1
  obtain ⟨p,T,key,hit⟩ := data
  haveₛ⟨it,px,_⟩ := (lev.entry_l Z hw ot).mp hit
  have δx := tr _ ((ht _).mp it).1 _ dx
  obtain ⟨px',hx⟩ := key.mem_l M tr px
  haveₛ⟨U,ux,iu⟩ := rd_insert_closed_l k cl px' δx
  have eq := Z.1.eq_of_same_members U Q fun z => (iu z).trans (rp_insert_l.mp ins z).symm
  haveₛ⟨q,qx,pair⟩ := cl.pair_l k (show M.mem Q X from eq ▸ ux) hx
  haveₛ⟨_,_,line⟩ := lev.adjoin_l Z hw oa lx ht hs wx hit dx qx (rp_add_l.mpr ⟨_,_,_,pair,key,ins⟩)
  exact ⟨q,_,pair,line⟩

/-- 在背景模型的有限集合上归纳，一次只插入一个 ξ 以下的实参。
断言在模型内用理论行 D 表示，因而不要求外部标准有限性。 -/
theoremₛ Rp_data_d.finite_l (data : Rp_data_d D ξ P h)
    (fin : Finite_d I ω W) (sub : M.MemberSubset W ξ)
    (join : ∀ z, M.mem z Q ↔ M.mem z P ∨ M.mem z W) : Rp_data_d D ξ Q h := by
  let φ : UnarySchema 4 := {
    code := closedₛ set! (W D ξ P h)
      ⟪(W ⊆ ξ) → ∃ Q, (∀ z, z ∈ Q ↔ z ∈ P ∨ z ∈ W) ∧ ⌜rp_data_m⌝ₚ(D,ξ,Q,h)⟫ }
  let η := envₛ[D,ξ,P,h]
  have sat S : φ.denote η S ↔ (M.MemberSubset S ξ →
      ∃ U, (∀ z, M.mem z U ↔ M.mem z P ∨ M.mem z S) ∧ Rp_data_d D ξ U h) := by
    simp only [φ,schema_read,Formula.satisfies_imp_iff,Formula.satisfies_subset_iff,Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_disj_iff,Formula.satisfies_mem_iff,rp_data_sat_l Z.1]
    rfl
  have all : ∀ S, Finite_d I ω S → φ.denote η S := by
    refine ZF.finite_ind_l I Z hw φ η ?_ ?_
    · intro e empty
      exact (sat _).mpr fun _ =>
        ⟨P,fun z => ⟨Or.inl,fun g => g.elim id fun h => (empty _ h).elim⟩,data⟩
    intro S a V _ ih add
    refine (sat V).mpr fun vx => ?_
    haveₛ⟨U,union,old⟩ := (sat S).mp ih fun z h => vx z ((add _).mpr (.inl h))
    obtainₛ T,ins := ⟪U ∪ {a}⟫
    have low := vx a ((add a).mpr (.inr rfl))
    refine ⟨T,fun z => ?_,old.insert_l Z hw oa lx ht hs wx lev low (rp_insert_l.mpr ins)⟩
    rw [ins,union,add,or_assoc]
  haveₛ⟨U,union,more⟩ := (sat W).mp (all W fin) sub
  exact Z.1.eq_of_same_members U Q (fun z => (union z).trans (join z).symm) ▸ more

end YesMetaZFC.SetTheory.InnerModel
