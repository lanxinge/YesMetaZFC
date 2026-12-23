import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChangeTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelativeImage

/-! # 变化点的前层理论与编号界
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y j γ g P i x r A V n h u α η χ m s T U ρ σ : M.Domain}
variable {K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (fin : Ra_fin_map_d k X A Y P j) (co : Ra_cofinal_d Y j)
    (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (lim : M.IsLimitOrdinal γ) (ly : Ja_value_d P γ Y)
    (eg : M.mem η γ) (fresh : Ra_change_d P η V)
include Z fin co oa lx lim ly eg fresh

/-- 对任意闭句，将全部量词限制到变化点的前一层，再连同变化点拉回。
不同闭句的原像可以不同。 -/
theoremₛ Ra_fin_map_d.change_sentence_l (n : Nonempty {x // M.mem x V})
    (φ : Formula 1 0) (cl : φ.FreeClosed) (ρ : Env (rt_model_l V n) 0)
    (h : Formula.satisfies ρ φ) :
    ∃ i U, M.mem i α ∧ Ra_change_d A i U ∧
      ∀ m, ∀ σ : Env (rt_model_l U m) 0, Formula.satisfies σ φ := by
  haveₛ⟨lv,W,p,step,pp,pw,out⟩ := fresh
  let r (U i p Q : M.Domain) : Env M 4 := ⟨Fin.cases U (Fin.cases i (Fin.cases p (fun _ => Q))),fun _ => j⟩
  let ψ := lr_rel_m φ (.bound 0 : Term 4) Fin.elim0
  have test R : Formula.satisfies (r V η p R) ψ :=
    (sc_relative_sat_l (ja_value_trans_l K lv) n φ cl ρ (r V η p R)
      (.bound 0) Fin.elim0 rfl (fun i => i.elim0)).mpr h
  haveₛ⟨i,U,D,q,Q,ia,lu,next,qa,qd,qu,_,read⟩ := fin.change_l Z co oa lx lim ly eg lv step pp pw out ψ
    (lr_rel_delta_l ..) (lr_rel_closed_l φ cl _ _ rfl (fun i => i.elim0)) (fun R _ => test R)
  exact ⟨i,U,ia,⟨lu,D,q,next,qa,qd,qu⟩,fun m σ => (sc_relative_sat_l (ja_value_trans_l K lu) m
    φ cl σ (r U i q Q) (.bound 0) Fin.elim0 rfl (fun i => i.elim0)).mp read⟩

/-- 若前层有一条公理不成立，在源中能指出同样违反该理论的实际变化点。 -/
theoremₛ Ra_fin_map_d.change_models_l (n : Nonempty {x // M.mem x V}) (T : Theory) :
    (rt_model_l V n).Models T ∨
      ∃ i U, M.mem i α ∧ Ra_change_d A i U ∧ ∀ m, ¬ (rt_model_l U m).Models T := by
  by_cases bad : ∃ i U, M.mem i α ∧ Ra_change_d A i U ∧ ∀ m, ¬ (rt_model_l U m).Models T
  · exact .inr bad
  refine .inl ⟨rt_model_ext_l Z.1 (ja_value_trans_l K fresh.1) n,fun s hs =>
    (Structure.satisfiesSentence_iff _ s).mpr fun g => ?_⟩
  apply Classical.byContradiction
  intro fail
  haveₛ⟨i,U,ia,mark,neg⟩ := fin.change_sentence_l Z co oa lx lim ly eg fresh n
    (.neg s.formula) s.freeClosed ⟨Fin.elim0,g⟩ ((Formula.satisfies_neg_iff ..).mpr fail)
  refine bad ⟨i,U,ia,mark,fun m model => ?_⟩
  exact m.elim fun u => (Formula.satisfies_neg_iff ..).mp (neg m ⟨Fin.elim0,fun _ => u⟩)
    ((Structure.satisfiesSentence_iff _ s).mp (model.2 s hs) _)

/-- 在行号以下没有统一编号界也有有界见证，故能回到实际的源层。 -/
theoremₛ Ra_fin_map_d.change_size_l :
    (∃ χ, M.mem χ η ∧ Ra_local_size_d χ η V) ∨
      ∃ i U, M.mem i α ∧ Ra_change_d A i U ∧ ¬ ∃ χ, M.mem χ i ∧ Ra_local_size_d χ i U := by
  by_cases small : ∃ χ, M.mem χ η ∧ Ra_local_size_d χ η V
  · exact .inl small
  haveₛ⟨lv,W,p,step,pp,pw,out⟩ := fresh
  let φ : Formula 1 4 := .neg (Formula.existsMem (.bound 1)
    (ra_local_size_m (.bound 0) (.bound 2) (.bound 1)))
  have read U i p R : Formula.satisfies
      (⟨Fin.cases U (Fin.cases i (Fin.cases p (fun _ => R))),fun _ => j⟩ : Env M 4) φ ↔
      ¬ ∃ χ, M.mem χ i ∧ Ra_local_size_d χ i U := by
    simp only [φ,Formula.satisfies_neg_iff,Formula.satisfies_existsMem_iff,ra_local_size_sat_l Z.1]
    rfl
  haveₛ⟨i,U,D,q,Q,ia,lu,next,qa,qd,qu,_,h⟩ := fin.change_l Z co oa lx lim ly eg lv step pp pw out φ
    (.neg (.existsMem _ (ra_local_size_delta_l ..))) (by closedₛ) (fun R _ => (read _ _ _ R).mpr small)
  exact .inr ⟨i,U,ia,⟨lu,D,q,next,qa,qd,qu⟩,(read _ _ _ Q).mp h⟩

end YesMetaZFC.SetTheory.InnerModel
