import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeOrder
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeNegation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFiber
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeConjunction

/-! # 低级关系的规范最小见证
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R i x y a A n z t h D v α β m B L W G σ : M.Domain}
variable {τ θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ht : Ra_height_d θ X) (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
    (layer : Rg_level_d k ω c X θ n D σ)
include Z hw oa lx ht hs cl layer

/-- 在严格低一级或更低的关系上取规范最小值。选值时只需对
“存在更早的解”作一次否定，不用全体元素的单值生成参数。 -/
theoremₛ Rg_def_d.select_above_l (high : Rth_above_d k ω c X θ ω n)
    (old : Rs_def_d hs (n := 2) (fun v => Ra_cut_d A (v 0) (v 1)))
    (below : Rth_level_d k ω c X θ m G τ) (mn : M.mem m n)
    {l : Nat} {Φ : (Fin (l+1) → M.Domain) → Prop} (test : Rg_def_d hs G τ Φ) :
    ∃ Ψ, Rg_def_d hs D σ Ψ ∧ Rdf_select_d X Φ Ψ := by
  haveₛ⟨x,xx⟩ := hs.1.2.1
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  have tx : M.MemberSubset θ X := fun _ h => ((ht _).mp h).1
  have low : M.MemberSubset τ X := fun _ h => tx _ (below.unfold_l.2.1.sub_l ot _ h)
  haveₛ⟨β,L,ob,ord⟩ := ja_order_rep_l Z oa lx
  have wo := (ra_order_coherence_l K ob ord).2.1
  have cmp := rs_order_l Z oa lx hs old ob ord
  let earlier := fun v : Fin (l+1) → M.Domain => ∃ z, M.mem z X ∧ Rd_entry_d z (v 0) L ∧
    Φ (Fin.cases z (fun i => v i.succ))
  have before : Rg_def_d hs G τ earlier := by
    let skip : Fin (l+1) → Fin (l+2) := Fin.cases 0 fun i => i.succ.succ
    let pair : Fin 2 → Fin (l+2) := Fin.cases 0 (fun _ => 1)
    have ask := (cmp.reindex_l pair).guard_l (test.reindex_l skip)
    refine ask.exists_l.congr_l fun v _ =>
      exists_congr fun z => and_congr_right fun _ => and_congr Iff.rfl ?_
    exact iff_of_eq (congrArg Φ (funext (Fin.cases rfl fun _ => rfl)))
  have no := before.neg_above_l Z hw oa lx hs cl ot tx layer.theory high layer.wide below mn
  have yes := test.raise_l Z hw oa lx hs cl ot tx layer.theory high layer.wide below
    ((hw.members_areOrdinals k n layer.theory.unfold_l.1).transitive _ mn)
  refine ⟨_,yes.and_l Z hw oa lx ht hs cl layer no,?_⟩
  rintro v inside ⟨y,yx,hit⟩
  haveₛ⟨W,read⟩ := test.fiber_l Z hw oa lx hs low inside
  haveₛ⟨a,aw,least⟩ := wo.least W (fun _ h => ((read _).mp h).1) ⟨y,(read _).mpr ⟨yx,hit⟩⟩
  haveₛ⟨ax,ok⟩ := (read a).mp aw
  refine ⟨a,ax,ok,fun z zx => ⟨?_,?_⟩⟩
  · rintro ⟨good,first⟩
    rcases (least z ((read _).mpr ⟨zx,good⟩)).imp_left (Z.1.eq_of_same_members a z) with eq | lt
    · exact eq.symm
    exact (first ⟨a,ax,lt,ok⟩).elim
  rintro rfl
  refine ⟨ok,?_⟩
  rintro ⟨t,tx,ta,good⟩
  rcases (least t ((read _).mpr ⟨tx,good⟩)).imp_left (Z.1.eq_of_same_members _ t) with eq | lt
  · exact wo.linear.2.1.1 t tx (eq ▸ ta)
  exact wo.linear.2.1.1 t tx (wo.linear.2.1.2 t tx _ ax t tx ta lt)

end YesMetaZFC.SetTheory.InnerModel
