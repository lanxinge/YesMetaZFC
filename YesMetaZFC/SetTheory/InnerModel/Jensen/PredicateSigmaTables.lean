import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaFibers
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateUniformTruth

/-! # 正次数商的有界变参数理论
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R f g i y a b δ A V n z t h D u v α β : M.Domain}
variable {E B Q T y' i' σ θ K C : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl
variable {kind : Ru_kind M} (prior : Rk_prev_d k ω c X θ E kind)
include prior

/-- 在本级条目真值中代入两张同级可定义图。 -/
theoremₛ Rk_prev_d.table_query_l (af : Ru_graph_d k ω c X kind f) (ag : Ru_graph_d k ω c X kind g) :
    Ru_def_d hs kind (n := 2) (fun v => ∃ i, M.mem i X ∧ ∃ y, M.mem y X ∧
      (Rd_entry_d (v 1) i f ∧ Rd_entry_d (v 1) y g) ∧ Rk_line_d k ω c X kind i y (v 0)) := by
  have rules := prior.ready.rules_l Z hw oa lx hs cl
  have a := rules.rename (prior.ready.entry_l Z hw oa lx hs cl af) (Fin.cases (3 : Fin 4) (fun _ => 1))
  have b := rules.rename (prior.ready.entry_l Z hw oa lx hs cl ag) (Fin.cases (3 : Fin 4) (fun _ => 0))
  have row := rules.rename (prior.line_l Z hw oa lx hs cl) (Fin.cases (2 : Fin 4) (Fin.cases 1 (fun _ => 0)))
  exact rules.ex (rules.ex (rules.conj (rules.conj a b) row))

/-- 只要实参界落在给定的低界 δ 以内，所有变参数理论由同一张内部函数图读出。
两个代表自身不必是源层成员。 -/
theoremₛ Rk_prev_d.table_family_l (ot : M.IsOrdinal θ) (lev : Rth_level_d k ω c X θ n E σ)
    (lb : M.IsLimitOrdinal β) (ly : Ja_value_d C β V) (ht : Ra_height_d σ V)
    (sub : M.MemberSubset V X) (dv : M.mem D V) (ds : M.mem δ σ)
    (af : Ru_graph_d k ω c X kind f) (ag : Ru_graph_d k ω c X kind g)
    (ff : Fn0_d D X f) (fg : Fn0_d D X g) :
    ∃ h, M.mem h X ∧ Fn0_d D X h ∧ ∀ u i y t,
      Rd_entry_d u i f → Rd_entry_d u y g → Rd_entry_d u t h → (M.mem i δ ∨ i = δ) →
        Rth_at_d E i y t := by
  haveₛ⟨a,ab,T,lt,dt⟩ := (ja_limit_l K lb ly δ).mp ((ht _).mp ds).1
  have tv := ja_value_mem_l K ab lt ly
  let Φ := fun z u => ∃ i, M.mem i X ∧ ∃ y, M.mem y X ∧
    (Rd_entry_d u i f ∧ Rd_entry_d u y g) ∧ Rk_line_d k ω c X kind i y z
  haveₛ⟨h,hx,fh,part⟩ := prior.fibers_l Z hw oa lx hs cl ot lev lb ly ht sub tv dv (Φ := Φ)
    (prior.table_query_l Z hw oa lx hs cl af ag)
  refine ⟨h,hx,fh,fun u i y t ui uy ut bound => ?_⟩
  have os := lev.unfold_l.2.1.ordinal_l ot
  have ins : M.mem i σ := bound.elim (os.transitive _ ds i) (fun e => e.symm ▸ ds)
  have cap : M.MemberSubset i δ := bound.elim ((os.mem ds).transitive i) (fun e => e ▸ fun _ h => h)
  haveₛ⟨Q,_,hit⟩ := lev.unfold_l.2.1.2 _ ins _ (fg.bound_l uy).2
  have tab := ((lev.entry_l Z hw ot).mp hit).2.2.2
  have low := tab.bounded_l Z hw (ja_value_closed_l K (lb.1.mem ab) lt).1
    (ja_nat_subset_l Z hw lt dt) (fun _ h => ja_value_trans_l K lt _ dt _ (cap _ h))
  have eq : t = Q := by
    refine Z.1.eq_of_same_members t Q fun z => (((part u t).mp ut).2 z).trans ?_
    constructor
    · rintro ⟨_,i',_,y',_,⟨ui',uy'⟩,test⟩
      obtain rfl := (fn0_function_l k ff).1.2 _ _ _ ui ui'
      obtain rfl := (fn0_function_l k fg).1.2 _ _ _ uy uy'
      exact (prior.row.read_l hit).mpr test
    intro zq
    exact ⟨low _ zq,i,(ff.bound_l ui).2,y,(fg.bound_l uy).2,⟨ui,uy⟩,(prior.row.read_l hit).mp zq⟩
  exact eq.symm ▸ hit

end YesMetaZFC.SetTheory.InnerModel
