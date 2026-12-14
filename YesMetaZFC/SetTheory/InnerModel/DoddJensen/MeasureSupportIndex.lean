import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRetarget
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureSupportRelation

/-! # 临界点以下序数的有界有限支撑表示
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Dj_index_label_d / dj_index_label_m (ω κ X K j b f ξ n P F s F') in M using Z, Z.1, (kp_pair_l (ZF.modelsKP Z)) :=
  ⟪n ∈ ω ∧ P ∈ X ∧ F ∈ X ∧ Formula.satisfies_isFunctionSpace_iff(P,n,κ) ∧ Fn0_d(P,κ,F) ∧
    Dj_seeds_d(K,j,b,n,s) ∧ Rd_entry_d(F,F',f) ∧ Rd_entry_d(s,ξ,F')⟫

namespace Dj_history_d
variable {ω κ X U α L Q G K V o c R j b Y W d S f : M.Domain}
  (h : Dj_history_d k κ X U α L Q G K V)
  (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x o)
  (so : Dj_at_d Q K V o κ X U c R) (sj : Dj_at_d Q K V j b Y W d S)
  (oj : It_map_d G o j f)
include h hw zero so sj oj

theoremₛ index_label_l {ξ} (xb : M.mem ξ b) :
    ∃ n P F s F', Dj_index_label_d Z ω κ X K j b f ξ n P F s F' := by
  have fn := h.arrow_function_l oj so sj
  have st := (h.stages o κ X U c R so).1
  have dst := (h.stages j b Y W d S sj).1
  obtain_dep ⟨a, oa, lx⟩ := st.level
  obtain_dep ⟨_, _, ly⟩ := dst.level
  obtain_dep ⟨_, n, hn, P, px, g, gx, s, g', _, sp, fg, ss, gg, sx⟩ :=
    h.supported_l Z hw zero sj oj (ja_value_trans_l (ZF.models_kpi_l Z) ly b dst.index ξ xb)
  obtain_dep ⟨F, fx, ff, agree⟩ := ja_retarget_l Z oa lx px st.index st.limit_l.2.1 gx fg
  obtain_dep ⟨F', _, FF⟩ := fn.2.2 F fx
  obtain_dep ⟨P', _, pp⟩ := fn.2.2 P px
  let η (P κ g F : M.Domain) : Env M 4 := ⟨Fin.cases P (Fin.cases κ (Fin.cases g (fun _ => F))), fun _ => P⟩
  let q : Formula 1 4 := Formula.forallMem (.bound 0) (Formula.forallMem (.bound 2)
    (.imp (rd_entry0_m (.bound 1) .newest (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 5))))
  have sat P κ g F : Formula.satisfies (η P κ g F) q ↔
      ∀ v, M.mem v P → ∀ u, M.mem u κ → Rd_entry_d v u g → Rd_entry_d v u F := by
    simp only [q, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l Z.1]
    rfl
  have arg := h.delta_l Z oj so sj (p := q)
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
    (by simp -implicitDefEqProofs [q, Definitional.Formula.FreeClosed]) (η P κ g F) (η P' b g' F')
    (Fin.cases pp (Fin.cases (h.critical o j f κ b oj so.1 sj.1) (Fin.cases gg (fun _ => FF))))
  have ps := (h.tuple_space_l Z oj so sj hw hn sp pp s).mpr (fn0_function_l k ss.1)
  exact ⟨n, P, F, s, F', hn, px, fx, sp, ff, ss, FF,
    (sat P' b g' F').mp (arg.mp ((sat P κ g F).mpr agree)) s ps ξ xb sx⟩

end Dj_history_d

end YesMetaZFC.SetTheory.InnerModel
