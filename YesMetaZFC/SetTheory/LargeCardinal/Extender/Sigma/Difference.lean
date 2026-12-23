import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.LowerTables
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeDisagreement

/-! # 高次代表与缺表的第一处分歧
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d P i x y a b r A n t h H D F : M.Domain}
variable {p v w m B J L Q T U G ρ σ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (uq : Eu_quot_d k ω c X B R d H P L F G Q Y J b U S (.step θ m D σ))
include Z uq

/-- 对任意候选名字逐点选择它第一次与缺表不同的界。
选择图仍属本次商的函数类，所选的界严格落在投射的像内。 -/
theoremₛ Eu_quot_d.difference_l (lev : Rth_level_d k ω c X θ n A ρ)
    (nm : M.MemberSubset n m) (lim : M.IsLimitOrdinal ρ) (wx : M.mem ω X)
    (rx : M.mem ρ X) (xx : M.mem x X) (hi : Rth_table_d k ω c X θ n ρ x T)
    (miss : ¬ M.mem T X) (img : Eu_image_d ω X Y d L F J j ρ ν) (py : Rd_entry_d p y J) :
    ∃ r a, Rd_entry_d r a J ∧ M.mem a ν ∧ Ew_big_d ω d L F (fun e => ∀ i t,
      Ew_value_d d L r e i → Ew_value_d d L p e t → Rth_diff_d ω i t T) := by
  have hw := uq.source.omega
  haveₛ⟨ht,stage⟩ := uq.source.ready
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  have tx := ja_value_trans_l K lx
  have ot := (ht.nonempty_limit_l Z oa lx xx).1
  haveₛ⟨test,sel⟩ := lev.diff_test_l Z hw ot uq.source.model tx wx xx hi
  have lifted := test.raise_l Z hw oa lx uq.source.model uq.source.amenable ot
    (fun _ h => ((ht _).mp h).1) stage.layer.theory stage.previous stage.layer.wide lev nm
  have np := (uq.raw.node p).mp (uq.collapse.function.bound_l py).1
  let ps := fun _ : Fin 1 => p
  let Φ := fun v : Fin 2 → M.Domain => M.mem (v 0) ρ ∧ Rth_diff_d ω (v 0) (v 1) T
  have yes : Eu_true_d ω d L F ps (fun v => ∃ i, M.mem i X ∧ Φ (Fin.cases i v)) := by
    refine uq.measures.all_l Z hw fun e fe v eval => ?_
    haveₛ⟨t,tx',_,unit⟩ := np.value_l k fe
    haveₛ⟨i,ir,bad⟩ := hi.first_diff_l Z hw ot oa lx lim wx rx miss tx'
    have eq : t = v 0 := unit _ (eval 0)
    subst t
    exact ⟨i,tx _ rx _ ir,ir,bad⟩
  haveₛ⟨r,nr,read⟩ := uq.source.select_l Z uq.measures (ps := ps) (fun _ => np)
    (Φ := Φ) (Ψ := Φ) lifted sel yes
  haveₛ⟨a,_,ra⟩ := uq.collapse.function.2.1 _ ((uq.raw.node _).mpr nr)
  refine ⟨r,a,ra,(img.read r a ra).mpr ?_,?_⟩
  · refine Ew_big_d.mono_l read fun e fe h i ri => ?_
    haveₛ⟨t,_,pt,_⟩ := np.value_l k fe
    exact (h (Fin.cases i (fun _ => t)) (Fin.cases ri (fun _ => pt))).1
  refine Ew_big_d.mono_l read fun e _ h i t ri pt => ?_
  let w : Fin 2 → M.Domain := Fin.cases i (fun _ => t)
  exact (h w (by rowₛ)).2

end YesMetaZFC.SetTheory.LargeCardinal
