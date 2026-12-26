import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFragment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelFormula

/-! # 一次整表查询的有界投影
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {Y A S e ω X c R f a n z t H D p u v w E B Q T σ κ θ K : M.Domain}


/-- 由一个外部大表编码 u，读出一份低实参表编码 w。
只把见证容器和两张表的组成部分作为存在量词。 -/
def Rg_part_d (ω X v u w : M.Domain) : Prop :=
  ∃ κ, M.mem κ X ∧ ∃ f, M.mem f X ∧ ∃ Q, M.mem Q X ∧
  ∃ a, M.mem a X ∧ ∃ p, M.mem p X ∧ ∃ t, M.mem t X ∧
  ∃ T, M.mem T X ∧ ∃ E, M.mem E X ∧
  Rd_triple_d u κ f Q ∧ Rd_triple_d w a p t ∧ Rg_fragment_d ω v κ f Q T E a p t

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 大表正确就足以保证解出的每一张表正确，所有读出的界仍低于投射。 -/
theoremₛ Rg_part_d.sound_l (hw : M.IsOmega ω) (ot : M.IsOrdinal θ) (tr : M.TransitiveSet X)
    (plot : Rth_plot_d k ω c X θ n H) (read : Rth_reader_d X θ D H v)
    (lev : Rth_level_d k ω c X θ n D σ)
    (input : Rg_input_d X D σ u) (part : Rg_part_d ω X v u w) : Rg_input_d X D σ w := by
  obtain ⟨κ,ks,f,fx,Q,_,line,tag⟩ := input
  obtain ⟨_,_,_,_,_,_,a,_,p,px,t,tx,T,_,E,ex,key,small,sec⟩ := part
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l key
  haveₛ⟨low,hit⟩ := sec.sound_l Z hw ot tr plot read lev ks fx line ex px tx
  exact ⟨a,low,p,px,t,tx,hit,small⟩

theoremₛ rj_part_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
    (ht : Spred_d I e Y A S) (ty : M.TransitiveSet Y) :
    Rj_form_d hs ht (l := 4) (fun z => Rg_part_d (z 2) X (z 3) (z 0) (z 1))
      (fun z => Rg_part_d (z 2) Y (z 3) (z 0) (z 1)) := by
  let Φ := fun z : Fin 12 → M.Domain => Rd_triple_d (z 8) (z 7) (z 6) (z 5) ∧
    Rd_triple_d (z 9) (z 4) (z 3) (z 2) ∧ Rg_fragment_d (z 10) (z 11) (z 7) (z 6) (z 5)
      (z 1) (z 0) (z 4) (z 3) (z 2)
  have test : Rj_form_d hs ht Φ Φ := by
    refine rj_delta_l Z hs ht tr ty
      (set! (E T t p a Q f κ u w ω v)
        ⟪⌜rd_triple0_m⌝ₚ(u,κ,f,Q) ∧ ⌜rd_triple0_m⌝ₚ(w,a,p,t) ∧
          ⌜rg_fragment_m⌝ₚ(ω,v,κ,f,Q,T,E,a,p,t)⟫)
      (.conj (rd_triple0_delta_l ..) (.conj (rd_triple0_delta_l ..) (rg_fragment_delta_l ..)))
      (by closedₛ) ?_
    intro z
    exact (Formula.satisfies_conj_iff ..).trans (and_congr (rd_triple0_sat_l Z.1 ..)
      ((Formula.satisfies_conj_iff ..).trans (and_congr (rd_triple0_sat_l Z.1 ..)
        (rg_fragment_sat_l k ..))))
  exact test.ex_l.ex_l.ex_l.ex_l.ex_l.ex_l.ex_l.ex_l

theoremₛ rg_part_formula_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X) :
    Rp_form_d hs (l := 4) (fun z => Rg_part_d (z 2) X (z 3) (z 0) (z 1)) :=
  (rj_part_l Z hs tr hs tr).left_l

theoremₛ rg_part_def_l (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
    (wx : M.mem ω X) (vx : M.mem v X) :
    Rs_def_d hs (n := 2) (fun z => Rg_part_d ω X v (z 0) (z 1)) := by
  haveₛ⟨φ,p,c,read⟩ := rg_part_formula_l Z hs tr
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let η : Env N 2 := ⟨fun i => [⟨ω,wx⟩,⟨v,vx⟩].get i,fun _ => ⟨v,vx⟩⟩
  exact ⟨2,η,φ,p,c,fun w => read (rt_push_d η 2 w)⟩

end YesMetaZFC.SetTheory.InnerModel
