import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftTheory
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeElementaryMap

/-! # 移位在实际作用次数上的块初等性
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' P P' i a b δ A V n H D F F' : M.Domain}
variable {v w α β m E B B' J L s c' U W G N V' W' H' U' A' ρ σ : M.Domain}
variable {τ S' π ν θ L' G' α' R' K J' ν' l e' j' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (src : Eu_action_d k ω c X A R d H P L F G V U J c' A' R' j (.step θ m D ρ))
    (dst : Eu_action_d k ω e Y B S δ H' P' L' F' G' V' U' J' e' B' S' j' (.step β m E σ))
include Z src dst

/-- 实际作用次数的块初等性只依赖低级输入的名字，不依赖末行投射的上界。
两个商中任意实参的代表可以各自挑选。 -/
theoremₛ ej_blocks_l
    (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π (.step θ m D ρ) (.step β m E σ))
    (inj : Co_inj0_d L L' s) (push : Ew_push_d ω L L' F F' π s)
    (motion : Ej_motion_d shift L L' s G G' N) (sq : Ew_square_d J N J' τ)
    (hu : Ra_height_d α U) (hu' : Ra_height_d α' U')
    (left : Rth_level_d k ω c' U α m W ν) (right : Rth_level_d k ω e' U' α' m W' ν')
    (names : Eu_named_d k ω θ D ρ src.quot.source.model)
    (more : Eu_named_d k ω β E σ dst.quot.source.model) :
    Rg_map_d src.quot.target dst.quot.target W ν W' ν' τ := by
  intro l φ pr hc v w vals
  haveₛ⟨ps,one⟩ := ew_tuple_l fun i => (sq _ _).mp (vals i)
  haveₛ⟨qs,reps⟩ := ew_tuple_l one
  have a i := (reps i).1
  have b i := (reps i).2.2
  have nodes i := (src.quot.raw.node _).mp (src.quot.collapse.function.bound_l (a i)).1
  have next i := (dst.quot.raw.node _).mp (dst.quot.collapse.function.bound_l (b i)).1
  have move i := motion.2 (reps i).2.1
  have test := rj_block_l Z src.quot.source.model dst.quot.source.model shift.lang.tx shift.lang.ty
    shift.lang.map.inject.1 (θ := θ) (β := β) (m := m) (n := m) (D := D) (E := E) (σ := ρ) (τ := σ) pr hc
  have eq := shift.truth_l Z src.quot.measures inj push nodes next move test dst.quot.measures
  exact (src.degree_los_l Z hu left names pr hc a).trans (eq.trans
    (dst.degree_los_l Z hu' right more pr hc b).symm)

end YesMetaZFC.SetTheory.LargeCardinal
