import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ShiftRelation

/-! # 实际迭代箭头的复制与生成参数递推
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' δ A n D D' F F' q p α β μ E : M.Domain}
variable {E' B B' L s c' U U' A' ρ σ τ S' π ν θ L' α' R' K l e' j' : M.Domain}
variable {μ' : M.Domain}

/-- 复制通过一个实际后继节点后，可以继续携带的三件数据。
保留源迭代的全部次数信息、原参数的像及下一个复制方块所需的真表。 -/
structure Ilc_next_d (l : M.Models KP) (ω n θ α α' ρ j τ p D μ D' μ' : M.Domain)
    (sx : Spred_d (kp_pair_l l) c X A R) (su : Spred_d (kp_pair_l l) c' U A' R')
    (sv : Spred_d (kp_pair_l l) e' U' B' S') : Prop where
  degree : Ild_degree_d l ω n θ α j sx su
  parameter : ∃ q, M.mem q U ∧ Rd_entry_d p q j ∧ Rp_row_gen_d l ω α n μ su q
  truth : Rth_lift_d τ D μ D' μ'
  comparison : Ej_degree_d l ω n ρ α α' j τ D D' μ' su sv

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (su : Spred_d I c' U A' R') (sv : Spred_d I e' U' B' S')
    (src : Ili_action_d k ω θ n c X A R d L F U c' A' R' j)
    (dst : Ili_action_d k ω β n e Y B S δ L' F' U' e' B' S' j')
    (hx : Ra_height_d θ X) (hy : Ra_height_d β Y)
    (lev : Rth_level_d k ω c X θ n E ρ) (out : Rth_level_d k ω e Y β n E' σ)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (lift : Rth_lift_d π E ρ E' σ)
    (inj : Co_inj0_d L L' s) (push : Ew_push_d ω L L' F F' π s)
    (hu : Ra_height_d α U) (hu' : Ra_height_d α' U')
    (low : Rth_level_d k ω c' U α n D μ) (upper : Rth_level_d k ω e' U' α' n D' μ')
include Z sx sy su sv src dst hx hy lev out map dd sub lift inj push hu hu' low upper

/-- 对实际树上抽出的两条正次数箭头，已生成的末行只剩前一行的低名障碍。
目标起点不需要另给一个末行生成参数。 -/
theoremₛ Ili_action_d.step_l (px : M.mem p X) (gen : Rp_row_gen_d k ω θ n ρ sx p) :
    ∃ τ, Ej_copy_d k ω L L' π s j j' τ su sv ∧
      (Ilc_next_d k ω n θ α α' ρ j τ p D μ D' μ' sx su sv ∨
        Ili_missing_d k ω θ n sx ∨ Ili_missing_d k ω β n sy) := by
  obtain ⟨_,_,_,_,_,_,tag,act⟩ := src
  obtain ⟨_,_,_,_,_,_,tag',other⟩ := dst
  haveₛ⟨τ,copy,result⟩ := act.copy_l Z other hx hy tag tag' lev out map dd sub lift inj push hu hu' low upper
  refine ⟨τ,copy,?_⟩
  rcases result with miss | miss | ⟨degree,ν,_,transfer,answer⟩
  · exact .inr (.inl miss)
  · exact .inr (.inr miss)
  obtain rfl := answer.resolve_right fun bad => bad.2 _ px gen
  rcases act.iteration_l Z hx hu tag lev px gen with yes | miss
  · haveₛ⟨q,qu,pq⟩ := act.elementary.inject.1.2.2 _ px
    have send := ((yes (.inr rfl) lev low).upper rfl).2.2
    exact .inl ⟨yes,⟨q,qu,pq,send p q pq gen⟩,transfer,degree⟩
  exact .inr (.inl miss)

end YesMetaZFC.SetTheory.LargeCardinal
