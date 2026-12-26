import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockTheoryLifting
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLast
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCardinal

/-! # 实际作用层降次与基数保持
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d i δ A V n z D β m E B B' U : M.Domain}
variable {W A' ρ σ τ ν θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 实际代表行的前级投射界由该行语言给出。
一级时没有前一行，后继时用前一行本身及其更早行。 -/
theoremₛ Ru_top_d.above_l (hw : M.IsOmega ω)
    (lx : Ra_level_d A X) {g : Ru_kind M} (tag : Ru_at_d k ω c X θ n g)
    (top : Ru_top_d k ω c X θ d n D ρ g) : Rth_above_d k ω c X θ ω n := by
  intro i inn U δ row
  cases g with
  | one =>
    change Num_d 0 n at tag
    exact (tag _ inn).elim
  | step _ m V σ =>
    obtain ⟨rfl,su,_⟩ := tag
    have stage := top.prior.ready.2
    rcases (su i).mp inn with lt | eq
    · exact stage.previous i lt _ _ row
    obtain rfl := Z.1.eq_of_same_members i m eq
    haveₛ⟨_,oa,left⟩ := lx
    haveₛ⟨_,_,_,_,_,height,sub⟩ := top.layer.initial
    have wx := sub _ ((height _).mp top.layer.wide).1
    have ot := (top.height.nonempty_limit_l Z oa left wx).1
    obtain ⟨rfl,rfl⟩ := row.unique_l Z hw ot stage.layer.theory
    exact stage.layer.wide

/-- 在正次数实际作用层上，低界真表的取像保证基数保持。
每个更低内部行号同时得到存在块的双向判定和该级的真表传递。 -/
theoremₛ Rth_lift_d.degree_l (hw : M.IsOmega ω)
    (lx : Ra_level_d A' X) (ly : Ra_level_d B' Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y)
    (hy : Ra_height_d β Y) (map : Spred_s0map_d I c R e S j sx.1 sy.1)
    {g : Ru_kind M} (tag : Ru_at_d k ω c X θ n g)
    (top : Ru_top_d k ω c X θ d n D ρ g)
    (dst : Rth_level_d k ω e Y β n E τ) (lift : Rth_lift_d j D ρ E τ) :
    Spred_s1map_d I c R e S j sx.1 sy.1 ∧ Ra_cards_d X Y j ∧
      ∀ m V σ W ν, M.mem m n → Rth_level_d k ω c X θ m V σ →
        Rth_level_d k ω e Y β m W ν → Rg_map_d sx sy V σ W ν j ∧ Rth_lift_d j V σ W ν := by
  haveₛ⟨z,_,zw⟩ := hw.1.1
  have elem := lift.elementary_l Z hw lx ly sx sy cx cy top.height hy map top.layer.theory dst
    top.layer.wide zw
  have emb : Spred_s1_emb_d I X A Y B j := ⟨c,R,e,S,sx,sy,elem⟩
  haveₛ⟨_,_,left⟩ := id lx
  haveₛ⟨_,_,right⟩ := id ly
  refine ⟨elem,emb.cards_l Z (ja_value_trans_l K left) (ja_value_trans_l K right),?_⟩
  intro m V σ W ν mn src out
  rcases lift.lower_l Z hw lx ly sx sy cx cy top.height hy map top.layer.theory dst
      top.layer.wide zw mn src out with answer | ⟨i,U,δ,_,inn,row,tiny⟩
  · exact answer
  exact (tiny ω (top.above_l Z hw lx tag i inn U δ row) z zw).elim

end YesMetaZFC.SetTheory.InnerModel
