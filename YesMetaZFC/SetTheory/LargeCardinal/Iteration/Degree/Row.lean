import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.System
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeFullness

/-! # 直极限各站的真实理论行
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g P i a b A V n t h H D q p : M.Domain}
variable {β m E B T U G ρ τ θ K C l : M.Domain}

variable (l : M.Models KP) in
/-- 一站的实际第 n 行。自然数、结构码、行及其投射均在背景中取值。 -/
set_predicate Ild_row_d / ild_row_m (ω H P n i X A f c R θ D ρ) in M using l,l.1,(kp_pair_l l) :=
  ⟪Ild_leg_d(H,P,i,X,A,f) ∧ Spred_d(c,X,A,R) ∧ Ra_height_d(θ,X) ∧ Rth_level_d(ω,c,X,θ,n,D,ρ)⟫

variable (e : Extensional M) in
/-- 箭头对低序数双向判定，并把所有已有的整表送到真表。
对整表只要求正向，不要求在没有表处反射缺失。 -/
set_predicate Ild_move_d / ild_move_m (j D ρ E τ) in M using e :=
  ⟪∀ a b, rd_entry0_sat_l(a,b,j) → ((a ∈ ρ ↔ b ∈ τ) ∧
    ∀ p q T V, rd_entry0_sat_l(p,q,j) → rd_entry0_sat_l(T,V,j) →
      Rth_at_d(D,a,p,T) → Rth_at_d(E,b,q,V))⟫

variable (l : M.Models KP) in
/-- 在所有实际站间箭头上检验给定行。 -/
set_predicate Ild_stable_d / ild_stable_m (ω G H P n) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i X A f c R θ D ρ, Ild_row_d(ω,H,P,n,i,X,A,f,c,R,θ,D,ρ) →
    ∀ t U C g e S β E τ j, Ild_row_d(ω,H,P,n,t,U,C,g,e,S,β,E,τ) →
      It_map_d(G,i,t,j) → Ild_move_d(j,D,ρ,E,τ)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys

/-- 每个内部自然数在每个实际站都有一行。 -/
theoremₛ Ild_limit_d.row_l (hw : M.IsOmega ω) (nw : M.mem n ω) (leg : Ild_leg_d H P i X A f) :
    ∃ c R θ D ρ, Ild_row_d k ω H P n i X A f c R θ D ρ := by
  haveₛ⟨⟨_,_,lx⟩,c,R,_,_,sx,_⟩ := sys.leg leg
  haveₛ⟨θ,ot,ht⟩ := KP.ordinal_part_l k (ja_value_trans_l K lx)
  haveₛ⟨D,ρ,lev⟩ := rth_level_exists_l Z hw ot c X n nw
  exact ⟨c,R,θ,D,ρ,leg,sx,ht,lev⟩

theoremₛ Ild_limit_d.arrow_l
    (start : Ild_row_d k ω H P n i X A f c R θ D ρ)
    (finish : Ild_row_d k ω H P m t U C g e S β E τ)
    (edge : It_map_d G i t j) :
    Spred_s1map_d I c R e S j start.2.1.1 finish.2.1.1 := by
  haveₛ⟨⟨_,_,_,_,sx,su,h⟩,_⟩ := sys.link start.1 finish.1 edge
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 start.2.1 sx
  obtain ⟨rfl,rfl⟩ := spred_unique_l I Z.1 finish.2.1 su
  exact h

end YesMetaZFC.SetTheory.LargeCardinal
