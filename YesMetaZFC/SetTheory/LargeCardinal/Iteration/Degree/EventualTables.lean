import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.FixedEntry

/-! # 极限处的全参数有表与逐站最终有表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i y a b δ A V n z t h : M.Domain}
variable {H D F q p u v E B B' Q T U W G ρ σ ν θ p' K K' C : M.Domain}
variable {l : M.Domain}

variable (l : M.Models KP) in
/-- 关于第 i 站实参 a,p 的理论在某个后站已有整表。 -/
set_predicate Ild_eventual_d / ild_eventual_m (ω G H P n i a p) in M using l,l.1,(kp_pair_l l) :=
  ⟪∃ t U C g c R θ D ρ j b q T, Ild_row_d(ω,H,P,n,t,U,C,g,c,R,θ,D,ρ) ∧
    It_map_d(G,i,t,j) ∧ rd_entry0_sat_l(a,b,j) ∧ rd_entry0_sat_l(p,q,j) ∧ Rth_at_d(D,b,q,T)⟫

variable (l : M.Models KP) in
/-- 对界 y 的每个代表，站内的每个参数都最终有表。
后站可以依赖于参数。 -/
set_predicate Ild_filled_d / ild_filled_m (ω G H P n y) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i X A f c R θ D ρ a, Ild_row_d(ω,H,P,n,i,X,A,f,c,R,θ,D,ρ) →
    rd_entry0_sat_l(a,y,f) → ∀ p ∈ X, Ild_eventual_d(ω,G,H,P,n,i,a,p)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (sys : Ild_limit_d k G H P Y B)
include Z sys
variable (hw : M.IsOmega ω) (tabs : Ild_tables_d k ω H P n E)
include hw tabs

/-- 极限里的全参数有表，恰好是逐站逐参数的最终有表。
向下取整表的一个代表，向上先取任意新参数的代表。 -/
theoremₛ Ild_limit_d.full_l (src : Ild_row_d k ω H P n i X A f c R θ D ρ)
    (ay : Rd_entry_d a y f) :
    Rth_full_d Y E y ↔ Ild_filled_d k ω G H P n y := by
  constructor
  · intro full v W B' h e S δ F σ b row by' p pw
    haveₛ⟨_,_,_,_,_,_,_,first⟩ := sys.leg row.1
    have fn := first.inject.1
    haveₛ⟨p',py,pp⟩ := fn.2.2 _ pw
    haveₛ⟨T,ty,line⟩ := full _ py
    haveₛ⟨t,U,C,g,j,V,leg,edge,vt⟩ := sys.later row.1 _ ty
    haveₛ⟨u,Q,γ,K',ν,later⟩ := sys.row_l Z hw row.2.2.2.unfold_l.1 leg
    have step := sys.arrow_l Z row later edge
    haveₛ⟨z,_,bz⟩ := step.inject.1.2.2 _ (fn.input_mem_of_pairMember by')
    haveₛ⟨q,_,pq⟩ := step.inject.1.2.2 _ pw
    exact ⟨t,U,C,g,u,Q,γ,K',ν,j,z,q,V,later,edge,bz,pq,
      (tabs.table_l later (sys.commutes_l Z row.1 leg edge bz by')
        (sys.commutes_l Z row.1 leg edge pq pp) vt).mpr line⟩
  intro all p py
  haveₛ⟨t,U,C,g,j,q,leg,edge,qp⟩ := sys.later src.1 p py
  haveₛ⟨u,Q,γ,K',ν,row⟩ := sys.row_l Z hw src.2.2.2.unfold_l.1 leg
  haveₛ⟨_,_,_,_,_,_,_,first⟩ := sys.leg src.1
  haveₛ⟨_,_,_,_,_,_,_,mid⟩ := sys.leg leg
  have step := sys.arrow_l Z src row edge
  haveₛ⟨b,_,ab⟩ := step.inject.1.2.2 _ (first.inject.1.input_mem_of_pairMember ay)
  have by' := sys.commutes_l Z src.1 leg edge ab ay
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,T,last,arrow,bz,qw,hit⟩ :=
    all _ _ _ _ _ _ _ _ _ _ row by' _ (mid.inject.1.input_mem_of_pairMember qp)
  haveₛ⟨⟨_,oa,lw⟩,_,_,_,_,_,_,end'⟩ := sys.leg last.1
  haveₛ⟨_,ww⟩ := last.2.1.1.2.1
  have ot := (last.2.2.1.nonempty_limit_l Z oa lw ww).1
  haveₛ⟨_,_,tw,_⟩ := (last.2.2.2.entry_l Z hw ot).mp hit
  haveₛ⟨V,vy,tv⟩ := end'.inject.1.2.2 _ tw
  exact ⟨V,vy,(tabs.table_l last (sys.commutes_l Z leg last.1 arrow bz by')
    (sys.commutes_l Z leg last.1 arrow qw qp) tv).mp hit⟩

end YesMetaZFC.SetTheory.LargeCardinal
