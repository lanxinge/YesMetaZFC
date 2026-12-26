import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.Row
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLineBlock
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeElementaryMap

/-! # 下一行的内部查询判据
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g P i x y a b A n z t H D q : M.Domain}
variable {p u v w β E B B' T U W G A' ρ τ θ K C l : M.Domain}

variable (l : M.Models KP) in
/-- 关于下一行的单个条目的双向传递。不要求对应的理论集本身属于载体。 -/
set_predicate Ild_query_d / ild_query_m (ω c X D ρ e Y E τ j) in M using l,l.1 :=
  ⟪∀ a b p q z v, rd_entry0_sat_l(a,b,j) → rd_entry0_sat_l(p,q,j) →
    rd_entry0_sat_l(z,v,j) →
      ((∃ T, Rth_positive_d(ω,c,X,D,ρ,a,p,T) ∧ z ∈ T) ↔
       ∃ W, Rth_positive_d(ω,e,Y,E,τ,b,q,W) ∧ v ∈ W)⟫

variable (l : M.Models KP) in
/-- 只检验投影族所对应各站之间的实际箭头。 -/
set_predicate Ild_queries_d / ild_queries_m (ω G H P n) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i X A f c R θ D ρ, Ild_row_d(ω,H,P,n,i,X,A,f,c,R,θ,D,ρ) →
    ∀ t U C g e S β E τ j, Ild_row_d(ω,H,P,n,t,U,C,g,e,S,β,E,τ) →
      It_map_d(G,i,t,j) → Ild_query_d(ω,c,X,D,ρ,e,U,E,τ,j)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在两站之间，整表存在块的初等性蕴含这个内部判据。 -/
theoremₛ Ild_query_d.of_blocks_l (hw : M.IsOmega ω)
    (lx : Ra_level_d A' X) (ly : Ra_level_d B' Y)
    (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (low : M.MemberSubset ρ X) (sub : M.MemberSubset τ Y)
    (fn : M.IsSetFunctionFromTo I j X Y) (map : Rg_map_d sx sy D ρ E τ j) :
    Ild_query_d k ω c X D ρ e Y E τ j := by
  haveₛ⟨_,oa,x⟩ := lx
  haveₛ⟨_,ob,y⟩ := ly
  haveₛ⟨φ,pr,cl,read⟩ := rg_query_formula_l Z hw
  intro a b p q z v ab pq zv
  let u : Fin 3 → M.Domain := fun i => [z,a,p].get i
  let w : Fin 3 → M.Domain := fun i => [v,b,q].get i
  have val : ∀ i, Rd_entry_d (u i) (w i) j := by rowₛ
  have src := read (D := D) oa x sx cx low u
    (fun i => fn.input_mem_of_pairMember (val i))
  have dst := read (D := E) ob y sy cy sub w
    (fun i => fn.output_mem_of_pairMember (val i))
  exact src.trans ((map pr cl val).trans dst.symm)

end YesMetaZFC.SetTheory.LargeCardinal
