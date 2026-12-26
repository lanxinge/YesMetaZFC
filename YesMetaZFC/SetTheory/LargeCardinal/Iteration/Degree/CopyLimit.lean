import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyDiagram
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockTheoryLifting

/-! # 沿极限复制图搬运低于投射的整张理论
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f g P P' i x y a b r A V n z t : M.Domain}
variable {H D F q p u v w β E B L T U W G H' a' b' ρ σ τ D₀ : M.Domain}
variable {V₀ b₀ F₀ π ν θ G' T₀ q₀ p₀ K C a₀ l : M.Domain}

variable (l : M.Models KP) in
/-- 复制表 L 中每个站间图都通过第 n 行的真理论检验。 -/
set_predicate Ilc_lifts_d / ilc_lifts_m (ω H P H' P' L n) in M using l,l.1,(kp_pair_l l) :=
  ⟪∀ i X A f t U C g j, Ilc_cell_d(H,P,H',P',L,i,X,A,f,t,U,C,g,j) →
    ∀ c R θ D ρ e S β V σ, Ild_row_d(ω,H,P,n,i,X,A,f,c,R,θ,D,ρ) →
      Ild_row_d(ω,H',P',n,t,U,C,g,e,S,β,V,σ) → Rth_lift_d(j,D,ρ,V,σ)⟫

theoremₛ Ild_tables_d.low_l {l : M.Models KP} (tabs : Ild_tables_d l ω H P n D)
    (exact' : Ild_exact_d l ω H P n D ρ) (row : Ild_row_d l ω H P n i X A f c R θ V σ)
    (ab : Rd_entry_d a b f) (pq : Rd_entry_d p q f) (tu : Rd_entry_d T U f) :
    M.mem a σ ∧ Rth_at_d V a p T ↔ M.mem b ρ ∧ Rth_at_d D b q U :=
  and_congr (exact' _ _ _ _ _ _ _ _ _ row _ _ ab).1 (tabs.table_l row ab pq tu)

section
variable {l : M.Models KP} (map : Ilc_map_d l H P H' P' L Y W π)
    (cell : Ilc_cell_d H P H' P' L i X A f t U C g j)
include map cell

theoremₛ Ilc_map_d.through_l (xu : Rd_entry_d x u j) :
    ∃ y w, Rd_entry_d x y f ∧ Rd_entry_d u w g ∧ Rd_entry_d y w π := by
  haveₛ⟨xx,uu⟩ := cell.2.2.2.bound_l xu
  haveₛ⟨y,xy⟩ := (cell.1.2.1 x).mp xx
  haveₛ⟨w,uw⟩ := (cell.2.1.2.1 u).mp uu
  exact ⟨y,w,xy,uw,map.commute cell xy xu uw⟩

theoremₛ Ilc_map_d.back_l (xy : Rd_entry_d x y f) (yw : Rd_entry_d y w π) :
    ∃ u, Rd_entry_d x u j ∧ Rd_entry_d u w g := by
  haveₛ⟨u,uu,xu⟩ := cell.2.2.2.2.1 x ((cell.1.2.1 _).mpr ⟨y,xy⟩)
  haveₛ⟨v,uv⟩ := (cell.2.1.2.1 _).mp uu
  exact ⟨u,xu,map.graph.1.2 _ _ _ (map.commute cell xy xu uv) yw ▸ uv⟩
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (left : Ild_limit_d k G H P Y B) (right : Ild_limit_d k G' H' P' W E)
include Z left right

/-- 极限复制图保持真理论，当且仅当各站复制图都保持。
从极限向下使用见证三元组的共同代表，反向只需读交换方块。 -/
theoremₛ Ilc_map_d.lift_iff_l (hw : M.IsOmega ω) (nw : M.mem n ω)
    (start : Ild_leg_d H P i X A f) (map : Ilc_map_d k H P H' P' L Y W π)
    (src : Ild_tables_d k ω H P n D) (a' : Ild_exact_d k ω H P n D ρ)
    (dst : Ild_tables_d k ω H' P' n V) (b' : Ild_exact_d k ω H' P' n V σ) :
    Rth_lift_d π D ρ V σ ↔ Ilc_lifts_d k ω H P H' P' L n := by
  constructor
  · intro lift i X A f t U C g j cell c R θ D₀ ν e S β V₀ τ row end' a b p q T F ab pq tf hit
    haveₛ⟨a₀,b₀,aa,bb,ab'⟩ := map.through_l cell ab
    haveₛ⟨p₀,q₀,pp,qq,pq'⟩ := map.through_l cell pq
    haveₛ⟨T₀,F₀,tt,ff,tf'⟩ := map.through_l cell tf
    exact (dst.low_l b' end' bb qq ff).mpr
      (lift _ _ _ _ _ _ ab' pq' tf' ((src.low_l a' row aa pp tt).mp hit))
  intro tests a b p q T F ab pq tf hit
  have fn := map.graph
  haveₛ⟨r,U,C,g,_,z,x,w,leg,_,za,xp,wt⟩ := left.triple_l Z start
    (fn.input_mem_of_pairMember ab) (fn.input_mem_of_pairMember pq) (fn.input_mem_of_pairMember tf)
  haveₛ⟨_,_,_,_,_,cell⟩ := map.total _ _ _ _ leg
  haveₛ⟨_,_,_,_,_,row⟩ := left.row_l Z hw nw leg
  haveₛ⟨_,_,_,_,_,end'⟩ := right.row_l Z hw nw cell.2.1
  haveₛ⟨_,zz,zb⟩ := map.back_l cell za ab
  haveₛ⟨_,xx,xq⟩ := map.back_l cell xp pq
  haveₛ⟨_,ww,wf⟩ := map.back_l cell wt tf
  have local' := tests _ _ _ _ _ _ _ _ _ cell _ _ _ _ _ _ _ _ _ _ row end'
  exact (dst.low_l b' end' zb xq wf).mp
    (local' _ _ _ _ _ _ zz xx ww ((src.low_l a' row za xp wt).mpr hit))

end YesMetaZFC.SetTheory.LargeCardinal
