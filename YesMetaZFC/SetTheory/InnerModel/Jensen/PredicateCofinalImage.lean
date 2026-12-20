import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinal
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHighHull
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaCondensation

/-! # 相对 Jensen 层的传递共尾像

谓词作为集合参数随图搬运。只需在一个共同的传递界上搬运一步
rudimentary 闭包，便能证明目标层的闭性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A B X Y a j i : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

structure Ra_delta_map_d (l : M.Models KP) (X Y j : M.Domain) : Prop where
  inject : M.IsSetInjectionFromTo (kp_pair_l l) j X Y
  delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
    (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) j) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)

private set_predicate Ra_pairs_d / ra_pairs_m (A i) in M :=
  ⟪∀ p ∈ A, ∃ x ∈ i, ∃ y ∈ i, kpair0_sat_l(p,x,y)⟫

private theoremₛ ra_pairs_delta_l {n} (A i : Term n) : (ra_pairs_m A i).IsDelta0 :=
  .forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))

namespace Ra_delta_map_d
variable (f : Ra_delta_map_d k X Y j) (ab : Rd_entry_d A B j)
include f ab

/-- 支撑逐点不动的二元关系作为集合也不动。 -/
theoremₛ fixed_relation_l (ii : Rd_entry_d i i j)
    (fix : ∀ x, M.mem x i → Rd_entry_d x x j) (rel : M.IsSetRelationOn I A i) : B = A := by
  have src : Ra_pairs_d A i := by
    intro p pa
    obtain_dep ⟨x,y,tag⟩ := rel.1 p pa
    have ⟨xi,yi⟩ := rel.2 x y ⟨p,tag,pa⟩
    exact ⟨x,xi,y,yi,tag⟩
  have dst : Ra_pairs_d B i := by
    transferₛ from src via f.delta using [ab,ii,ra_pairs_delta_l]
  have same p (pair : ∃ x, M.mem x i ∧ ∃ y, M.mem y i ∧ KPair_d M p x y) :
      M.mem p A ↔ M.mem p B := by
    obtain_dep ⟨x,xi,y,yi,xy⟩ := pair
    have read D : M.mem p D ↔ Rd_entry_d x y D :=
      ⟨fun h => ⟨p,xy,h⟩,fun ⟨q,tag,h⟩ => I.unique tag xy ▸ h⟩
    rw [read,read]
    transferₛ via f.delta using [fix x xi,fix y yi,ab,rd_entry0_delta_l] reading rd_entry0_sat_l
  exact Z.1.eq_of_same_members B A fun p =>
    ⟨fun h => (same p (dst p h)).mpr h,fun h => (same p (src p h)).mp h⟩

/-- 谓词属于源层时，取迹就是同一个有界式。 -/
theoremₛ fin_l : Ra_fin_map_d k X A Y B j := by
  refine ⟨f.inject,?_,?_,?_,?_⟩
  · intro a b u v au bv
    transferₛ via f.delta using [au,bv] reading Formula.satisfies_mem_iff
  · intro a u au tr
    transferₛ from tr via f.delta using [au] reading Formula.satisfies_isTransitive_iff
  · intro a b u v au bv cut
    transferₛ from cut via f.delta using [ab,au,bv,ra_cut_delta_l]
  · intro r a b c d u v w z au bv cw dz val
    transferₛ from val via f.delta using [au,bv,cw,dz,k,rd_graph_delta_l,rd_graph_closed_l] reading rd_graph_sat_l

variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (ty : M.TransitiveSet Y) (co : Ra_cofinal_d Y j)
include oa lx ty co

/-- 任意三个目标元素同时落在一个传递像界内。搬运整步闭包即可控制全部基本运算。 -/
theoremₛ closed_l : Ra_closed_d B Y := by
  have fin := f.fin_l Z ab
  have by' := f.inject.1.output_mem_of_pairMember ab
  refine Rd_closed_d.with_pred_l k ?_ by'
  intro op x y z hx hy hz t val
  obtain_dep ⟨U,V,uv,tu,_,all⟩ := fin.cover_l Z ⟨a,oa,lx⟩ co [x,y,z] (by
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl | rfl | rfl <;> assumption) ⟨B,by'⟩
  obtain_dep ⟨D,step⟩ := rd_step_exists_l k U
  have dx := rd_step_closed_l k (ja_value_closed_l K oa lx).1 (f.inject.1.input_mem_of_pairMember uv) tu step
  obtain_dep ⟨E,ey,de⟩ := f.inject.1.2.2 D dx
  have out : Rd_step_d V E := by
    transferₛ from step via f.delta using [uv,de,k,rd_step_delta_l] reading rd_step_sat_l
  exact ty E ey t ((out t).mpr (.inr ⟨op,x,y,z,all x (by simp),all y (by simp),all z (by simp),val⟩))

/-- 目标的 Jensen 层表示与带谓词 Σ₁ 初等性同时得到。 -/
theoremₛ level_l (hw : M.IsOmega ω) : Ra_level_d B Y ∧ Spred_s1_emb_d I X A Y B j := by
  have ax := f.inject.1.input_mem_of_pairMember ab
  have by' := f.inject.1.output_mem_of_pairMember ab
  obtain_dep ⟨c,R,sx⟩ := spred_exists_l I Z ⟨A,ax⟩ (ja_value_trans_l K lx A ax)
  obtain_dep ⟨d,S,sy⟩ := spred_exists_l I Z ⟨B,by'⟩ (ty B by')
  have emb : Spred_s1_emb_d I X A Y B j :=
    ⟨c,R,d,S,sx,sy,(f.fin_l Z ab).sigma1_l Z ⟨a,oa,lx⟩ ty co sx sy⟩
  exact ⟨spred_cofinal_level_l I Z hw oa lx ty (f.closed_l Z ab oa lx ty co) emb co,emb⟩

end Ra_delta_map_d
end YesMetaZFC.SetTheory.InnerModel
