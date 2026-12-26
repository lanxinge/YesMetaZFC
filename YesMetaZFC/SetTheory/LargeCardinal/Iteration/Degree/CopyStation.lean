import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ShiftLimit
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ShiftSquare

/-! # 复制前严格前驱上的实际迭代条件 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j P i a r A t h D p u α β : M.Domain}
variable {m B J T G N ρ θ O v y l : M.Domain}

/-- 在一个实际树段上逐站读取生成性和投射。N 只收末站之前的节点。 -/
structure Ilc_path_d (l : M.Models KP) (ω m T N O G P i : M.Domain) : Prop where
  start : M.mem i N
  below : ∀ r, M.mem r N → Rd_entry_d i r T
  between : Itp_between_d T N i
  station : ∀ r, M.mem r N → Ili_station_d l ω N O G P m r
  names : ∀ ⦃r X A c R θ⦄, M.mem r N → ∀ a : Ili_view_d l O P r X A c R θ,
    Ilc_basis_d l ω θ m a.2.2.1 ∧
      ∃ y, M.mem y X ∧ ∀ D ρ, Rth_level_d l ω c X θ m D ρ → Rp_row_gen_d l ω θ m ρ a.2.2.1 y

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : Ili_tree_d k ω α T O G P)
include Z tree

/-- 由区间结论构造严格前驱集合，并在其上限制各站的全体来箭头。 -/
theoremₛ Ilc_tail_d.path_l {a : Ili_view_d k O P t Y B e S β}
    (tail : Ilc_tail_d k ω T J O G P i t m p Y B e S β a) :
    ∃ N, (∀ r, M.mem r N ↔ M.mem r J ∧ M.mem r t) ∧ Ilc_path_d k ω m T N O G P i := by
  letₛ N := ⟪r ∈ J | r ∈ t⟫
  haveₛ⟨_,_,_,_,_,_,_,_,_,edge,_,_,_,earlier,_⟩ := tail.result
  have it := tree.graph.map_bound_l Z edge
  have ord := tree.graph.order
  haveₛ⟨ia,ta⟩ := ord.bound _ _ it
  have ij := (tail.interval i).mpr ⟨ord.refl _ ia,it⟩
  have old {r} (rn : M.mem r N) := ((hN r).mp rn).1
  refine ⟨N,hN,(hN i).mpr ⟨ij,tail.earlier⟩,fun r rn => ((tail.interval _).mp (old rn)).1,?_,?_,?_⟩
  · intro r u rn iu ur
    have rt := ((hN r).mp rn).2
    have ut := ord.trans _ _ _ ur ((tail.interval _).mp (old rn)).2
    refine (hN u).mpr ⟨(tail.interval u).mpr ⟨iu,ut⟩,?_⟩
    rcases ord.forward _ _ ur with rfl | lt
    · exact rt
    exact (ord.ordinal.mem ta).transitive _ rt _ lt
  · intro r rn u un j h
    exact earlier r (old rn) ((hN r).mp rn).2 u (old un) j h
  intro r X A c R θ rn v
  haveₛ⟨basis,_,y,_,_,yx,gen⟩ := tail.nodes (old rn) ((hN r).mp rn).2 v
  exact ⟨basis,y,yx,gen⟩

theoremₛ Ilc_path_d.inside_l (path : Ilc_path_d k ω m T N O G P i) (rn : M.mem r N) :
    M.mem r α := (tree.graph.order.bound _ _ (path.below _ rn)).2

end YesMetaZFC.SetTheory.LargeCardinal
