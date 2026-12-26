import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.ShiftSuccessor
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.RecordedDegrees

/-! # 实际无下降枝上前级条件的极限保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S f P i x y a b r A V n z t h H D : M.Domain}
variable {p u α β m E B J Q T U G ρ σ τ D₀ θ O C : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e) (root : Smem_d I c X Q)
    (base : Ra_level_d A X) (empty : ∀ x, ¬ M.mem x z) (pred : Itp_predicate_d α z O G A P)
include CM tree models root base empty pred

/-- 将用于复制的前一级条件传到极限。若末端投射严格低于高度并且是极限，
起点的对应投射亦然。对起点取到的同一个参数逐站归纳，再将它送入极限。 -/
theoremₛ Ili_result_d.basis_l (seg : Ili_interval_d T i t J)
    (lt : M.mem i t) (lim : M.IsLimitOrdinal t)
    (a : Ili_view_d k O P i U C u S θ) (basis : Ilc_basis_d k ω θ m a.2.2.1)
    {b : Ili_view_d k O P t Y B e V β} (result : Ili_result_d k ω J O G P i t m p Y B e V β b) :
    Ilc_basis_d k ω β m b.2.2.1 ∨ Ili_mismatch_d k ω T J O G R P m := by
  have hw := tree.omega
  have data := pred.indexed_l CM tree models root base empty
  have graph := tree.diagram
  have ord := graph.order
  haveₛ⟨H,pre,_,_,proj,f,_,_,_,edge,_,_,_,earlier,_,_,_,_,_,D,ρ,start,lev,px,gen⟩ := result
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := a.unique_l k start
  have it := graph.map_bound_l Z edge
  haveₛ⟨ia,ta⟩ := ord.bound _ _ it
  have ij := (seg _).mpr ⟨ord.refl _ ia,it⟩
  have tj := (seg _).mpr ⟨it,ord.refl _ ta⟩
  have all r (rj : M.mem r J) := ((seg _).mp rj).1
  have between : Itp_between_d T J i := fun {_ _} rj ih hr =>
    (seg _).mpr ⟨ih,ord.trans _ _ _ hr ((seg _).mp rj).2⟩
  have leg := data.leg_l Z pre b a ((pre _ _).mpr ⟨ij,lt,edge⟩)
  have degree := proj _ _ _ _ _ _ _ leg a.2.2.1 a.2.2.2
  apply Classical.or_iff_not_imp_right.mpr
  intro same n E τ su row tb bound
  haveₛ⟨D₀,σ,low,_⟩ := lev.prev_l hw su
  have obj := (degree (.inl su.predecessor_mem) low row).lower su.predecessor_mem
  have inside := data.object_inside_l Z a b edge low obj tb
  have small := (data.object_limit_l Z a b edge obj).mpr bound
  haveₛ⟨h,hx,names⟩ := basis n D₀ σ su low inside small
  have steps := (pred.track_l CM tree models root base empty ij all between a lev px gen
    su low small hx names lim.1 earlier).resolve_right same
  have cover := (tree.limits _ ta lim).covered_l Z graph ij between tj it lt
  have owner := data.limit_owner_l Z hw su.predecessor_mem a lev px gen low small hx
    ij all tj lt cover earlier steps
  haveₛ⟨_,_,_,y,other,_,arrow,hy,carried⟩ := (data.owner_l Z hw b).mp owner
  obtain ⟨rfl,rfl⟩ := row.unique_l Z hw (data.data_l Z ta b).2.2.2 other
  exact ⟨y,(data.map_l Z a b arrow).inject.1.output_mem_of_pairMember hy,carried⟩

end YesMetaZFC.SetTheory.LargeCardinal
