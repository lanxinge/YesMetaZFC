import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyFormula
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockDegreeLifting

/-! # 两段成功迭代间的正次数复制与基数保持
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ f g P P' i x a b r A V t h : M.Domain}
variable {H D F p u α β m E B J L Q s T U W G N X' H' U' A' : M.Domain}
variable {i' ρ σ π ν θ G' C' p' K O C J' O' t' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (left : Ild_limit_d k G H P Y B) (right : Ild_limit_d k G' H' P' W E)
include Z left right
variable (start : Ild_leg_d H P i X A f)
    (sy : Spred_d I e Y B S) (sw : Spred_d I b W E Q)
include start sy sw

/-- 站间只要求有界初等性和该行真表传递。基数保持在极限处由同一行的
非空查询恢复，因而没有作为每个方块的额外输入。 -/
theoremₛ Ilc_map_d.positive_l (hw : M.IsOmega ω)
    (hy : Ra_height_d β Y) (hw' : Ra_height_d γ W)
    (src : Rth_level_d k ω e Y β m D ρ) (dst : Rth_level_d k ω b W γ m V σ)
    (lim : M.IsLimitOrdinal ρ) (ys : Ild_tower_d k ω H P m e Y β)
    (ws : Ild_tower_d k ω H' P' m b W γ) (map : Ilc_map_d k H P H' P' L Y W π)
    (small : ∀ ⦃r X' A' h t U C g j⦄, Ilc_cell_d H P H' P' L r X' A' h t U C g j →
      ∃ c R u F, ∃ sx : Spred_d I c X' A' R, ∃ su : Spred_d I u U C F,
        Spred_s0map_d I c R u F j sx.1 su.1)
    (lifts : Ilc_lifts_d k ω H P H' P' L m) :
    Rth_lift_d π D ρ V σ ∧ Spred_s1map_d I e S b Q π sy.1 sw.1 ∧ Ra_cards_d Y W π := by
  have low := map.bounded_l Z left right start sy sw small
  haveₛ⟨tabs,exact',_⟩ := ys _ (.inr rfl) _ _ src
  haveₛ⟨tables,precise,_⟩ := ws _ (.inr rfl) _ _ dst
  have lift := (map.lift_iff_l Z left right hw src.unfold_l.1 start tabs exact' tables precise).mpr lifts
  haveₛ⟨x,xr⟩ := lim.2.1
  haveₛ⟨a,ar,xa⟩ := lim.2.2 x xr
  have full := lift.elementary_l Z hw left.level right.level sy sw (left.level.closed_l K)
    (right.level.closed_l K) hy hw' low src dst ar xa
  haveₛ⟨_,_,ly⟩ := left.level
  haveₛ⟨_,_,lw⟩ := right.level
  have emb : Spred_s1_emb_d I Y B W E π := ⟨e,S,b,Q,sy,sw,full⟩
  exact ⟨lift,full,emb.cards_l Z (ja_value_trans_l K ly) (ja_value_trans_l K lw)⟩

omit left right start sy sw in
/-- 从两条已计算的实际树段读取原投影族。给定站间复制表后，
一次得到唯一的极限复制图、原次数的真例传递和基数保持。 -/
theoremₛ Ili_result_d.copy_l (hw : M.IsOmega ω) (tree : Ili_tree_d k ω α T O G P)
    (ij : M.mem i J) (it : M.mem i t)
    {dest : Ili_view_d k O P t Y B e S β} {target : Ili_view_d k O' P' t' W E b Q γ}
    (src : Ili_result_d k ω J O G P i t m p Y B e S β dest)
    (dst : Ili_result_d k ω J' O' G' P' i' t' m p' W E b Q γ target) :
    ∃ H H' D ρ V σ, Ili_prefix_d J G t H ∧ Ili_prefix_d J' G' t' H' ∧
      Rth_level_d k ω e Y β m D ρ ∧ Rth_level_d k ω b W γ m V σ ∧
      ∀ L, Ilc_total_d H P H' P' L → Ilc_squares_d G H P G' H' P' L →
        (∀ ⦃r U C h s U' C' g j⦄, Ilc_cell_d H P H' P' L r U C h s U' C' g j →
          ∃ c R u F, ∃ a : Spred_d I c U C R, ∃ d : Spred_d I u U' C' F,
            Spred_s0map_d I c R u F j a.1 d.1) →
        Ilc_lifts_d k ω H P H' P' L m →
        ∃ π, Ilc_map_d k H P H' P' L Y W π ∧
          (∀ h, Ilc_map_d k H P H' P' L Y W h → π = h) ∧
          Rth_lift_d π D ρ V σ ∧ Spred_s1map_d I e S b Q π dest.2.2.1.1 target.2.2.1.1 ∧
          Ra_cards_d Y W π := by
  haveₛ⟨H,pre,sys,ys,proj,f,D,ρ,_,edge,lev,_⟩ := src
  haveₛ⟨H',pre',out,ws,_,_,V,σ,_,_,row,_⟩ := dst
  have ia := (tree.graph.order.bound _ _ (tree.graph.map_bound_l Z edge)).1
  haveₛ⟨X,A,c,R,θ,a⟩ := tree.view_l Z ia
  have first := tree.leg_l Z pre dest a ((pre _ _).mpr ⟨ij,it,edge⟩)
  haveₛ⟨_,⟨_,_,lx⟩,_,ot⟩ := tree.data_l Z ia a
  haveₛ⟨_,_,ly⟩ := sys.level
  haveₛ⟨N,ν,lo⟩ := rth_level_exists_l Z hw ot c X m lev.unfold_l.1
  have degree := proj _ _ _ _ _ _ _ first a.2.2.1 a.2.2.2
  haveₛ⟨bound,img,_⟩ := (degree (.inr rfl) lo lev).upper rfl
  have lim := ili_image_limit_l Z (ja_value_trans_l K lx) (ja_value_trans_l K ly)
    (sys.leg first).2 (lo.bound_subset_l a.2.2.2 ot) bound img
  refine ⟨H,H',D,ρ,V,σ,pre,pre',lev,row,fun L total sq small lifts => ?_⟩
  haveₛ⟨π,map⟩ := sq.induce_l Z sys out tree.graph pre first total
  exact ⟨π,map,fun _ => map.unique_l Z sys first,
    map.positive_l Z sys out first dest.2.2.1 target.2.2.1 hw dest.2.2.2 target.2.2.2
      lev row lim ys ws small lifts⟩

end YesMetaZFC.SetTheory.LargeCardinal
