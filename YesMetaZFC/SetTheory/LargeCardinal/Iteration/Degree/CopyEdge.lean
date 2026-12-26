import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyCovered

/-! # 实际后继处复制真表的两项界比较 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R d f g P i x a b r A V t H D F : M.Domain}
variable {u α β m E B L Q s T U G N ρ σ π θ O C : M.Domain}
variable {τ v y δ κ : M.Domain}
variable {D' F' G' H' N' O' P' R' T' a' b' d' i' u' α' β' κ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 若区间内没有次数不符的操作，从一条实际边直接读出相同端点的正次数作用。 -/
theoremₛ Itp_edge_d.action_l
    (old : ¬ Ili_mismatch_d k ω T N O G R P m)
    (rn : M.mem r N) (tn : M.mem t N) (edge : Itp_edge_d k ω T O G R P r t X A U C f d κ F)
    (a : Ili_view_d k O P r X A c Q θ) (b : Ili_view_d k O P t U C u H β) :
    Ili_action_d k ω θ m c X A Q d κ F U u C H f := by
  exact Classical.byContradiction fun no => old
    ⟨r,t,X,A,U,C,f,d,κ,F,c,Q,θ,u,H,β,rn,tn,edge,a,b,no⟩

variable (hw : M.IsOmega ω)
    (one : Ili_tree_d k ω α T O G P) (two : Ili_tree_d k ω α' T' O' G' P')
    (src : Ilc_path_d k ω m T N O G P i) (dst : Ilc_path_d k ω m T' N' O' G' P' i')
    (raw : Ilc_raw_d k N O G N' O' G' L)
    (small : Ilc_small_d k O P O' P' N L)
    (old : ¬ Ili_mismatch_d k ω T N O G R P m)
    (new : ¬ Ili_mismatch_d k ω T' N' O' G' R' P' m)
include Z hw one two src dst raw small old new

/-- 只核对输入界与支撑界两项比较，正次数移位的唯一性就能认回原有的边。 -/
theoremₛ Ilc_raw_d.next_l (rn : M.mem r N) (tn : M.mem t N)
    (left : Ilc_link_d L r s π) (right : Ilc_link_d L t v τ)
    (edge : Itp_edge_d k ω T O G R P r t X A U C f d κ F)
    (edge' : Itp_edge_d k ω T' O' G' R' P' s v Y B V E g δ κ' F')
    (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (bound : ∀ x y, M.mem x κ → Rd_entry_d x y τ → M.mem y κ')
    (before : Ilc_good_d k ω O P O' P' L m r)
    (b : Ili_view_d k O P t U C u H β) (b' : Ili_view_d k O' P' v V E u' H' β')
    (lo : Rth_level_d k ω u U β m D ρ) (hi : Rth_level_d k ω u' V β' m D' σ) :
    Rth_lift_d τ D ρ D' σ := by
  have sn := raw.index rn left
  have vn := raw.index tn right
  have ra := src.inside_l Z one rn
  have sa := dst.inside_l Z two sn
  haveₛ⟨_,_,_,_,_,a⟩ := one.view_l Z ra
  haveₛ⟨_,_,_,_,_,a'⟩ := two.view_l Z sa
  obtain ⟨rfl,rfl⟩ := edge.source.unique_l k (one.data_l Z ra a).1
  obtain ⟨rfl,rfl⟩ := edge'.source.unique_l k (two.data_l Z sa a').1
  have act := edge.action_l Z old rn tn a b
  have act' := edge'.action_l Z new sn vn a' b'
  haveₛ⟨_,stage⟩ := raw.stage_l Z hw one two src dst small rn left a a' lo.unfold_l.1 before
  haveₛ⟨_,arrow,comm⟩ := raw.squares rn tn left right edge.map
  obtain rfl := two.graph.map_unique_l Z edge'.map arrow
  haveₛ⟨_,_,_,_,_,next,_⟩ := stage.square_l Z b.2.2.1 b'.2.2.1 act act' edge.action edge'.action
    (small tn right b b') comm dd sub bound
  haveₛ⟨_,_,_,_,row,row',lift,_⟩ := next.data
  have ot := (one.data_l Z (src.inside_l Z one tn) b).2.2.2
  have ov := (two.data_l Z (dst.inside_l Z two vn) b').2.2.2
  obtain rfl := Z.1.eq_of_same_members _ _ fun x => (next.source x).trans (b.2.2.2 x).symm
  obtain rfl := Z.1.eq_of_same_members _ _ fun x => (next.target x).trans (b'.2.2.2 x).symm
  obtain ⟨rfl,rfl⟩ := row.unique_l Z hw ot lo
  obtain ⟨rfl,rfl⟩ := row'.unique_l Z hw ov hi
  exact lift

end YesMetaZFC.SetTheory.LargeCardinal
