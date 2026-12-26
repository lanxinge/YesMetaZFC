import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyEdge

/-! # 真表失败的具体操作与越界坐标 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R d f g P i x a b r A V t h H D F : M.Domain}
variable {p u α β m E B L Q s T U W G N ρ σ π O : M.Domain}
variable {C τ v q y l δ κ : M.Domain}
variable {D' F' G' H' N' O' P' R' T' a' b' d' i' u' α' β' κ' : M.Domain}

/-- 给定相邻站的两张复制图，逐一列出实际后继不能配对的原因。
目标可能没有直达这两站的操作。若有，给出越界的临界点或单个支撑坐标。 -/
def Ilc_obstacle_d (l : M.Models KP) (ω T O G R P d κ s v π τ : M.Domain) : Prop :=
  (¬ ∃ Y B V E g δ κ' F, Itp_edge_d l ω T O G R P s v Y B V E g δ κ' F) ∨
    ∃ Y B V E g δ κ' F, Itp_edge_d l ω T O G R P s v Y B V E g δ κ' F ∧
      ((∃ d', Rd_entry_d d d' π ∧ M.mem d' δ) ∨
        ∃ x y, M.mem x κ ∧ Rd_entry_d x y τ ∧ ¬ M.mem y κ')

/-- 具体的坏箭头保存一条低界真理论。其像或者界过高，或者整表已不正确。 -/
def Ilc_miss_d (l : M.Models KP) (ω O P O' P' m t v τ : M.Domain) : Prop :=
  ∃ U C u H β V E u' H' β' D ρ D' σ, Ili_view_d l O P t U C u H β ∧
    Ili_view_d l O' P' v V E u' H' β' ∧
    Rth_level_d l ω u U β m D ρ ∧ Rth_level_d l ω u' V β' m D' σ ∧
    ∃ a b p q Q W, Rd_entry_d a b τ ∧ Rd_entry_d p q τ ∧ Rd_entry_d Q W τ ∧
      M.mem a ρ ∧ Rth_at_d D a p Q ∧ ¬ (M.mem b σ ∧ Rth_at_d D' b q W)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
    (one : Ili_tree_d k ω α T O G P) (two : Ili_tree_d k ω α' T' O' G' P')
    (src : Ilc_path_d k ω m T N O G P i) (dst : Ilc_path_d k ω m T' N' O' G' P' i')
    (raw : Ilc_raw_d k N O G N' O' G' L)
    (small : Ilc_small_d k O P O' P' N L)
    (old : ¬ Ili_mismatch_d k ω T N O G R P m)
    (new : ¬ Ili_mismatch_d k ω T' N' O' G' R' P' m)
include Z hw one two src dst raw small old new

/-- 对每一种前驱选择都能指出相同失败见证所迫出的不相容性。 -/
theoremₛ Ilc_miss_d.obstacle_l (rn : M.mem r N) (tn : M.mem t N)
    (left : Ilc_link_d L r s π) (right : Ilc_link_d L t v τ)
    (edge : Itp_edge_d k ω T O G R P r t X A U C f d κ F)
    (before : Ilc_good_d k ω O P O' P' L m r) (miss : Ilc_miss_d k ω O P O' P' m t v τ) :
    Ilc_obstacle_d k ω T' O' G' R' P' d κ s v π τ := by
  apply Classical.or_iff_not_imp_left.mpr
  intro yes
  haveₛ⟨Y,B,V,E,g,δ,κ',F',edge'⟩ := Classical.not_not.mp yes
  refine ⟨Y,B,V,E,g,δ,κ',F',edge',?_⟩
  have sn := raw.index rn left
  have vn := raw.index tn right
  have ra := src.inside_l Z one rn
  have sa := dst.inside_l Z two sn
  haveₛ⟨_,_,_,_,_,a⟩ := one.view_l Z ra
  haveₛ⟨_,_,_,_,_,a'⟩ := two.view_l Z sa
  obtain ⟨rfl,rfl⟩ := edge.source.unique_l k (one.data_l Z ra a).1
  obtain ⟨rfl,rfl⟩ := edge'.source.unique_l k (two.data_l Z sa a').1
  have map := small rn left a a'
  haveₛ⟨_,crit,_⟩ := edge.action.critical
  haveₛ⟨_,crit',_⟩ := edge'.action.critical
  have od := crit.ordinal
  haveₛ⟨d',_,dd⟩ := map.inject.1.2.2 _ (edge.action.map.inject.1.input_mem_of_pairMember crit.image)
  have od' : M.IsOrdinal d' := by
    transferₛ from od via map.delta using [dd,k,KP.ord0_delta_l] reading KP.ord0_sat_l
  have sub : M.MemberSubset δ d' ∨ M.mem d' δ := by
    rcases KP.ordinal_trichotomy_l k crit'.ordinal od' with rfl | lt | gt
    · exact .inl fun _ h => h
    · exact .inl (od'.transitive _ lt)
    exact .inr gt
  rcases sub with sub | gt
  case inr => exact .inl ⟨d',dd,gt⟩
  right
  refine Classical.byContradiction fun no => ?_
  have bound x y (xk : M.mem x κ) (xy : Rd_entry_d x y τ) : M.mem y κ' :=
    Classical.byContradiction fun bad => no ⟨x,y,xk,xy,bad⟩
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,b,b',lo,hi,_,_,_,_,_,_,ab,pq,qw,ar,hit,fail⟩ := miss
  obtain ⟨rfl,rfl⟩ := edge.target.unique_l k (one.data_l Z (src.inside_l Z one tn) b).1
  obtain ⟨rfl,rfl⟩ := edge'.target.unique_l k (two.data_l Z (dst.inside_l Z two vn) b').1
  have lift := raw.next_l Z hw one two src dst small old new rn tn left right edge edge' dd sub bound before b b' lo hi
  exact fail (lift _ _ _ _ _ _ ab pq qw ⟨ar,hit⟩)

end YesMetaZFC.SetTheory.LargeCardinal
