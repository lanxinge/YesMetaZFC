import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyInterval

/-! # 整枝的复制图与共尾区间 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d γ f g P i x a b A V t : M.Domain}
variable {H F u α β E B J L Q T U W G O τ v y l : M.Domain}
variable {δ : M.Domain}
variable {F' G' H' J' O' P' Q' R' S' T' U' V' W' Y' b' c' δ' : M.Domain}

/-- 先在整枝上确定唯一的保基数图，再用同一张图对每个共尾区间检验次数。
完全初等性使用原语言中的内部公式码。 -/
structure Ilc_whole_d (l : M.Models KP) (ω α B O O' V F V' F' L τ : M.Domain) : Prop where
  terminal : ∃ c Y S e W Q H H', Rd_entry_d α c V ∧ Smem_d (kp_pair_l l) c Y S ∧
    Rd_entry_d α e V' ∧ Smem_d (kp_pair_l l) e W Q ∧
    (∀ i f, M.mem i α → (It_map_d F i α f ↔ Rd_entry_d i f H)) ∧
    (∀ i g, M.mem i α → (It_map_d F' i α g ↔ Rd_entry_d i g H')) ∧
    Ilc_between_d l H H' L Y W τ ∧ (∀ j, Ilc_between_d l H H' L Y W j → τ = j) ∧
    Ra_delta_map_d l Y W τ ∧ Ra_cards_d Y W τ ∧
    (Smap_d (kp_pair_l l) ω c e Y W τ ↔ Ilc_columns_d l B O O' L
      (fun a X b U j => Smap_d (kp_pair_l l) ω a b X U j))
  restrict : ∀ ⦃P P' Y A e S β W E b Q γ J J' H H'⦄,
    Ili_view_d l V P α Y A e S β → Ili_view_d l V' P' α W E b Q γ →
    Ili_prefix_d J F α H → Ili_prefix_d J' F' α H' →
    Ilc_total_d H P H' P' L → Ilc_map_d l H P H' P' L Y W τ

theoremₛ Ilc_parallel_d.raw_on_l {l : M.Models KP}
    (sync : Ilc_parallel_d l ω α T O G R T' O' G' R' L) (sub : M.MemberSubset B α) :
    Ilc_raw_d l B O G B O' G' L := by
  have full := sync.raw
  exact ⟨fun i ib => full.total i (sub _ ib),
    fun {_ _ _} ib link => sync.index link ▸ ib,
    fun {_ _ _ _ _ _ _ _ _} ib => full.maps (sub _ ib),
    fun {_ _ _ _ _ _ _} ib rb => full.squares (sub _ ib) (sub _ rb)⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable (src : It_tree_d Z ω c α T O G R)
    (dst : It_tree_d Z ω c' α T' O' G' R')
    (sync : Ilc_parallel_d k ω α T O G R T' O' G' R' L)
    (left : It_limit_extension_d Z ω c α T O G R B δ U V F)
    (right : It_limit_extension_d Z ω c' α T' O' G' R' B δ' U' V' F')
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
    (targets : ∀ i e, Rd_entry_d i e O' → It_mem_d I e)
include Z src dst models targets sync left right

/-- 整枝的有界图在任何正次数检验之前就已确定。 -/
theoremₛ Ilc_parallel_d.whole_l (branch : It_branch_d α T B) :
    ∃ τ, Ilc_whole_d k ω α B O O' V F V' F' L τ := by
  have sub := branch.subset
  have raw := sync.raw_on_l sub
  haveₛ⟨_,_,_,_,_,_,a,Y,S,J,_,_,_,my,ty,one,tip,legs⟩ := left.limit
  haveₛ⟨_,_,_,_,_,_,b,W,Q,J',_,_,_,mw,tw,two,tip',legs'⟩ := right.limit
  haveₛ⟨τ,map,unique,iff,tests⟩ :=
    raw.induced_l Z src.omega src.diagram dst.diagram branch sub one two
  haveₛ⟨small,cards⟩ := tests (fun i d _ => models i d) (fun i d _ => targets i d) my ty mw tw
  have ay := (tip α a).mpr (.inr ⟨rfl,rfl⟩)
  have bw := (tip' α b).mpr (.inr ⟨rfl,rfl⟩)
  refine ⟨τ,⟨a,Y,S,b,W,Q,J,J',ay,my,bw,mw,legs,legs',map,unique,
    small.mpr (fun {_ _ _ _ _ _ _ _ _} ib l ic x te u => (sync.vertical (sub _ ib) l ic x te u).1),
    cards.mpr (fun {_ _ _ _ _ _ _ _ _} ib l ic x te u => (sync.vertical (sub _ ib) l ic x te u).2),iff⟩,?_⟩
  intro P P' Y' A e S' β W' E b' Q' γ _ _ _ _ x y pre post total
  haveₛ⟨_,family⟩ := left.tree.diagram.family_l Z
  haveₛ⟨_,family'⟩ := right.tree.diagram.family_l Z
  obtain rfl := Z.1.eq_of_same_members Y' Y fun v => (x.1 v).trans (ep_at_read_l family ay my.1.1)
  obtain rfl := Z.1.eq_of_same_members W' W fun v => (y.1 v).trans (ep_at_read_l family' bw mw.1.1)
  refine ⟨total,map.graph,?_⟩
  intro i _ _ f t _ _ g j cell _ _ _ _ xy xu uw
  haveₛ⟨_,ia,fi⟩ := (pre i f).mp cell.1.1
  haveₛ⟨_,ta,tg⟩ := (post t g).mp cell.2.1.1
  exact map.commute cell.2.2.1 ((legs _ _ ia).mp fi) ((legs' _ _ ta).mp tg) xy xu uw

end YesMetaZFC.SetTheory.LargeCardinal
