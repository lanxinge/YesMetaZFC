import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyAlignment
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyTable

/-! # 同序复制在极限延伸上的旧站 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j γ f g P i x a b r A V t : M.Domain}
variable {h F u α E B J L Q s T U G N θ O y δ : M.Domain}
variable {F' G' J' O' P' R' T' U' V' c' δ' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (src : It_tree_d Z ω c α T O G R)
    (dst : It_tree_d Z ω c' α T' O' G' R')
    (sync : Ilc_parallel_d k ω α T O G R T' O' G' R' L)
    (left : It_limit_extension_d Z ω c α T O G R B δ U V F)
    (right : It_limit_extension_d Z ω c' α T' O' G' R' B δ' U' V' F')
include Z sync left right

theoremₛ Ilc_parallel_d.same_order_l (r t : M.Domain) : Rd_entry_d r t U ↔ Rd_entry_d r t U' := by
  rw [left.order,right.order,sync.order]

theoremₛ Ilc_parallel_d.interval_l (seg : Ili_interval_d U i α J) (other : Ili_interval_d U' i α J') :
    J = J' := by
  have same := sync.same_order_l Z left right
  exact Z.1.eq_of_same_members J J' fun r =>
    (seg r).trans ((and_congr (same i r) (same r α)).trans (other r).symm)

include src dst

/-- 旧站的有界初等性和交换图都保留在新树中，与重算后的谓词无关。 -/
theoremₛ Ilc_parallel_d.copy_data_l :
    ∀ N, M.MemberSubset N α → Ilc_raw_d k N V F N V' F' L ∧
        ∀ P P', Ilc_small_d k V P V' P' N L := by
  have graph := src.diagram
  have raw := sync.raw
  have keep := left.prefix_l Z
  have keep' := right.prefix_l Z
  have back r e (ra : M.mem r α) (re : Rd_entry_d r e V) : Rd_entry_d r e O := by
    haveₛ⟨b,rb⟩ := (graph.model_domain _).mp ra
    exact left.tree.diagram.model_function.2 _ _ _ (keep.models _ _ rb) re ▸ rb
  have forth r e (ra : M.mem r α) (re : Rd_entry_d r e V') : Rd_entry_d r e O' := by
    haveₛ⟨b,rb⟩ := (dst.diagram.model_domain _).mp ra
    exact right.tree.diagram.model_function.2 _ _ _ (keep'.models _ _ rb) re ▸ rb
  refine fun N sub => ⟨⟨fun r rn => raw.total _ (sub _ rn),?_,?_,?_⟩,?_⟩
  · intro r s j rn link
    exact sync.index link ▸ rn
  · intro r s j a X Q b Y S rn link rc mx se my
    have ra := sub _ rn
    exact raw.maps ra link (back _ _ ra rc) mx (forth _ _ (raw.index ra link) se) my
  · intro r s j t u h f rn tn mark next edge
    have ta := sub _ tn
    haveₛ⟨g,arrow,square⟩ := raw.squares (sub _ rn) ta mark next ((left.old_maps _ _ _ ta).mp edge)
    exact ⟨g,(right.old_maps _ _ _ (raw.index ta next)).mpr arrow,square⟩
  intro P P' r s j X A a Q θ Y E b S γ rn link x y
  have ra := sub _ rn
  haveₛ⟨_,_,_,rc,mx⟩ := graph.model_l Z ra
  haveₛ⟨_,_,_,se,my⟩ := dst.diagram.model_l Z (raw.index ra link)
  haveₛ⟨_,family⟩ := left.tree.diagram.family_l Z
  haveₛ⟨_,family'⟩ := right.tree.diagram.family_l Z
  obtain rfl := Z.1.eq_of_same_members X _ fun r =>
    (x.1 r).trans (ep_at_read_l family (keep.models _ _ rc) mx.1)
  obtain rfl := Z.1.eq_of_same_members Y _ fun r =>
    (y.1 r).trans (ep_at_read_l family' (keep'.models _ _ se) my.1)
  exact (sync.vertical ra link rc mx se my).1

end YesMetaZFC.SetTheory.LargeCardinal
