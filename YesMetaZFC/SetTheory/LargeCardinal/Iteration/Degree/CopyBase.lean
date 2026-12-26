import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyZero

/-! # 零次和完全初等复制的统一极限图 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e S j d f g P i x a b t h H D u : M.Domain}
variable {α β B L Q T U W G π O τ y w l : M.Domain}
variable {G' H' O' : M.Domain}

/-- 未要求次数或带谓词结构的极限复制。 -/
structure Ilc_between_d (l : M.Models KP) (H H' L Y W π : M.Domain) : Prop where
  graph : M.IsSetFunctionFromTo (kp_pair_l l) π Y W
  commute : ∀ ⦃i t j f g x y u w⦄, Ilc_link_d L i t j →
    Rd_entry_d i f H → Rd_entry_d t g H' → Rd_entry_d x y f →
    Rd_entry_d x u j → Rd_entry_d u w g → Rd_entry_d y w π

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (one : It_diagram_d I ω α T O G) (two : It_diagram_d I ω β U O' G')
    (branch : It_branch_d α T B) (ds : M.MemberSubset D β)
    (left : It_cone_d I ω B O G c Y S H) (right : It_cone_d I ω D O' G' e W Q H')
    (raw : Ilc_raw_d k B O G D O' G' L)
include Z hw one two branch ds left right raw

omit hw one two branch ds right raw in
/-- 按站取复合与逐方块交换给出同一张图。 -/
theoremₛ ilc_between_iff_l
    (rows : ∀ i h, Rd_entry_d i h P ↔ M.mem i B ∧ Ilc_row_d L H' i h)
    (domain : M.IsDomainOf I B P) :
    Ilc_between_d k H H' L Y W π ↔ It_factor_d k H P Y W π := by
  constructor
  · intro map
    refine ⟨map.graph,?_⟩
    intro i f h x y w fi hi xy xw
    haveₛ⟨_,_,_,_,link,tg,xu,uw⟩ := (((rows _ _).mp hi).2.read_l k).mp xw
    exact map.commute link fi tg xy xu uw
  intro map
  refine ⟨map.graph,?_⟩
  intro i t j f g x y u w link fi tg xy xu uw
  haveₛ⟨_,hi⟩ := (domain _).mp ((left.domain _).mpr ⟨_,fi⟩)
  exact map.commute fi hi xy ((((rows _ _).mp hi).2.read_l k).mpr ⟨_,_,_,_,link,tg,xu,uw⟩)

/-- 原始交换方块决定唯一的极限图。完全初等性直接检验所有内部公式。
在传递呈示下，有界初等性和内基数保持也分别等价于逐站检验。
源枝与目标枝不必同长，站间对应也不必单值。 -/
theoremₛ Ilc_raw_d.induced_l :
    ∃ π, Ilc_between_d k H H' L Y W π ∧
      (∀ τ, Ilc_between_d k H H' L Y W τ → π = τ) ∧
      (Smap_d I ω c e Y W π ↔ Ilc_columns_d k B O O' L (fun a X b Y j => Smap_d I ω a b X Y j)) ∧
      ((∀ i d, M.mem i B → Rd_entry_d i d O → It_mem_d I d) →
        (∀ t b, M.mem t D → Rd_entry_d t b O' → It_mem_d I b) →
        Smem_d I c Y S → M.TransitiveSet Y → Smem_d I e W Q → M.TransitiveSet W →
        (Ra_delta_map_d k Y W π ↔ Ilc_columns_d k B O O' L (fun _ X _ Y j => Ra_delta_map_d k X Y j)) ∧
        (Ra_cards_d Y W π ↔ Ilc_columns_d k B O O' L (fun _ X _ Y j => Ra_cards_d X Y j))) := by
  haveₛ⟨P,out,rows⟩ := raw.pull_l Z one two branch.subset ds (right.toIt_embedding_d.realizer_l Z hw)
  haveₛ⟨π,map,unique⟩ := out.factor_l Z one branch left
  have spec (τ) := ilc_between_iff_l Z left rows out.domain (W := W) (π := τ)
  exact ⟨π,(spec π).mpr map,(fun τ alt => unique τ ((spec τ).mp alt)),
    (map.elementary_iff_l Z one branch left out hw right.model).trans
      (raw.full_l Z one two branch.subset ds right hw rows out),
    raw.zero_l Z hw one two branch ds left right out rows map⟩

end YesMetaZFC.SetTheory.LargeCardinal
