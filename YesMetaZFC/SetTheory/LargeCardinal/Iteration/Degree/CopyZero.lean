import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Degree.CopyCancellation

/-! # 任意站号复制表上的零次判据 -/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d g P i a b t h H D α β : M.Domain}
variable {B L Q T U W G π O : M.Domain}
variable {G' H' O' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (one : It_diagram_d I ω α T O G) (two : It_diagram_d I ω β U O' G')
    (branch : It_branch_d α T B) (ds : M.MemberSubset D β)
    (left : It_cone_d I ω B O G c Y S H) (right : It_cone_d I ω D O' G' e W Q H')
    (raw : Ilc_raw_d k B O G D O' G' L)
include Z hw one two branch ds left right raw

/-- 两边只有真实传递呈示就足够，不要求投射、生成参数或 Jensen 层。
零次的两个条件各自与逐站检验等价。 -/
theoremₛ Ilc_raw_d.zero_l
    (out : It_realizer_d Z B O G W Q P) (rows : ∀ i h, Rd_entry_d i h P ↔ M.mem i B ∧ Ilc_row_d L H' i h)
    (map : It_factor_d k H P Y W π)
    (models : ∀ i d, M.mem i B → Rd_entry_d i d O → It_mem_d I d)
    (targets : ∀ t b, M.mem t D → Rd_entry_d t b O' → It_mem_d I b)
    (my : Smem_d I c Y S) (ty : M.TransitiveSet Y)
    (mw : Smem_d I e W Q) (tw : M.TransitiveSet W) :
    (Ra_delta_map_d k Y W π ↔ Ilc_columns_d k B O O' L (fun _ X _ Y j => Ra_delta_map_d k X Y j)) ∧
      (Ra_cards_d Y W π ↔ Ilc_columns_d k B O O' L (fun _ X _ Y j => Ra_cards_d X Y j)) := by
  have literal {i h a X R} (hi : Rd_entry_d i h P) (ic : Rd_entry_d i a O) (mx : Smdl_d I a X R) :
      Smem_d I a X R := by
    haveₛ⟨_,_,code,_⟩ := models _ _ ((rows _ _).mp hi).1 ic
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx code.1
    exact code
  have after {t b X R g} (te : Rd_entry_d t b O') (mx : Smdl_d I b X R) (tg : Rd_entry_d t g H') :
      M.TransitiveSet X ∧ Ra_delta_map_d k X W g ∧ Ra_cards_d X W g := by
    haveₛ⟨_,_,code,tx⟩ := targets _ _ ((right.domain _).mpr ⟨_,tg⟩) te
    obtain ⟨rfl,rfl⟩ := smdl_unique_l I mx code.1
    exact ⟨tx,Smap_d.pure_cards_l Z hw tx tw code mw (right.elementary _ _ _ _ _ tg te mx)⟩
  have delta := raw.columns_l Z one two branch.subset ds right hw rows
    (fun _ X _ Y j => Ra_delta_map_d k X Y j) (by
      intro _ _ _ _ _ _ _ _ _ te mx tg rel fn comp
      exact ra_delta_post_l Z (after te mx tg).2.1 fn comp rel)
  have cards := raw.columns_l Z one two branch.subset ds right hw rows
    (fun _ X _ Y j => Ra_cards_d X Y j) (by
      intro _ _ _ _ _ _ _ _ _ te mx tg _ fn comp
      haveₛ⟨tx,leg,keep⟩ := after te mx tg
      exact ra_cards_post_l Z leg fn comp tx keep)
  refine ⟨(map.bounded_iff_l Z one branch left out hw models my ty).trans (Iff.trans ?_ delta),
    (map.cards_iff_l Z one branch left out hw models my ty).trans (Iff.trans ?_ cards)⟩
  all_goals
    constructor
    · intro ok _ _ _ _ _ hi ic mx
      exact ok hi ic (literal hi ic mx)
    intro ok _ _ _ _ _ hi ic mx
    exact ok hi ic mx.1

end YesMetaZFC.SetTheory.LargeCardinal
