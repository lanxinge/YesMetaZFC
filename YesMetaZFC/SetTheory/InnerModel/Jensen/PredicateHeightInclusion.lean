import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateInternalCardinal

/-! # 相同谓词初段上的内部基数保持
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y γ f P i x a A h H p β μ E B L N K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 较高层只要有低层的序数高度为元素，就已包含整个低层。
允许层号 a 和序数高度 L 不相等。 -/
theoremₛ Ra_height_d.inside_l (oa : M.IsOrdinal a) (lx : Ja_value_d B a X)
    (ol : M.IsOrdinal L) (ht : Ra_height_d L X) (og : M.IsOrdinal γ)
    (ln : Ja_value_d B γ N) (inside : M.mem L N) : M.mem a γ ∧ M.mem X N := by
  have no (ga : M.MemberSubset γ a) : False :=
    KP.mem_irrefl_d k L ((ht L).mpr ⟨ja_value_mono_l K ga ln lx _ inside,ol⟩)
  rcases KP.ordinal_trichotomy_l k oa og with eq | lt | gt
  · exact (no (eq ▸ fun _ h => h)).elim
  · exact ⟨lt,ja_value_mem_l K lt lx ln⟩
  exact (no (oa.transitive _ gt)).elim

/-- 两层在新基数 μ 以下有相同谓词时，后层不能把前层中 μ 以下的基数压小。
后层的任意压缩图都是高度 μ 的层中一个旧乘积的子集。 -/
theoremₛ Ra_card_d.preserved_l (hw : M.IsOmega ω)
    (og : M.IsOrdinal γ) (ln : Ja_value_d B γ N) (mn : M.mem μ N)
    (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y) (acc : Ra_acceptable_d k A β)
    (wm : M.mem ω μ) (card : Ra_card_d μ Y)
    (le : Ja_value_d B μ E) (same : ∀ x, M.mem x E → (M.mem x B ↔ M.mem x A))
    (lm : M.mem L μ) (old : Ra_card_d L N) : Ra_card_d L Y := by
  have om := card.2.1
  haveₛ⟨a,H,ab,lim,lh,ht⟩ := card.level_l Z hw ob ly wm
  have am : M.MemberSubset a μ := fun i ia =>
    (ht _).mpr ⟨ja_value_ordinals_l K lim.1 lh i ia,lim.1.mem ia⟩
  have he := ja_value_mono_l K am lh (ja_value_congr_l K om le same)
  have local' := ja_value_congr_l K lim.1 lh (B := B) fun x h => (same x (he x h)).symm
  haveₛ⟨_,hn⟩ := ht.inside_l Z lim.1 local' om og ln mn
  refine ⟨ja_value_trans_l K ly _ card.1 _ lm,old.2.1,?_⟩
  rintro i il ⟨f,fy,inj⟩
  haveₛ⟨P,ph,prod⟩ := ja_prod_l k (ja_value_closed_l K lim.1 lh).1
    ((ht _).mp lm).1 ((ht _).mp (om.transitive _ lm _ il)).1
  have fh := card.subset_l Z hw ob ly ab lim lh ht acc ph fy (fun p h => (prod p).mpr (inj.1.1 p h))
  exact old.2.2 _ il ⟨f,ja_value_trans_l K ln _ hn _ fh,inj⟩

end YesMetaZFC.SetTheory.InnerModel
