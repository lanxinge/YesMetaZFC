import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalModel
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRelativeImage

/-! # 逐点固定初段的模型公理
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e j d x a b A n D u E B K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z

theoremₛ ja_minus_separation_l (model : M.Models ZFCMinus) : Sep_schema_d M := by
  intro n φ e d
  have ax := model.2 _ (.separation φ) e.free
  exact (Axioms.Schema.separation_sat_iff_d e φ).mp
    ((Formula.satisfies_forallClosure_iff _ _).mp ax e.bound) d

include Z in
/-- 集合初等子层 D 在像层 E 中是一个集合，且旧集合上的幂集没有变化。
两个层都满足 ZFC，不要求整个映射的源或目标满足替代。 -/
theoremₛ Ra_delta_map_d.level_models_l (map : Ra_delta_map_d k X Y j)
    (hw : M.IsOmega ω) (od : M.IsOrdinal d) (ld : Ja_value_d A d D)
    (ob : M.IsOrdinal b) (le : Ja_value_d B b E)
    (wd : M.mem ω D) (inside : M.mem D E) (de : Rd_entry_d D E j)
    (fix : ∀ x, M.mem x D → Rd_entry_d x x j)
    (same : ∀ a, M.mem a D → ∀ u, M.mem u E → M.MemberSubset u a → M.mem u D) :
    ∃ nd ne, (rt_model_l D nd).Models ZFC ∧ (rt_model_l E ne).Models ZFC := by
  have td := ja_value_trans_l K ld
  have te := ja_value_trans_l K le
  have nd : Nonempty {x // M.mem x D} := ⟨⟨ω,wd⟩⟩
  have ne : Nonempty {x // M.mem x E} := ⟨⟨D,inside⟩⟩
  have minus := ja_level_model_l Z hw nd od ld wd
    (ja_initial_separation_l Z nd td ob le inside same)
    (map.collect_l k td te nd ne de inside fix)
  have top := map.models_l k td te nd ne de Z.1 minus
  have power := map.power_l k td te nd ne de inside fix (ja_minus_separation_l top) same
  have model := ZFCMinus.zfc_iff_l.mpr ⟨minus,power⟩
  exact ⟨nd,ne,model,map.models_l k td te nd ne de Z.1 model⟩

end YesMetaZFC.SetTheory.InnerModel
