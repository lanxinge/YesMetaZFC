import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Realization
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportWellFounded

/-! # 单种子的任意序数长良基超幂
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d P x F α J U G ℓ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include CM in
/-- 不迭代当前活动行。一次构造任意序数长度的有限支撑超幂，
在实际支撑商上应用共同赋值和已有的有界 Łoś 定理。 -/
theoremₛ Eo_seed_d.ultrapower_l (hw : M.IsOmega ω) (od : M.IsOrdinal d)
    (ne : ∃ x, M.mem x d) (oa : M.IsOrdinal α) (lx : InnerModel.Ja_value_d P α X)
    (dx : M.mem d X) (base : Eo_seed_d I ω d X U) (ol : M.IsOrdinal ℓ) :
    ∃ F G R Y J j, Eo_family_d k ω d ℓ X U F ∧ Ew_raw_d ω d ℓ X X F G R ∧
      Wc_map_d G R Y J ∧ Ew_diag_d d ℓ J j ∧ Ra_delta_map_d k X Y j ∧ Ra_cofinal_d Y j := by
  haveₛ⟨F,fam⟩ := base.family_l CM hw od ol oa lx dx ne
  haveₛ⟨G,R,raw⟩ := ew_raw_l Z hw d ℓ X X F
  have wf := raw.wf_of_joint_l Z hw (ZFC.dc_l I CM hw) (fam.realize_l CM hw ol base.sample)
  haveₛ⟨Y,J,col⟩ := wc_map_exists_l Z wf
  haveₛ⟨j,diag,emb,co⟩ := raw.embedding_l Z hw oa lx dx fam.source col
  exact ⟨F,G,R,Y,J,j,fam,raw,col,diag,emb,co⟩

end YesMetaZFC.SetTheory.LargeCardinal
