import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.HeightTransfer
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Ultrapower
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.SmallImage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Height

/-! # 可数完备的活动行与临界点层的完整反射
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y R j d d' P x b A V h D F α χ m E B J L U : M.Domain}
variable {G σ ℓ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

include CM in
/-- 在外部取 ℓ 为 d 的 Hartogs 数。一次有限支撑超幂把 j(d) 推到 ℓ 以上，
同时逐点固定 d。故原临界点层中的完整反射足以给出有 Woodin 的内模型。
只使用临界点处一个派生测度的外部可数完备性。 -/
theoremₛ Ed_filter_d.inner_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (lx : InnerModel.Ja_value_d P α X) (lv : Ra_level_d A V)
    (emb : Ra_delta_map_d k X V σ) (crit : Wd_crit_d I X σ d d')
    (agree : Ra_agree_d χ X V) (seed : Ed_filter_d I σ d d U)
    (cc : Dj_cc_d ω d U)
    (td : M.TransitiveSet D) (hd : Ra_height_d d D) (dx : M.mem D X)
    (nd : Nonempty {x // M.mem x D}) (m : (rt_model_l D nd).Models ZFC)
    (all : Ek_complete_d (M := rt_model_l D nd)) : Im_woodin_d Z := by
  haveₛ⟨ℓ,h⟩ := ZF.exists_hartogsNumber Z I d
  have card := h.isCardinal Z I
  have lt := (h.2 _ crit.ordinal).mpr (ZF.exists_inclusionInjection Z I fun _ h => h)
  have base := seed.seed_l CM hw oa lx lv emb crit agree cc
  haveₛ⟨F,G,R,Y,J,j,fam,raw,col,diag,map,_⟩ := base.ultrapower_l CM hw crit.ordinal
    (crit.limit_l Z emb).2.1 oa lx crit.source card.1
  haveₛ⟨E,_,de⟩ := map.inject.1.2.2 D dx
  haveₛ⟨b,_,db⟩ := map.inject.1.2.2 d crit.source
  have ob : M.IsOrdinal b := by transferₛ from crit.ordinal via map.delta using [db]
  have fix := fam.fixed_l CM hw card.1 oa lx base raw col diag map lv emb crit agree seed
    crit.ordinal.transitive crit.fixed
  have high := fam.height_l CM hw card.1 oa lx crit.source base raw col diag ob db
  exact all.lift_l CM map td hd de db fix card (card.1.transitive _ lt) high nd m

end YesMetaZFC.SetTheory.LargeCardinal
