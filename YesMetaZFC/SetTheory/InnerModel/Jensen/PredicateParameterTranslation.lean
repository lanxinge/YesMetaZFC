import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterAssignment
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateQueryTranslation

/-! # 插入一个低序数时的内部程序等价
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c e R d P P' i x a b r δ A n t F u v α m E : M.Domain}
variable {J Q s U G Q' a' K C r' l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 将默认值中添入 δ 的问题，改为旧默认值上以 δ 更新最后一个高槽的问题。 -/
theoremₛ Rp_word_d.witness_l {Δ : M.Domain → M.Domain → M.Domain → Prop} {φ : Sb_src 3}
    (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (hs : Spred_d I c X A R)
    (tu : M.TransitiveSet U) (wu : M.MemberSubset ω U)
    (sheet : Sbc_sheet_d k U C φ) (spec : Sbc_reader_d φ X A Δ)
    (ax : M.MemberSubset α X) (xa : M.mem x α) (da : M.mem δ α)
    (ha : Sformula_d I ω a m F r) (ha' : Sformula_d I ω a' n G r')
    (fu : M.mem F U) (gu : M.mem G U) (ew : M.mem e ω) (slots : Sbc_slots_d b e J)
    (ib : M.mem i b) (trans : Sbc_translation_d k U ω C b J e m F r n G r')
    (lw : M.mem l ω) (sn : M.IsSetFunctionFromTo I s l α)
    (dw : M.mem d ω) (word : Rp_word_d α l s i x b J e d t)
    (ux : M.mem u X) (vx : M.mem v X) (step : Rp_shift_d Δ α δ u v) :
    Ssk_wit_d I ω c X u a i s x ↔ Ssk_wit_d I ω c X v a' e t δ := by
  have iw := (hw.isOrdinal k).transitive _ ew i (slots.1 i ib)
  have src := sn.mono_target_l I ax
  have dst := (fn0_function_l k word.1).mono_target_l I ax
  haveₛ⟨P,fill,pf⟩ := senv_fill_exists_l I Z (ω := ω) src ux
  haveₛ⟨P',fill',pf'⟩ := senv_fill_exists_l I Z (ω := ω) dst vx
  haveₛ⟨Q,up,qf⟩ := senv_update_exists_l I Z pf iw (ax x xa)
  haveₛ⟨Q',up',qf'⟩ := senv_update_exists_l I Z pf' ew (ax δ da)
  obtainₛ E,space := ⟪ω ⟶ X⟫ using I
  rw [ssk_wit_decode_l I Z.1 lw src fill up,ssk_wit_decode_l I Z.1 dw dst fill' up',
    satisfies_decode_l I Z.1 hs.1 ha space,satisfies_decode_l I Z.1 hs.1 ha' space]
  exact trans.read_l Z hw tu wu sheet ew slots tr hs spec fu gu ha'.2.1 ha'.2.2 space
    ((space _).mpr qf) ((space _).mpr qf') (word.match_l Z hw ew sn xa slots step fill up qf.1 fill' up')

end YesMetaZFC.SetTheory.InnerModel
