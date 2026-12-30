import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemSelection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemFlag

/-! # 有界 Skolem 证书在整个层上的正确性 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {Y c R γ i x a V t h p u α B L Q s v q y : M.Domain}
variable {a' h₀ h₁ h₂ h₃ h₄ h₅ h₆ h₇ i' p' s' u' v₀ v₁ v₂ v₃ v₄ v₅ v₆ : M.Domain}
variable {v₇ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
include Z

/-- 同一输入和同一有界谓词迹上读出的证书都回到全层的规范真值。 -/
theoremₛ Ra_sw_box_d.sound_l (oa : M.IsOrdinal α) (ly : Ja_value_d B α Y)
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d B γ Y L)
    (model : Spred_d I c Y B R) (tr : M.TransitiveSet V)
    (sub : M.MemberSubset V Y) (cut : Ra_cut_d B V Q)
    (tag : Rd_quad_d q u a i s) (xv : M.mem x V) (box : Ra_sw_box_d k Q V q x) :
    Ra_sw_val_d k B Y L u a i s x := by
  haveₛ⟨p,key,code⟩ := tag
  haveₛ⟨u',uv,a',av,i',iv,s',sv,p',_,v₀,h₀,v₁,h₁,v₂,h₂,v₃,h₃,v₄,h₄,v₅,h₅,v₆,h₆,v₇,h₇,
    key',code',cert⟩ := box
  obtain ⟨rfl,rfl,rfl⟩ := code.unique_l code'
  obtain ⟨rfl,rfl⟩ := I.injective key key'
  let v : Fin 8 → M.Domain := [v₀,v₁,v₂,v₃,v₄,v₅,v₆,v₇].get
  have hv : ∀ t, M.mem (v t) V := by rowₛ
  have at' t y (h : M.mem y (v t)) : M.mem y Q ↔ M.mem y B :=
    ⟨fun yq => (cut.1 _ yq).2,cut.2 _ (tr _ (hv _) _ h)⟩
  refine (ra_sw_cert_value_l Z oa ly og ord model (fun _ _ => Iff.rfl) (sub _ xv)
    (sub _ uv) (sub _ av) (sub _ iv) (sub _ sv)).mp ⟨v,fun _ => sub _ (hv _),?_⟩
  exact (ra_sw_cert_trace_l (v := v) (at' 1) (at' 6)).mp cert

end YesMetaZFC.SetTheory.InnerModel
