import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNamedOutput

/-! # 在固定的求值关系中保留实际成功见证 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R j g P i a b r A t h D p u α m : M.Domain}
variable {E B Q s W σ θ K z v y n w κ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

/-- 把本行程序和前一行实际使用的三元组分别编码。两次转换保留
原来的默认参数，尤其不会把已有名字的成功输入换成另一份整表。 -/
theoremₛ Rpi_named_d.request_l {g : Ru_kind M} (ot : M.IsOrdinal θ)
    (lk : M.IsLimitOrdinal κ) (kx : M.MemberSubset κ X) (ce : Rd_closed_d E)
    (ke : M.MemberSubset κ E) (step : M.SuccessorOf n m)
    (lev : Rth_level_d k ω c X θ m D σ) (st : M.mem σ θ)
    (ls : M.IsLimitOrdinal σ) (sy : M.MemberSubset σ Y)
    (cy : Rd_closed_d Y) (yx : M.MemberSubset Y X) (at' : Ru_at_d k ω c X θ m g)
    (yy : M.mem y X) (hit : Rpi_named_d k ω c X θ n κ p h y) :
    ∃ Q, M.mem Q E ∧
      (∃ w, Rg_input_d X D σ w ∧ Rp_request_d k hs p w Q y ∧
        ∃ P, M.mem P Y ∧ ∀ v, M.mem v X → (Rp_value_d k hs g h P v ↔ v = w)) ∧
      ∀ z, M.mem z Y → ∀ w, Rg_input_d X D σ w → Rp_request_d k hs p w Q z → z = y := by
  haveₛ⟨a,i,s,key,one,u,ux,def',yes,named⟩ := hit
  have lang : Ru_at_d k ω c X θ n (.step θ m D σ) := ⟨rfl,step,lev⟩
  haveₛ⟨w,input,uw⟩ := (rpi_default_l Z hw ot lang).mp def'
  have term := named m step.predecessor_mem step D σ st lev w input uw
  have low : M.MemberSubset σ X := fun _ t => yx _ (sy _ t)
  have source := (rpi_term_l Z hw ot oa lx hs cl ls low at').mp term
  haveₛ⟨P,_,fp,ps,only⟩ := source.uniform_l Z hw oa lx hs cl ls low
  haveₛ⟨b,bs⟩ := ls.2.1
  have py := rd_finite_mem_l Z hw cy (sy _ bs) fp (fun _ t => sy _ (ps _ t))
  haveₛ⟨W,Q,wx,_,fq,qk,label⟩ := key.support_l Z hw oa lx lk kx
  haveₛ⟨_,_,_,_,code,iw,_⟩ := key
  haveₛ⟨j,jk⟩ := lk.2.1
  have qe := rd_finite_mem_l Z hw ce (ke _ jk) fq (fun _ t => ke _ (qk _ t))
  have run := Rp_eval_d.value_l Z hw oa lx hs cl label wx ux yy code iw
  refine ⟨Q,qe,⟨w,input,⟨u,ux,uw,run.mpr yes⟩,P,py,only⟩,?_⟩
  rintro z zy r valid ⟨v,vx,pair,eval⟩
  have ok := Rp_eval_d.value_l Z hw oa lx hs cl label wx vx (yx _ zy) code iw
  exact (one _ (yx _ zy)).mp ⟨v,vx,(rpi_default_l Z hw ot lang).mpr ⟨r,valid,pair⟩,ok.mp eval⟩

end YesMetaZFC.SetTheory.InnerModel
