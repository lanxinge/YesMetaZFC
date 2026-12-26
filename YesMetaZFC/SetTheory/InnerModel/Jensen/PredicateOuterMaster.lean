import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestBoolean
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateQueryNumber
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrdinalSubstitution
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureTheory

/-! # 不假定解释谓词可截取的外层主码 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e R j d P i x a b r A V t F p u α : M.Domain}
variable {β m B s W K z v w η : M.Domain}

variable (k : M.Models KP) in
private set_predicate Rth_outer_d / rth_outer_m (ω X Y R w) in M using k,k.1 :=
  ⟪∃ a ∈ Y, ∃ p ∈ Y, ∃ z ∈ Y, rd_triple0_sat_l(w,a,p,z) ∧
    ∃ x ∈ a, ∃ j ∈ Y, ∃ s ∈ Y, rd_triple0_sat_l(z,x,j,s) ∧
    ∃ b ∈ ω, Fn0_d(b,a,s) ∧ ∃ i ∈ ω, ∃ u ∈ X, ∃ m ∈ X, ∃ F ∈ X, ∃ r ∈ X,
      Sbc_index_d(X,j,i,u,m,F,r) ∧ ∃ W ∈ X, Ra_fw_local_d(W,Y,R,p,u,i,s,x)⟫

private theoremₛ rth_outer_delta_l {d} (ω X Y R w : Term d) :
    (rth_outer_m ω X Y R w).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  refine .conj (rd_triple0_delta_l ..) ?_
  repeat apply Formula.IsDelta0.existsMem
  refine .conj (rd_triple0_delta_l ..) (.existsMem _ (.conj (fn0_delta_l ..) ?_))
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (sbc_index_delta_l ..) (.existsMem _ (ra_fw_local_delta_l ..))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (ty : M.TransitiveSet Y) (cy : Rd_closed_d Y) (yx : M.mem Y X)
    (rx : M.mem R X) (sy : Smdl_d I e Y R)
include Z hw oa lx ty cy yx rx sy

/-- Y 只需是传递且对有限基封闭的集合。X 包含 Y 和解释关系，
其上任一再包含 X 的层 V 就能统一收集关于 Y 的主码真值。
即使解释谓词在 Y 内不可截取也成立。 -/
theoremₛ ja_outer_master_l (ob : M.IsOrdinal β) (lv : Ja_value_d B β V)
    (xv : M.mem X V) (wv : M.mem ω V) :
    ∃ P, M.mem P V ∧ ∀ a p z, M.mem a Y → M.mem p Y → M.mem z Y →
      (Rth_at_d P a p z ↔ Ra_mc_row_d k ω e Y a p z) := by
  have tr := ja_value_trans_l K lx
  have sv := ja_value_trans_l K lv _ xv
  have low := ja_nat_subset_l Z hw lx yx
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (w ω X Y R) ⟪⌜rth_outer_m⌝ₚ(ω, X, Y, R, w)⟫
    delta0 := deltaₛ rth_outer_delta_l .. }
  let η := envₛ[ω,X,Y,R]
  have sat w : φ.toUnarySchema.denote η w ↔ Rth_outer_d k ω X Y R w :=
    readₛ rth_outer_sat_l k ..
  haveₛ⟨P,pv,read⟩ := ja_separation_l Z ob lv (sv _ yx) φ η (by rowₛ [sv _ rx])
  refine ⟨P,pv,?_⟩
  intro a p z ay py zy
  constructor
  · rintro ⟨w,wp,tag⟩
    haveₛ⟨_,_,_,_,_,_,code,x,xa,j,_,s,_,key,b,bw,fn,i,iw,u,_,m,_,F,fx,r,_,idx,W,_,cert⟩ :=
      (sat w).mp ((read w).mp wp).2
    obtain ⟨rfl,rfl,rfl⟩ := code.unique_l tag
    exact (idx.row_l Z hw tr fx key xa bw (fn0_function_l k fn)).mpr
      (cert.witness_l Z hw sy py iw (ty _ ay _ xa))
  rintro ⟨x,t,j,s,zt,ts,xa,⟨b,bw,fn⟩,v,i,u,m,F,r,iw,pair,num,form,yes⟩
  haveₛ⟨w,tag⟩ := pc_triple_exists_l k a p z
  have wy := cy .triple a p z ay py zy w (rd_triple_value_l Z.1 tag)
  haveₛ⟨jy,sy'⟩ := ts.mem_l M ty (zt.mem_l M ty zy).2
  have ux := ja_sformula_mem_l Z hw oa lx yx form.1
  have fx := (form.1.1.mem_l M tr ux).1
  have mw := form.1.2.1.1
  have rw := (hw.isOrdinal k).transitive _ mw _ form.1.2.2
  have index := sbc_index_l Z hw oa lx low form iw num pair
  haveₛ⟨W,wx,cert⟩ := ja_fw_local_l Z hw oa lx yx rx ux sy py iw (ty _ ay _ xa) yes
  exact ⟨w,(read w).mpr ⟨wy,(sat w).mpr ⟨a,ay,p,py,z,zy,tag,x,xa,j,jy,s,sy',⟨t,ts,zt⟩,
    b,bw,fn0_of_function_l k fn,i,iw,u,ux,m,low _ mw,F,fx,r,low _ rw,index,W,wx,cert⟩⟩,tag⟩

end YesMetaZFC.SetTheory.InnerModel
