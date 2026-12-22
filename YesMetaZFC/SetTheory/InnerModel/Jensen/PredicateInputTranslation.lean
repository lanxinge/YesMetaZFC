import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGuardAssignment
import YesMetaZFC.Model.SetTheory.Internal.SigmaOneSetQueryCertificate

/-! # 变换 Σ₁ 查询输入的有限证书

证书依次核对原程序在新程序中保持不变、原存在前缀所绑定的槽、
每个剩余槽的译码条件、最后对低槽作的存在闭包。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}

variable (l : M.Models KP) in
set_predicate Sbc_translation_d / sbc_translation_m (U ω C b V d m F r n G t) in M using l,l.1 :=
  ⟪Fb_program_d(ω,b,m,U,F) ∧ m ⊆ n ∧
    (∀ i ∈ m, ∀ w ∈ U, rd_entry0_sat_l(i,w,F) → rd_entry0_sat_l(i,w,G)) ∧
    ∃ q ∈ m, ∃ D ∈ U, ∃ H ∈ U, ∃ P ∈ U, ∃ a ∈ n, ∃ W ∈ U, ∃ j ∈ ω,
      Sbc_path_d(U,b,m,F,q,H) ∧ rd_entry0_sat_l(r,D,H) ∧
      Sbc_trace_d(U,ω,C,D,V,d,n,G,q,P) ∧ rd_entry0_sat_l(b,a,P) ∧
      Sg_bind0_d(U,b,j,n,G,W,a,t)⟫

theoremₛ sbc_translation_delta_l {h} (U ω C b V d m F r n G t : Term h) :
    (sbc_translation_m U ω C b V d m F r n G t).IsDelta0 := by
  refine .conj (fb_program_delta_l ..) (.conj (.atom ..) (.conj
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))) ?_))
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (sbc_path_delta_l ..) (.conj (rd_entry0_delta_l ..) (.conj (sbc_trace_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (sg_bind0_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable {φ : Sb_src 3} {o : Bool}
variable (hw : M.IsOmega ω) (tu : M.TransitiveSet U)
    (wu : M.MemberSubset ω U) (sheet : Sbc_sheet_d k U C φ)
    (dw : M.mem d ω) (slots : Sbc_slots_d b d V)
include hw tu wu sheet dw slots

theoremₛ Sbc_translation_d.read_l (tr : M.TransitiveSet X) (hs : Spred_d I c X A R)
    (spec : Sbc_reader_d φ X A o) (fu : M.mem F U) (gu : M.mem G U)
    (form : Sfm_d I ω n G) (tn : M.mem t n)
    (h : Sbc_translation_d k U ω C b V d m F r n G t)
    (space : M.IsFunctionSpace I E ω X) (fe : M.mem f E) (ge : M.mem g E)
    (corr : Sbc_match_d o b V d f g) :
    Ssat_d I X R E F m r f ↔ Ssat_d I X R E G n t g := by
  obtain_dep ⟨base,sub,keep,q,qm,D,_,H,_,P,_,a,_,W,_,j,_,path,edge,trace,row,bind⟩ := h
  have ⟨src,bd⟩ := base.read_l Z hw
  have cut : M.IsRestrictionOf I F G m := by
    refine ⟨src.2.1.2.1.1,?_⟩
    intro i w
    have copy {w} (iw : Rd_entry_d i w F) := keep i (base.2.2.1.bound_l iw).1 w (base.2.2.1.bound_l iw).2 iw
    refine ⟨fun iw => ⟨(base.2.2.1.bound_l iw).1,copy iw⟩,?_⟩
    rintro ⟨im,iw⟩
    obtain_dep ⟨v,iv⟩ := (src.2.1.2.2 i).mp im
    exact form.2.1.2.1.2 i v w (copy iv) iw ▸ iv
  have binds := (sg_bind0_read_l tu gu bind.1).mp bind
  exact sbc_path_translate_l Z hw tr hs tu wu sheet spec base.1 dw slots src bd fu path edge qm
    ⟨form,cut,sub,tn⟩ gu trace row binds space fe ge corr

/-- 输入为合法的内部 Σ₁ 码，输出仍是内部 Σ₁ 码。 -/
theoremₛ sbc_translation_l (cl : Rd_closed_d U) (bw : M.mem b ω)
    (ha : Ss1_formula_d I ω x m F r) (bound : Sbound_d I F b) :
    ∃ y n G t, Ss1_formula_d I ω y n G t ∧ Sbc_translation_d k U ω C b V d m F r n G t := by
  obtain_dep ⟨⟨_,form,rm⟩,T,Y,roots,ry⟩ := ha
  have fu := sbc_program_mem_l Z hw tu cl wu form rm
  obtain_dep ⟨q,qt,D,H,du,hu,path,edge⟩ := sbc_path_l Z tu cl fu form bound roots ry
  obtain_dep ⟨l,L,B,P,a,g,legal,_,ab,pu,trace,row⟩ :=
    sbc_trace_build_l Z hw tu cl wu sheet dw slots D bw form roots.1 qt
  have all : Ss1_roots_d I L l B B := ⟨legal,legal.1,fun _ h => .inl h⟩
  obtain_dep ⟨n,G,S,t,W,k',more,ts,binds⟩ := sg_bind_build_l I Z hw bw g.program all ab
  obtain_dep ⟨y,tag⟩ := I.total G t
  have gu := sbc_program_mem_l Z hw tu cl wu k'.program k'.root
  have aN := k'.span _ (legal.1 _ ab)
  obtain_dep ⟨j,bj,jw⟩ := hw.1.2 b bw
  have fn : M.IsSetFunctionFromTo I W j n := by
    obtain_dep ⟨l',step,fn,_⟩ := binds
    exact step.eq Z.1 bj ▸ fn
  have wU := rd_finite_seq_mem_l Z hw cl gu jw
    (fn.mono_target_l I (fun z zn => wu z ((hw.isOrdinal k).transitive n k'.program.1 _ zn)))
  have source : Fn0_d m U F := by
    refine fn0_of_function_l k ⟨form.2.1.2.1,form.2.1.2.2,?_⟩
    intro i im
    obtain_dep ⟨z,iz⟩ := (form.2.1.2.2 i).mp im
    exact ⟨z,(rd_entry_transitive_l tu fu iz).2,iz⟩
  have build := g.comp I k'
  exact ⟨y,n,G,t,⟨⟨tag,k'.program,k'.root⟩,B,S,more,ts⟩,fb_program_of_l k form bw bound source,
    build.span,fun i _ w _ iw => ((build.cut.2 i w).mp iw).2,q,roots.1.1 _ qt,D,du,H,hu,P,pu,a,aN,W,wU,j,jw,
    path,edge,trace.extend_l Z hw tu cl wu sheet dw g.program k',row,(sg_bind0_read_l tu gu bj).mpr binds⟩

end YesMetaZFC.SetTheory.InnerModel
