import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureProjectionLetters

/-! # 投影树的实际分支及外模型中新增的见证实数 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

private theorem td_zip_split_l {n A B P t : M.Domain} (pair : M.IsCartesianProduct I P A B)
    (ft : M.IsSetFunctionFromTo I t n P) :
    ∃ x y, Fn0_d n A x ∧ Fn0_d n B y ∧ Td_zip_d x y t := by
  obtain ⟨d,e,fd,fe,read⟩ := cl_pair_maps_l Z pair
  obtain ⟨x,fx,tx⟩ := ZF.fseq_compose_l I Z fd ft
  obtain ⟨y,fy,ty⟩ := ZF.fseq_compose_l I Z fe ft
  exact ⟨x,y,fn0_of_function_l K fx,fn0_of_function_l K fy,td_zip_of_recode_l Z pair fd fe read ft tx ty⟩

private theorem td_zip_left_l {n A B x y t : M.Domain} (fx : Fn0_d n A x) (fy : Fn0_d n B y)
    (zip : Td_zip_d x y t) : M.IsLeftFunctionProjection I x t n A := by
  refine ⟨fn0_function_l K fx,fun i a => ⟨?_,?_⟩⟩
  · intro ia
    obtain ⟨b,_,ib⟩ := fy.2.1 i (fx.bound_l ia).1
    obtain ⟨p,ab⟩ := (I).total a b
    exact ⟨p,b,(zip i p).mpr ⟨a,b,ia,ib,ab⟩,ab⟩
  · rintro ⟨p,b,ip,ab⟩
    obtain ⟨a',b',ia,_,ab'⟩ := (zip i p).mp ip
    exact (kpair_injective_l M ab' ab).1 ▸ ia

/-- 第二实数是同一棵重排树的支撑坐标，读回的见证可以是外模型中新出现的实数。 -/
theorem Rq_proj_letters_d.projection_l {ω P Q J C R V f F H T S x : M.Domain}
    (h : Rq_proj_letters_d Z ω P Q J C R V f)
    (hw : M.IsOmega ω) (words : Fseq_space_d I ω Q F) (words' : Fseq_space_d I ω V H)
    (pull : Tr_pull_d I f F S T) (fx : Fn0_d ω ω x) :
    Tp_projection_d I ω ω V H S x ↔ ∃ y r, Fn0_d ω ω y ∧ Rp_d I J x y r ∧
      Tp_projection_d I ω ω Q F T r := by
  have digits : Npair_d I ω J := ⟨C,h.codes,h.digits⟩
  constructor
  · rintro ⟨v,fv,vS,left⟩
    obtain ⟨x',t,fx',ft,zip⟩ := td_zip_split_l Z h.new fv
    have other := td_zip_left_l Z fx' ft zip
    have eq := left.1.1.1.eq_of_pairMember_iff Z.1 other.1.1.1 fun i a => (left.2 i a).trans (other.2 i a).symm
    subst x'
    obtain ⟨y,c,fy,fc,tag⟩ := td_zip_split_l Z h.support (fn0_function_l K ft)
    obtain ⟨r,fr,rp⟩ := rp_exists_l I Z digits left.1 (fn0_function_l K fy)
    obtain ⟨u,fu,old⟩ := td_zip_exists_l Z h.old (fn0_of_function_l K fr) fc
    obtain ⟨v',fv',rec⟩ := ZF.fseq_compose_l I Z h.bij.1.1 (fn0_function_l K fu)
    have moved := h.zip_l Z fu fx' fy fc rp old tag rec
    have eq := fv'.1.1.eq_of_pairMember_iff Z.1 fv.1.1 fun i a => (moved i a).trans (zip i a).symm
    have uT := (pull.branch_l I Z hw h.bij.1.1 words words' (fn0_function_l K fu) rec).mpr (eq.symm ▸ vS)
    exact ⟨y,r,fy,rp,u,fn0_function_l K fu,uT,td_zip_left_l Z (fn0_of_function_l K fr) fc old⟩
  · rintro ⟨y,r,fy,rp,u,fu,uT,left⟩
    obtain ⟨r',c,fr,fc,old⟩ := td_zip_split_l Z h.old fu
    have l' := td_zip_left_l Z fr fc old
    have eq := left.1.1.1.eq_of_pairMember_iff Z.1 l'.1.1.1 fun i a => (left.2 i a).trans (l'.2 i a).symm
    subst r'
    obtain ⟨t,ft,tag⟩ := td_zip_exists_l Z h.support fy fc
    obtain ⟨v,fv,rec⟩ := ZF.fseq_compose_l I Z h.bij.1.1 fu
    have vS := (pull.branch_l I Z hw h.bij.1.1 words words' fu rec).mp uT
    have zip := h.zip_l Z (fn0_of_function_l K fu) fx fy fc rp old tag rec
    exact ⟨v,fv,vS,td_zip_left_l Z fx ft zip⟩

end YesMetaZFC.SetTheory.LargeCardinal
