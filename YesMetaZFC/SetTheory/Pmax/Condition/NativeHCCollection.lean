import YesMetaZFC.SetTheory.Pmax.Parameter.HCProgramTruth
import YesMetaZFC.SetTheory.Pmax.Condition.CollapseSeed
import YesMetaZFC.Model.SetTheory.Source.RelativeCollectionCode

/-! # 用原有限真值表在 HC 中检验有界收集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Co_value_hc_d / co_value_hc_m (ω L n F r i j f P x U) in M using K, K.1 :=
  ⟪Formula.satisfies_isTransitive_iff(U) ∧ x ∈ U ∧ P ⊆ U ∧ ∃ y ∈ U, ∃ c R J,
    Co_member0_d(c,U,R) ∧ Sh_sequences_check_d(ω,U,J) ∧ Kh_binary_d(ω,U,R,J,L,n,F,r,i,j,f,x,y)⟫

variable (K : M.Models KP) in
set_predicate Co_collect_hc_d / co_collect_hc_m (ω X L) in M using K, K.1 :=
  ⟪∀ b n F r i j f, Fb_program_d(ω,b,n,L,F) → r ∈ n → i ∈ ω → j ∈ ω →
    ∀ P ∈ X, ∀ A ∈ X, Fn0_d(ω,P,f) →
    (∀ x ∈ A, ∃ U ∈ X, Co_value_hc_d(ω,L,n,F,r,i,j,f,P,x,U)) →
    ∃ C ∈ X, ∀ x ∈ A, ∃ U ∈ C, Co_value_hc_d(ω,L,n,F,r,i,j,f,P,x,U)⟫

variable (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

/-- 传递容器的实际成员图和有限列属于同一遗传层。
    精确读取容器内的二元值，完整赋值空间只在背景中用于语义比较。 -/
theorem co_value_hc_iff_l {ω χ U c Q : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U)
    (src : Smem_d I c U Q) (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w L n F r i j f P x T : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (pg : Sfm_d I ω n.val F.val) (fn : Fn0_d n.val L.val F.val)
    (rn : M.mem r.val n.val) (iw : M.mem i.val ω) (jw : M.mem j.val ω)
    (ff : M.IsSetFunctionFromTo I f.val ω P.val) :
    Co_value_hc_d K₀ w L n F r i j f P x T ↔ Sc_rel_value_d Z ω F.val n.val r.val i.val j.val f.val P.val x.val T.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  have trans : N.TransitiveSet T ↔ M.TransitiveSet T.val := by
    let ρ : Env N 1 := ⟨fun _ => T,fun _ => T⟩
    exact (Formula.satisfies_isTransitive_iff ρ .newest).symm.trans
      ((smem_delta_image_l I src tr (Formula.isTransitive_delta0 _) ρ).trans
        (Formula.satisfies_isTransitive_iff (image_env_l e ρ) .newest))
  have sub : N.MemberSubset P T ↔ M.MemberSubset P.val T.val := (image_subset_iff_l e ei full).symm
  have chart (b R : N.Domain) : Co_member0_d b T R ↔ Co_member0_d b.val T.val R.val := by
    let ρ : Env N 3 := ⟨fun i => [b,T,R].get i,fun _ => T⟩
    exact (co_member0_sat_l K₀.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((smem_delta_image_l I src tr (co_member0_delta_l ..) ρ).trans
        (co_member0_sat_l Z.1 (image_env_l e ρ) ..))
  have words (J : N.Domain) : Sh_sequences_check_d w T J ↔ Fseq_space_d I ω T.val J.val :=
    we ▸ kh_words_iff_l CM layer reg src K₀ w T J (we.symm ▸ hw) (we.symm ▸ wχ)
  have query (R J y : N.Domain) (hb : Fseq_space_d I ω T.val J.val)
      {E : M.Domain} (space : M.IsFunctionSpace I E ω T.val) (pT : M.MemberSubset P.val T.val)
      (hx : M.mem x.val T.val) (hy : M.mem y.val T.val) :=
    kh_binary_hc_l CM hw reg wχ layer src K₀ w T R J L n F r i j f x y we hb pg fn rn space
      ((space _).mpr (ff.mono_target_l I pT)) iw jw hx hy
  constructor
  · rintro ⟨t,xT,pT,y,yT,b,R,J,code,seq,yes⟩
    have t' := trans.mp t
    have pT' := sub.mp pT
    obtain ⟨E,space⟩ := ZF.exists_functionSpace Z I ω T.val
    exact ⟨t',(mem x T).mp xT,pT',y.val,(mem y T).mp yT,b.val,R.val,E,
      ((co_member0_iff_l K).mp ((chart b R).mp code)).2,space,(space _).mpr (ff.mono_target_l I pT'),
      (query R J y ((words J).mp seq) space pT' ((mem x T).mp xT) ((mem y T).mp yT)).mp yes⟩
  · rintro ⟨t,xT,pT,y,yT,b,R,E,sm,space,_,yes⟩
    have rU := ZFC.h_relation_l CM hw reg wχ layer T.property T.property (R := R) (fun q hq => by
      obtain ⟨a,d,p⟩ := sm.1.2.2.1 q hq
      obtain ⟨ha,hd,_⟩ := (sm.2 a d).mp ⟨q,p,hq⟩
      exact ⟨a,ha,d,hd,p⟩)
    let b₁ : N.Domain := ⟨b,ZFC.h_kpair_l CM hw reg wχ layer sm.1.1 T.property rU⟩
    let R₁ : N.Domain := ⟨R,rU⟩
    let y₁ : N.Domain := ⟨y,tr _ T.property y yT⟩
    obtain ⟨J,jU,seq⟩ := ZFC.h_fseq_l CM hw reg wχ layer T.property
    let J₁ : N.Domain := ⟨J,jU⟩
    exact ⟨trans.mpr t,(mem x T).mpr xT,sub.mpr pT,y₁,(mem y₁ T).mpr yT,b₁,R₁,J₁,
      (chart b₁ R₁).mpr ((co_member0_iff_l K).mpr ⟨t,sm⟩),(words J₁).mpr seq,
      (query R₁ J₁ y₁ seq space pT xT yT).mpr yes⟩

/-- 同一传递容器、同一参数图及原收集见证逐项对应。
    由原容器判据恢复全部 KP 收集实例时，不需反射完整的函数空间。 -/
theorem co_collect_hc_iff_l {ω χ U c Q P₀ : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U)
    (src : Smem_d I c U Q) (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X L : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (pair : M.IsCartesianProduct I P₀ ω ω) (letters : M.IsCartesianProduct I L.val ω P₀) :
    Co_collect_hc_d K₀ w X L ↔ Sc_rel_collect_d Z ω X.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  have wU : M.mem ω U := we ▸ w.property
  have room n (nw : M.mem n ω) := tr ω wU n nw
  constructor
  · intro h F n r i j f pg rn iw jw P pX A aX ff yes
    obtain ⟨b,bw,bound⟩ := sbound_exists_l I Z hw pg
    have funF := sfm_letter_function_l K hw pg pair letters
    have fn := fn0_of_function_l K funF
    let n₁ : N.Domain := ⟨n,room n pg.1⟩
    let b₁ : N.Domain := ⟨b,room b bw⟩
    let F₁ : N.Domain := ⟨F,kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer n₁.property L.property funF⟩
    let r₁ : N.Domain := ⟨r,room r ((hw.isOrdinal K).transitive n pg.1 r rn)⟩
    let i₁ : N.Domain := ⟨i,room i iw⟩
    let j₁ : N.Domain := ⟨j,room j jw⟩
    let P₁ : N.Domain := ⟨P,tr _ X.property _ pX⟩
    let A₁ : N.Domain := ⟨A,tr _ X.property _ aX⟩
    let f₁ : N.Domain := ⟨f,kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer wU P₁.property (fn0_function_l K ff)⟩
    have read x T := co_value_hc_iff_l CM hw reg wχ layer src K₀ w L n₁ F₁ r₁ i₁ j₁ f₁ P₁ x T
      we pg fn rn iw jw (fn0_function_l K ff)
    have valid := (kh_program_guard_l CM src tr K₀ w b₁ n₁ L F₁).mpr (we.symm ▸ fb_program_of_l K pg bw bound fn)
    have ff₁ := (kh_function_iff_l CM src tr K₀ w P₁ f₁).mpr (we.symm ▸ ff)
    obtain ⟨C,cX,collect⟩ := h b₁ n₁ F₁ r₁ i₁ j₁ f₁ valid ((mem r₁ n₁).mpr rn)
      ((mem i₁ w).mpr (we.symm ▸ iw)) ((mem j₁ w).mpr (we.symm ▸ jw)) P₁ ((mem P₁ X).mpr pX)
      A₁ ((mem A₁ X).mpr aX) ff₁ (fun x xa => by
        obtain ⟨T,tX,value⟩ := yes x.val ((mem x A₁).mp xa)
        let T₁ : N.Domain := ⟨T,tr _ X.property _ tX⟩
        exact ⟨T₁,(mem T₁ X).mpr tX,(read x T₁).mpr value⟩)
    refine ⟨C.val,(mem C X).mp cX,fun x xa => ?_⟩
    let x₁ : N.Domain := ⟨x,tr _ A₁.property _ xa⟩
    obtain ⟨T,tC,value⟩ := collect x₁ ((mem x₁ A₁).mpr xa)
    exact ⟨T.val,(mem T C).mp tC,(read x₁ T).mp value⟩
  · intro h b n F r i j f valid rn iw jw P pX A aX ff yes
    have program : Fb_program_d K ω b.val n.val L.val F.val :=
      we ▸ (kh_program_guard_l CM src tr K₀ w b n L F).mp valid
    have pg := (program.read_l Z hw).1
    have rn' := (mem r n).mp rn
    have iw' : M.mem i.val ω := we ▸ (mem i w).mp iw
    have jw' : M.mem j.val ω := we ▸ (mem j w).mp jw
    have ff' : Fn0_d ω P.val f.val := we ▸ (kh_function_iff_l CM src tr K₀ w P f).mp ff
    have read x T := co_value_hc_iff_l CM hw reg wχ layer src K₀ w L n F r i j f P x T
      we pg program.2.2.1 rn' iw' jw' (fn0_function_l K ff')
    obtain ⟨C,cX,collect⟩ := h F.val n.val r.val i.val j.val f.val pg rn' iw' jw'
      P.val ((mem P X).mp pX) A.val ((mem A X).mp aX) ff' (fun x xa => by
        let x₁ : N.Domain := ⟨x,tr _ A.property _ xa⟩
        obtain ⟨T,tX,value⟩ := yes x₁ ((mem x₁ A).mpr xa)
        exact ⟨T.val,(mem T X).mp tX,(read x₁ T).mp value⟩)
    let C₁ : N.Domain := ⟨C,tr _ X.property _ cX⟩
    refine ⟨C₁,(mem C₁ X).mpr cX,fun x xa => ?_⟩
    obtain ⟨T,tC,value⟩ := collect x.val ((mem x A).mp xa)
    let T₁ : N.Domain := ⟨T,tr _ C₁.property _ tC⟩
    exact ⟨T₁,(mem T₁ C₁).mpr tC,(read x T₁).mpr value⟩

end YesMetaZFC.SetTheory.Pmax
