import YesMetaZFC.SetTheory.Pmax.Parameter.HCProgramTruth
import YesMetaZFC.SetTheory.Pmax.Condition.CollapseSeed
import YesMetaZFC.Model.SetTheory.Source.RelativeCollectionCode
import YesMetaZFC.Model.SetTheory.Source.SeparationCode
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionSet
import YesMetaZFC.SetTheory.Pmax.Condition.NativeHCBranch
import YesMetaZFC.SetTheory.Pmax.Condition.ConditionNative
import YesMetaZFC.SetTheory.Pmax.Condition.IterabilityHC

section _merged_0_NativeHCCollection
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
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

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
    obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace Z I ω T.val
    exact_pack ⟨t',(mem x T).mp xT,pT',y.val,(mem y T).mp yT,b.val,R.val,E,
      ((co_member0_iff_l K).mp ((chart b R).mp code)).2,space,(space _).mpr (ff.mono_target_l I pT'),
      (query R J y ((words J).mp seq) space pT' ((mem x T).mp xT) ((mem y T).mp yT)).mp yes⟩
  · rintro ⟨t,xT,pT,y,yT,b,R,E,sm,space,_,yes⟩
    have rU := ZFC.h_relation_l CM hw reg wχ layer T.property T.property (R := R) (fun q hq => by
      obtain_dep ⟨a,d,p⟩ := sm.1.2.2.1 q hq
      obtain_dep ⟨ha,hd,_⟩ := (sm.2 a d).mp ⟨q,p,hq⟩
      exact ⟨a,ha,d,hd,p⟩)
    let b₁ : N.Domain := ⟨b,ZFC.h_kpair_l CM hw reg wχ layer sm.1.1 T.property rU⟩
    let R₁ : N.Domain := ⟨R,rU⟩
    let y₁ : N.Domain := ⟨y,tr _ T.property y yT⟩
    obtain_dep ⟨J,jU,seq⟩ := ZFC.h_fseq_l CM hw reg wχ layer T.property
    let J₁ : N.Domain := ⟨J,jU⟩
    exact_pack ⟨trans.mpr t,(mem x T).mpr xT,sub.mpr pT,y₁,(mem y₁ T).mpr yT,b₁,R₁,J₁,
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
    obtain_dep ⟨b,bw,bound⟩ := sbound_exists_l I Z hw pg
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
    obtain_dep ⟨C,cX,collect⟩ := h b₁ n₁ F₁ r₁ i₁ j₁ f₁ valid ((mem r₁ n₁).mpr rn)
      ((mem i₁ w).mpr (we.symm ▸ iw)) ((mem j₁ w).mpr (we.symm ▸ jw)) P₁ ((mem P₁ X).mpr pX)
      A₁ ((mem A₁ X).mpr aX) ff₁ (fun x xa => by
        obtain_dep ⟨T,tX,value⟩ := yes x.val ((mem x A₁).mp xa)
        let T₁ : N.Domain := ⟨T,tr _ X.property _ tX⟩
        exact ⟨T₁,(mem T₁ X).mpr tX,(read x T₁).mpr value⟩)
    refine ⟨C.val,(mem C X).mp cX,fun x xa => ?_⟩
    let x₁ : N.Domain := ⟨x,tr _ A₁.property _ xa⟩
    obtain_dep ⟨T,tC,value⟩ := collect x₁ ((mem x₁ A₁).mpr xa)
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
    obtain_dep ⟨C,cX,collect⟩ := h F.val n.val r.val i.val j.val f.val pg rn' iw' jw'
      P.val ((mem P X).mp pX) A.val ((mem A X).mp aX) ff' (fun x xa => by
        let x₁ : N.Domain := ⟨x,tr _ A.property _ xa⟩
        obtain_dep ⟨T,tX,value⟩ := yes x₁ ((mem x₁ A).mpr xa)
        exact ⟨T.val,(mem T X).mp tX,(read x₁ T).mp value⟩)
    let C₁ : N.Domain := ⟨C,tr _ X.property _ cX⟩
    refine ⟨C₁,(mem C₁ X).mpr cX,fun x xa => ?_⟩
    obtain_dep ⟨T,tC,value⟩ := collect x.val ((mem x A).mp xa)
    let T₁ : N.Domain := ⟨T,tr _ C₁.property _ tC⟩
    exact ⟨T₁,(mem T₁ C₁).mpr tC,(read x T₁).mpr value⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_NativeHCCollection

section _merged_1_NativeHCSeparation
/-! # 原全分离公理在遗传可数层中的有限检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
/-- 参数赋值是实际函数，分离见证仍必须是原模型的成员。 -/
set_predicate Co_sep_hc_d / co_sep_hc_m (ω X R J L) in M using K, K.1 :=
  ⟪∀ b n F r i f D, Fb_program_d(ω,b,n,L,F) → r ∈ n → i ∈ ω → Fn0_d(ω,X,f) → D ∈ X →
    ∃ A ∈ X, ∀ x ∈ X, rd_entry0_sat_l(x,A,R) ↔
      rd_entry0_sat_l(x,D,R) ∧ Kh_unary_d(ω,X,R,J,L,n,F,r,i,f,x)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 同一有限检验等价于原全分离代码。所有可用内部程序、任意参数列和全部分离输入均被检验。 -/
theorem co_sep_hc_iff_l {ω χ U c Q P : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U)
    (src : Smem_d I c U Q) (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w X R J L : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (words : Fseq_space_d I ω X.val J.val)
    (pair : M.IsCartesianProduct I P ω ω) (letters : M.IsCartesianProduct I L.val ω P) :
    Co_sep_hc_d K₀ w X R J L ↔ Sc_separation_d I ω X.val R.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  have entry (a b c : N.Domain) := image_entry_iff_l (Subtype.val : N.Domain → M.Domain)
    (fun _ _ e => Subtype.ext e) (smem_full_l I src tr) (KP.exists_pair K₀) Z.1 a b c
  have wU : M.mem ω U := we ▸ w.property
  have room n (nw : M.mem n ω) := tr ω wU n nw
  have fRoom {f} (fn : M.IsSetFunctionFromTo I f ω X.val) :=
    kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer wU X.property fn
  constructor
  · intro h E₀ F n r i f D space pg hr iw f₀ dX
    obtain_dep ⟨b,bw,bound⟩ := sbound_exists_l I Z hw pg
    have nU := room n pg.1
    have nω := (hw.isOrdinal K).transitive n pg.1 r hr
    have ff := (space f).mp f₀
    have funF := sfm_letter_function_l K hw pg pair letters
    let n₁ : N.Domain := ⟨n,nU⟩
    let b₁ : N.Domain := ⟨b,room b bw⟩
    let F₁ : N.Domain := ⟨F,kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer nU L.property funF⟩
    let r₁ : N.Domain := ⟨r,room r nω⟩
    let i₁ : N.Domain := ⟨i,room i iw⟩
    let f₁ : N.Domain := ⟨f,fRoom ff⟩
    let D₁ : N.Domain := ⟨D,tr _ X.property D dX⟩
    have fn := fn0_of_function_l K funF
    have valid := (kh_program_guard_l CM src tr K₀ w b₁ n₁ L F₁).mpr (we.symm ▸ fb_program_of_l K pg bw bound fn)
    have ff₁ := (kh_function_iff_l CM src tr K₀ w X f₁).mpr (we.symm ▸ fn0_of_function_l K ff)
    obtain_dep ⟨A,aX,check⟩ := h b₁ n₁ F₁ r₁ i₁ f₁ D₁ valid
      ((mem r₁ n₁).mpr hr) ((mem i₁ w).mpr (we.symm ▸ iw)) ff₁ ((mem D₁ X).mpr dX)
    refine ⟨A.val,(mem A X).mp aX,fun x xX => ?_⟩
    let x₁ : N.Domain := ⟨x,tr _ X.property x xX⟩
    have query := kh_unary_hc_l CM hw reg wχ layer src K₀ w X R J L n₁ F₁ r₁ i₁ f₁ x₁
      we words pg fn hr space f₀ iw xX
    exact (entry x₁ A R).symm.trans ((check x₁ ((mem x₁ X).mpr xX)).trans
      (and_congr (entry x₁ D₁ R) query))
  · intro h b n F r i f D valid hr hi ff dX
    have check := (kh_program_guard_l CM src tr K₀ w b n L F).mp valid
    have check' : Fb_program_d K ω b.val n.val L.val F.val := we ▸ check
    have pg := (check'.read_l Z hw).1
    have hr' := (mem r n).mp hr
    have hi' : M.mem i.val ω := we ▸ (mem i w).mp hi
    have fn : Fn0_d ω X.val f.val := we ▸ (kh_function_iff_l CM src tr K₀ w X f).mp ff
    obtain ⟨E₀,space⟩ := ZF.exists_functionSpace Z I ω X.val
    have f₀ := (space f.val).mpr (fn0_function_l K fn)
    obtain_dep ⟨A,aX,read⟩ := h E₀ F.val n.val r.val i.val f.val D.val space pg hr' hi' f₀ ((mem D X).mp dX)
    let A₁ : N.Domain := ⟨A,tr _ X.property A aX⟩
    refine ⟨A₁,(mem A₁ X).mpr aX,fun x xX => ?_⟩
    have xX' := (mem x X).mp xX
    have query := kh_unary_hc_l CM hw reg wχ layer src K₀ w X R J L n F r i f x
      we words pg check'.2.2.1 hr' space f₀ hi' xX'
    exact (entry x A₁ R).trans ((read x.val xX').trans (and_congr (entry x D R).symm query.symm))

end YesMetaZFC.SetTheory.Pmax
end _merged_1_NativeHCSeparation

section _merged_2_NativeHC
/-! # 普通条件的全部局部资格在遗传可数层中的表达 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

attribute [local simp] co_circle_axioms_closed_l co_native_fields_closed_l

variable (K : M.Models KP) in
/-- 条件的局部公理用同一实际成员结构检查，并逐一核验全部模式。 -/
set_predicate Co_native_hc_d / co_native_hc_m (ω p X J a c R k L) in M using K, K.1, (kp_pair_l K) :=
  ⟪rt_tuple_sat_l(consₛ(X,consₛ(J,constₛ(1,a))),p) ∧ Co_member0_d(c,X,R) ∧
    (∃ f, Co_inj0_d(X,ω,f)) ∧ ω ∈ X ∧ k ∈ X ∧ J ∈ X ∧ a ∈ X ∧
    rr_truth_sat_l[co_circle_axioms_m] (X,R,constₛ(1,k)) ∧ Sc_trans_cover_d(X) ∧
    Co_collect_hc_d(ω,X,L) ∧ rr_truth_sat_l[co_native_fields_m] (X,R,rowₛ[ω,k,J,a]) ∧ Id_bounded_d(k,J) ∧
    ∃ D E, Sh_sequences_check_d(ω,X,D) ∧ sh_product_sat_l(E,X,X) ∧
      Co_sep_hc_d(ω,X,R,D,L) ∧ Co_branch_hc_d(ω,X,R,k,D,L,E)⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 遗传片段对原小模型的成员呈示是满同构。固定有限公式的所有量词在同一载体上求值。 -/
theorem kh_rr_truth_iff_l {U d Q : M.Domain} (src : Smem_d I d U Q) (tr : M.TransitiveSet U)
    (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (X R : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    {n} (φ : Formula 1 (n+1)) (v : Fin (n+1) → (smdl_structure_l I (R := Q) src.1.2.1).Domain) :
    Rr_truth_d (kp_pair_l K₀) X R φ v ↔ Rr_truth_d I X.val R.val φ (fun i => (v i).val) := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  have read (h : ∀ i, N.mem (v i) X) :
      let h' i := (mem (v i) X).mp (h i)
      Formula.satisfies (⟨fun i => ⟨v i,h i⟩,fun _ => ⟨v 0,h 0⟩⟩ :
        Env (smdl_structure_l (kp_pair_l K₀) (R := R) ⟨v 0,h 0⟩) (n+1)) φ ↔
      Formula.satisfies (⟨fun i => ⟨(v i).val,h' i⟩,fun _ => ⟨(v 0).val,h' 0⟩⟩ :
        Env (smdl_structure_l I (R := R.val) ⟨(v 0).val,h' 0⟩) (n+1)) φ := by
    let L := smdl_structure_l (kp_pair_l K₀) (R := R) ⟨v 0,h 0⟩
    let L' := smdl_structure_l I (R := R.val) ⟨(v 0).val,(mem (v 0) X).mp (h 0)⟩
    let f (a : L.Domain) : L'.Domain := ⟨a.val.val,(mem a.val X).mp a.property⟩
    have onto : Function.Surjective f := fun a =>
      ⟨⟨⟨a.val,tr X.val X.property a.val a.property⟩,(mem _ X).mpr a.property⟩,Subtype.ext rfl⟩
    have edges (a b : L.Domain) : L.mem a b ↔ L'.mem (f a) (f b) :=
      image_entry_iff_l e ei full (KP.exists_pair K₀) Z.1 a.val b.val R
    exact formula_image_l f onto edges φ _
  exact ⟨fun ⟨h,t⟩ => ⟨fun i => (mem (v i) X).mp (h i),(read h).mp t⟩,
    fun ⟨h,t⟩ => ⟨fun i => (mem (v i) X).mpr (h i),(read (fun i => (mem (v i) X).mpr (h i))).mpr t⟩⟩

theorem co_native_hc_iff_l {ω χ U d Q P : M.Domain} (hw : M.IsOmega ω)
    (reg : M.IsRegularCardinal I χ) (wχ : M.mem ω χ) (layer : H_d I χ U)
    (src : Smem_d I d U Q) (K₀ : (smdl_structure_l I (R := Q) src.1.2.1).Models KP)
    (w p X J a c R k L : (smdl_structure_l I (R := Q) src.1.2.1).Domain)
    (we : w.val = ω) (pair : M.IsCartesianProduct I P ω ω) (letters : M.IsCartesianProduct I L.val ω P) :
    Co_native_hc_d K₀ w p X J a c R k L ↔ Co_condition_base_d Z ω p.val X.val J.val a.val c.val R.val k.val := by
  let N := smdl_structure_l I (R := Q) src.1.2.1
  have tr := ZF.h_transitive_l I Z layer
  have mem (a b : N.Domain) := smem_member_l I src.1 src.2 a b
  let e : N.Domain → M.Domain := Subtype.val
  have tag : @Rt_tuple_d N 2 (fun i => [X,J,a].get i) p ↔
      @Rt_tuple_d M 2 (fun i => [X.val,J.val,a.val].get i) p.val := by
    let ρ : Env N 4 := ⟨fun i => [X,J,a,p].get i,fun _ => w⟩
    let t (i : Fin 3) : Term 4 := .bound (i.castAdd 1)
    have d₀ : (fun i : Fin 3 => (t i).eval ρ) = (fun i => [X,J,a].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
    have d₁ : (fun i : Fin 3 => (t i).eval (image_env_l e ρ)) = (fun i => [X.val,J.val,a.val].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))
    have h := (rt_tuple0_sat_l K₀.1 ρ t (.bound 3)).symm.trans
      ((smem_delta_image_l I src tr (rt_tuple0_delta_l t (.bound 3)) ρ).trans
        (rt_tuple0_sat_l Z.1 (image_env_l e ρ) t (.bound 3)))
    change @Rt_tuple_d N 2 (fun i => (t i).eval ρ) p ↔
      @Rt_tuple_d M 2 (fun i => (t i).eval (image_env_l e ρ)) p.val at h
    exact (Iff.of_eq (congrArg (fun v => @Rt_tuple_d N 2 v p) d₀)).symm.trans
      (h.trans (Iff.of_eq (congrArg (fun v => @Rt_tuple_d M 2 v p.val) d₁)))
  have root : Co_member0_d c X R ↔ Co_member0_d c.val X.val R.val := by
    let ρ : Env N 3 := ⟨fun i => [c,X,R].get i,fun _ => w⟩
    exact (co_member0_sat_l K₀.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((smem_delta_image_l I src tr (co_member0_delta_l ..) ρ).trans (co_member0_sat_l Z.1 (image_env_l e ρ) ..))
  have inj (f : N.Domain) : Co_inj0_d X w f ↔ Co_inj0_d X.val ω f.val := by
    let ρ : Env N 3 := ⟨fun i => [X,w,f].get i,fun _ => w⟩
    exact we ▸ (co_inj0_sat_l K₀.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((smem_delta_image_l I src tr (co_inj0_delta_l ..) ρ).trans (co_inj0_sat_l Z.1 (image_env_l e ρ) ..))
  have trans : Sc_trans_cover_d X ↔ Sc_trans_cover_d X.val := by
    let ρ : Env N 1 := ⟨fun _ => X,fun _ => X⟩
    have δ : (sc_trans_cover_m (.newest : Term 1)).IsDelta0 :=
      .forallMem _ (.existsMem _ (.conj (Formula.isTransitive_delta0 _) (.mem ..)))
    exact (sc_trans_cover_sat_l ρ .newest).symm.trans
      ((smem_delta_image_l I src tr δ ρ).trans (sc_trans_cover_sat_l (image_env_l e ρ) .newest))
  have bound : Id_bounded_d k J ↔ Id_bounded_d k.val J.val := by
    let ρ : Env N 2 := ⟨Fin.cases k (fun _ => J),fun _ => k⟩
    exact (id_bounded_sat_l ρ (.bound 0) (.bound 1)).symm.trans
      ((smem_delta_image_l I src tr (id_bounded_delta_l ..) ρ).trans (id_bounded_sat_l (image_env_l e ρ) ..))
  have fixed := kh_rr_truth_iff_l CM src tr K₀ X R co_circle_axioms_m (fun _ : Fin 1 => k)
  let v := Surface.sp_cons w (Surface.sp_cons k (Surface.sp_cons J (Surface.sp_cons a Fin.elim0)))
  have native := kh_rr_truth_iff_l CM src tr K₀ X R co_native_fields_m v
  have fields : (fun i : Fin 4 => (v i).val) = Surface.sp_cons ω
      (Surface.sp_cons k.val (Surface.sp_cons J.val (Surface.sp_cons a.val Fin.elim0))) :=
    funext (Fin.cases we (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  have wU : M.mem ω U := we ▸ w.property
  have word (D : N.Domain) : Sh_sequences_check_d w X D ↔ Fseq_space_d I ω X.val D.val :=
    we ▸ kh_words_iff_l CM layer reg src K₀ w X D (we.symm ▸ hw) (we.symm ▸ wχ)
  have product (E : N.Domain) :
      N.IsCartesianProduct (kp_pair_l K₀) E X X ↔ M.IsCartesianProduct I E.val X.val X.val := by
    let ρ : Env N 2 := ⟨Fin.cases E (fun _ => X),fun _ => X⟩
    exact (sh_product_sat_l K₀ ρ (.bound 0) (.bound 1) (.bound 1)).symm.trans
      ((smem_delta_image_l I src tr (sh_product_delta_l ..) ρ).trans
        (sh_product_sat_l K (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 1)))
  have cover := co_collect_hc_iff_l CM hw reg wχ layer src K₀ w X L we pair letters
  constructor
  · rintro ⟨tp,ch,⟨f,fi⟩,wX,kX,jX,aX,fx,tc,col,nt,bd,D,E,seq,pr,sep,branch⟩
    have chart := root.mp ch
    have tX := ((co_member0_iff_l K).mp chart).1
    have words := (word D).mp seq
    have hn : Rr_truth_d I X.val R.val co_native_fields_m _ := fields ▸ native.mp nt
    exact_pack ⟨tag.mp tp,chart,⟨f.val,(inj f).mp fi⟩,we ▸ (mem w X).mp wX,(mem k X).mp kX,(mem J X).mp jX,
      (mem a X).mp aX,⟨fixed.mp fx,(co_sep_hc_iff_l CM hw reg wχ layer src K₀ w X R D L we words pair letters).mp sep,
        (co_branch_hc_iff_l CM hw reg wχ layer src K₀ w X R k D L E we words pair letters
          ((product E).mp pr) (tX k.val ((mem k X).mp kX))).mp branch⟩,trans.mp tc,cover.mp col,hn,bound.mp bd⟩
  · rintro ⟨tp,ch,⟨f,fi⟩,wX,kX,jX,aX,⟨fx,sep,branch⟩,tc,col,nt,bd⟩
    have tX := ((co_member0_iff_l K).mp ch).1
    have fU := kq_function_hmem_l Z hw reg.isLimitOrdinal wχ layer X.property wU ((co_inj0_iff_l K).mp fi).1
    let f₁ : N.Domain := ⟨f,fU⟩
    obtain_dep ⟨D,dU,words⟩ := ZFC.h_fseq_l CM hw reg wχ layer X.property
    let D₁ : N.Domain := ⟨D,dU⟩
    obtain_dep ⟨E,pr⟩ := ZF.exists_cartesianProduct Z I X.val X.val
    let E₁ : N.Domain := ⟨E,ZFC.h_product_l CM hw reg wχ layer X.property X.property pr⟩
    exact_pack ⟨tag.mpr tp,root.mpr ch,⟨f₁,(inj f₁).mpr fi⟩,(mem w X).mpr (we.symm ▸ wX),
      (mem k X).mpr kX,(mem J X).mpr jX,(mem a X).mpr aX,fixed.mpr fx,trans.mpr tc,cover.mpr col,
      native.mpr (fields.symm ▸ nt),bound.mpr bd,D₁,E₁,(word D₁).mpr words,(product E₁).mpr pr,
      (co_sep_hc_iff_l CM hw reg wχ layer src K₀ w X R D₁ L we words pair letters).mpr sep,
      (co_branch_hc_iff_l CM hw reg wχ layer src K₀ w X R k D₁ L E₁ we words pair letters pr (tX _ kX)).mpr branch⟩

private noncomputable def co_base_hc_body_m : Formula 1 9 :=
  co_native_hc_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8)

private theorem co_base_hc_closed_l : co_base_hc_body_m.FreeClosed :=
  co_native_hc_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl

/-- 原三元组、成员图、根高度与固定语法字母域是同一有限句子的自由参数。 -/
noncomputable def co_base_hc_m : Kh_form_m 9 := Kh_form_m.of_formula_l co_base_hc_body_m co_base_hc_closed_l

theorem co_base_hc_truth_l {ω Ω A p X J a c R k P L : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (pair : M.IsCartesianProduct I P ω ω)
    (letters : M.IsCartesianProduct I L ω P) :
    let v : Fin 9 → M.Domain := fun i => [ω,p,X,J,a,c,R,k,L].get i
    (∀ i, Hmem_d I Ω (v i)) →
    (Kh_truth_d A (Hmem_d I Ω) co_base_hc_m v ↔ Co_condition_base_d Z ω p X J a c R k) := by
  intro v own
  obtain_dep ⟨id,ii⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨id,ii.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,id,ii.1⟩ hΩ
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z reg.isCardinal
  obtain_dep ⟨d,Q,src⟩ := il_smem_exists_l K ⟨ω,(hH ω).mpr (own 0)⟩
  let N := smdl_structure_l I (R := Q) src.1.2.1
  let K₀ := mh_h_kp_l CM hw reg.isLimitOrdinal wΩ hH src
  let u (i : Fin 9) : N.Domain := ⟨v i,(hH _).mpr (own i)⟩
  let ρ : Env N 9 := ⟨u,fun _ => u 0⟩
  have P₀ : (fun y => M.mem y H) = Hmem_d I Ω := funext fun y => propext (hH y)
  have sat := kh_smem_truth_l I Z.1 A src (ZF.h_transitive_l I Z hH) co_base_hc_body_m co_base_hc_closed_l ρ
  have truth : Kh_truth_d A (Hmem_d I Ω) co_base_hc_m v ↔ Formula.satisfies ρ co_base_hc_body_m := by
    rw [← P₀]
    exact sat
  refine truth.trans ?_
  refine (co_native_hc_sat_l K₀ co_circle_axioms_closed_l co_native_fields_closed_l ρ
    (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8)).trans ?_
  exact co_native_hc_iff_l CM hw reg wΩ hH src K₀ (u 0) (u 1) (u 2) (u 3) (u 4) (u 5) (u 6) (u 7) (u 8)
    rfl pair letters

/-- 局部资格自身提供可数坏史检验所需的根 KP、分离和统一化。 -/
theorem co_base_iter_hc_l {ω Ω A z p X J a c R k P L C : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (base : Co_condition_base_d Z ω p X J a c R k) (pair : M.IsCartesianProduct I P ω ω)
    (letters : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    let v : Fin 7 → M.Domain := fun i => [ω,L,C,z,k,J,c].get i
    Kh_truth_d A (Hmem_d I Ω) co_iterable_hc_m v ↔ Co_iterable_d Z ω Ω z c k J := by
  obtain_dep ⟨_,chart,⟨f,fi⟩,wX,kX,jX,aX,circle,cover,collect,fields,_⟩ := base
  obtain_dep ⟨tr,src⟩ := (co_member0_iff_l K).mp chart
  let N := smdl_structure_l I (R := R) src.1.2.1
  let K₀ := co_circle_code_kp_l Z hw src tr kX circle cover collect
  let v : Fin 4 → N.Domain := fun i => [⟨ω,wX⟩,⟨k,kX⟩,⟨J,jX⟩,⟨a,aX⟩].get i
  have agree : (fun i => (v i).val) = Surface.sp_cons ω
      (Surface.sp_cons k (Surface.sp_cons J (Surface.sp_cons a Fin.elim0))) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
  have sat := (rr_truth_native_l I src.1.2.1 co_native_fields_m co_native_fields_closed_l v).mp (agree.symm ▸ fields)
  obtain_dep ⟨ow,height,_⟩ := (co_native_fields_l K₀ (v 0) (v 1) (v 2) (v 3)).mp sat
  obtain_dep ⟨th,un⟩ := co_condition_theory_l Z wf hw src tr K₀ ow height
    ((co_circle_code_iff_l Z wf hw src tr kX (kp_pair_l K₀)).mp circle)
  obtain_dep ⟨_,read⟩ := co_iterable_hc_truth_l CM (A := A) wf hw hΩ zero src tr
    ⟨f,(co_inj0_iff_l K).mp fi⟩ kX jX K₀ th un pair letters codes
  obtain_dep ⟨id,ii⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨id,ii.1⟩
  have P₀ : Kh_counted_d ω = Hmem_d I Ω := funext fun x => propext (kc_cover_hmem_l Z (x := x) hΩ wΩ)
  exact P₀ ▸ read

end YesMetaZFC.SetTheory.Pmax
end _merged_2_NativeHC
