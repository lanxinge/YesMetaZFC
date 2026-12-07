import YesMetaZFC.Model.SetTheory.Internal.SmallSkolemSyntax
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism
import YesMetaZFC.SetTheory.Descriptive.Coding.Prefix
import YesMetaZFC.Model.SetTheory.Internal.Countable
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.CountablePair

section _merged_0_FiniteVerification
/-! # 原关系初等图的有限赋值检验

真值检验只读取一个程序用到的有限坐标。完整赋值用于与原 `Smap_d` 作双向比较。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两个原模型在一个内部有限程序的有限赋值上逐行比较。 -/
noncomputable def Smf_agree_d (ω X R Y S j : M.Domain) : Prop :=
  ∀ {b n F E D}, M.mem b ω → Sfm_d I ω n F → Sbound_d I F b →
    M.IsFunctionSpace I E b X → M.IsFunctionSpace I D b Y →
    ∀ r, M.mem r n → Smap_row_d I b X R E Y S D F n j r

theorem smf_assignment_l {b X Y j f g : M.Domain}
    (hf : Fn0_d b X f) (hj : Fn0_d X Y j) (hg : Fn0_d b Y g) :
    Smap_assign_d I b j f g ↔ Cp0_d b X Y f j g := by
  refine ⟨fun h => ⟨hg,fun i hi => ?_⟩,fun h i hi x y ix xy => ?_⟩
  · obtain_dep ⟨x,hx,ix⟩ := hf.2.1 i hi
    obtain_dep ⟨y,hy,xy⟩ := hj.2.1 x hx
    exact_pack ⟨x,hx,y,hy,ix,xy,h i hi x y ix xy⟩
  · exact (h.value_l hf hj ix).mpr xy

private theorem smf_cut_agree_l {b s f : M.Domain} (cut : M.IsRestrictionOf I s f b) :
    Senv_agree_d I b f s := fun i x hi => ⟨fun h => (cut.2 i x).mpr ⟨hi,h⟩,
      fun h => ((cut.2 i x).mp h).2⟩

/-- 有限比较恢复全内部初等性，程序长度与赋值域均遍历原模型的整个 ω。 -/
theorem smap_finite_iff_l {ω c d X R Y S j : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (dst : Smdl_d I d Y S) :
    Smap_d I ω c d X Y j ↔ M.IsSetInjectionFromTo I j X Y ∧ Smf_agree_d Z ω X R Y S j := by
  obtain_dep ⟨E,hE⟩ := ZF.exists_functionSpace Z I ω X
  obtain_dep ⟨D,hD⟩ := ZF.exists_functionSpace Z I ω Y
  constructor
  · intro map
    refine ⟨map.1,?_⟩
    intro b n F A B bω prog bound hA hB r hr s t hs ht st
    obtain_dep ⟨x,hx⟩ := src.2.1
    obtain_dep ⟨f,ff,cut,_⟩ := ds_extend_l I Z hw bω ((hA s).mp hs) hx
    obtain_dep ⟨g,gg,assign⟩ := smap_assign_exists_l I Z map.1.1 ff
    have bg := hw.transitive kp b bω
    have gt : Senv_agree_d I b g t := by
      intro i y hi
      obtain_dep ⟨x,hx,ix⟩ := ((hA s).mp hs).2.2 i hi
      obtain_dep ⟨z,_,xz⟩ := map.1.1.2.2 x hx
      have iz := assign i (bg i hi) x z ((cut.2 i x).mp ix).2 xz
      have tz := st i hi x z ix xz
      exact ⟨fun h => gg.1.2 i y z h iz ▸ tz,
        fun h => ((hB t).mp ht).1.2 i y z h tz ▸ iz⟩
    have left := ssat_spaces_l I Z (R := R) prog bound hE hA bg (fun _ h => h) hr ((hE f).mpr ff) hs
      (smf_cut_agree_l Z cut)
    have right := ssat_spaces_l I Z (R := S) prog bound hD hB bg (fun _ h => h) hr ((hD g).mpr gg) ht gt
    exact left.symm.trans ((map.ssat_l I Z.1 src dst prog hr hE hD ((hE f).mpr ff) ((hD g).mpr gg) assign).trans right)
  · rintro ⟨hj,checks⟩
    obtain_dep ⟨C,hC⟩ := scode_exists_l I Z hw
    refine ⟨hj,C,hC,fun a f g ha hf hg assign => ?_⟩
    obtain_dep ⟨n,F,r,code⟩ := (hC a).mp ha
    obtain_dep ⟨b,bω,bound⟩ := sbound_exists_l I Z hw code.2.1
    have bg := hw.transitive kp b bω
    obtain_dep ⟨s,sf,cut,_⟩ := ds_prefix_l I Z hw hf bω
    obtain_dep ⟨t,tf,cut',_⟩ := ds_prefix_l I Z hw hg bω
    obtain_dep ⟨A,hA⟩ := ZF.exists_functionSpace Z I b X
    obtain_dep ⟨B,hB⟩ := ZF.exists_functionSpace Z I b Y
    have st : Smap_assign_d I b j s t := fun i hi x y ix xy =>
      (cut'.2 i y).mpr ⟨hi,assign i (bg i hi) x y ((cut.2 i x).mp ix).2 xy⟩
    have left := ssat_spaces_l I Z (R := R) code.2.1 bound hE hA bg (fun _ h => h) code.2.2
      ((hE f).mpr hf) ((hA s).mpr sf) (smf_cut_agree_l Z cut)
    have right := ssat_spaces_l I Z (R := S) code.2.1 bound hD hB bg (fun _ h => h) code.2.2
      ((hD g).mpr hg) ((hB t).mpr tf) (smf_cut_agree_l Z cut')
    exact (satisfies_decode_l I Z.1 src code hE).trans (left.trans
      ((checks bω code.2.1 bound hA hB r code.2.2 s t ((hA s).mpr sf) ((hB t).mpr tf) st).trans
        (right.symm.trans (satisfies_decode_l I Z.1 dst code hD).symm)))

end YesMetaZFC.SetTheory.Internal

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate_rule smf_comp := cp0_sat_l

set_predicate Smf_test_d / smf_test_m (b n X Y j E D C H U V) in M :=
  ⟪∀ r ∈ n, ∀ s ∈ E, ∀ t ∈ D, smf_comp(b,X,Y,s,j,t) →
    (Fv_at_d(C,H,r,s) ↔ Fv_at_d(U,V,r,t))⟫

theorem smf_test_delta_l {m} (b n X Y j E D C H U V : Term m) :
    (smf_test_m b n X Y j E D C H U V).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (cp0_delta_l ..) (.iff (fv_at_delta_l ..) (fv_at_delta_l ..)))))

variable (kp : M.Models KP) in
set_predicate Smf_cert_d / smf_cert_m (b n L F X R Y S j J K E D C H U V) in M using kp :=
  ⟪Fv_space_d(b,X,J,E) ∧ Fv_space_d(b,Y,K,D) ∧
    Fv_eval_d(b,X,R,E,n,L,F,C,H) ∧ Fv_eval_d(b,Y,S,D,n,L,F,U,V) ∧ Smf_test_d(b,n,X,Y,j,E,D,C,H,U,V)⟫

theorem smf_cert_delta_l {m} (b n L F X R Y S j J K E D C H U V : Term m) :
    (smf_cert_m b n L F X R Y S j J K E D C H U V).IsDelta0 :=
  .conj (fv_space_delta_l ..) (.conj (fv_space_delta_l ..) (.conj (fv_eval_delta_l ..)
    (.conj (fv_eval_delta_l ..) (smf_test_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 有限表取真实求值的值域。每一行是有限赋值空间的子集。 -/
private theorem smf_evaluation_l {ω b n L F : M.Domain} (hw : M.IsOmega ω)
    (program : Fb_program_d kp ω b n L F) (X R : M.Domain) :
    ∃ E C H, M.IsFunctionSpace I E b X ∧ Fv_eval_d kp b X R E n L F C H := by
  obtain_dep ⟨E,space⟩ := ZF.exists_functionSpace Z I b X
  obtain_dep ⟨H,ev⟩ := seval_exists_l I Z X R E F (program.read_l Z hw).1.2.1.1
  obtain_dep ⟨C,range⟩ := ZF.exists_range_of_setFunction Z I ev.1.2.1 ev.1.2.2
  have fn : M.IsSetFunctionFromTo I H n C := ⟨ev.1.2.1,ev.1.2.2,fun a ha =>
    ((ev.1.2.2 a).mp ha).imp fun x hx => ⟨(range x).mpr ⟨a,hx⟩,hx⟩⟩
  exact ⟨E,C,H,space,fv_eval_of_l Z hw program space ev (fn0_of_function_l kp fn)⟩

/-- 原初等箭头等价于每个合法程序都具有双边的实际有界真值证书。 -/
theorem smap_finite_cert_iff_l {ω c d X R Y S j J K : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d I c X R) (dst : Smdl_d I d Y S)
    (hJ : Fseq_space_d I ω X J) (hK : Fseq_space_d I ω Y K) :
    Smap_d I ω c d X Y j ↔ M.IsSetInjectionFromTo I j X Y ∧
      ∀ b n L F, Fb_program_d kp ω b n L F → ∃ E D C H U V,
        Smf_cert_d kp b n L F X R Y S j J K E D C H U V := by
  rw [smap_finite_iff_l Z hw src dst]
  refine ⟨?_,?_⟩
  · rintro ⟨hj,check⟩
    refine ⟨hj,fun b n L F p => ?_⟩
    obtain_dep ⟨E,C,H,hE,vE⟩ := smf_evaluation_l Z hw p X R
    obtain_dep ⟨D,U,V,hD,vD⟩ := smf_evaluation_l Z hw p Y S
    refine_pack ⟨E,D,C,H,U,V,(fv_space_l kp p.1 hJ).mpr hE,(fv_space_l kp p.1 hK).mpr hD,vE,vD,?_⟩
    intro r hr s hs t ht e
    have a := (smf_assignment_l Z (fn0_of_function_l kp ((hE s).mp hs))
      (fn0_of_function_l kp hj.1) (fn0_of_function_l kp ((hD t).mp ht))).mpr e
    have tests := check p.1 (p.read_l Z hw).1 (p.read_l Z hw).2 hE hD r hr s t hs ht a
    exact (vE.truth_l Z hw p hE hr).trans (tests.trans (vD.truth_l Z hw p hD hr).symm)
  · rintro ⟨hj,check⟩
    refine ⟨hj,?_⟩
    intro b n F E D bω prog bound hE hD r hr s t hs ht a
    obtain_dep ⟨L,range⟩ := ZF.exists_range_of_setFunction Z I prog.2.1.2.1 prog.2.1.2.2
    have fn : M.IsSetFunctionFromTo I F n L := ⟨prog.2.1.2.1,prog.2.1.2.2,fun i hi =>
      ((prog.2.1.2.2 i).mp hi).imp fun x hx => ⟨(range x).mpr ⟨i,hx⟩,hx⟩⟩
    have p := fb_program_of_l kp prog bω bound (fn0_of_function_l kp fn)
    obtain_dep ⟨A,B,C,H,U,V,hA,hB,vA,vB,tests⟩ := check b n L F p
    have ea := Z.1.eq_of_same_members A E (fun x => ((fv_space_l kp bω hJ).mp hA x).trans (hE x).symm)
    have eb := Z.1.eq_of_same_members B D (fun x => ((fv_space_l kp bω hK).mp hB x).trans (hD x).symm)
    subst A B
    have e := (smf_assignment_l Z (fn0_of_function_l kp ((hE s).mp hs))
      (fn0_of_function_l kp hj.1) (fn0_of_function_l kp ((hD t).mp ht))).mp a
    exact (vA.truth_l Z hw p hE hr).symm.trans ((tests r hr s hs t ht e).trans (vB.truth_l Z hw p hD hr))

end YesMetaZFC.SetTheory.Internal
end _merged_0_FiniteVerification

section _merged_1_FiniteTruthTable
/-! # 可数结构的整张有限赋值真值表 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention}

variable (I₀ : 𝒞.Interpretation M) (hE : Extensional M) in
set_predicate Sft_query_d / sft_query_m (ω X R a s) in M using I₀, hE :=
  ⟪∃ b ∈ ω, ∃ n F r E, sformula_sat_l(ω,a,n,F,r) ∧ sbound_sat_l(F,b) ∧
    Formula.satisfies_isFunctionSpace_iff(E,b,X) ∧ s ∈ E ∧ ssat_sat_l(X,R,E,F,n,r,s)⟫

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 赋值本身唯一确定长度，公式码唯一确定程序及查询行。 -/
theorem sft_query_l {ω X R a s b n F r E : M.Domain}
    (h : Sformula_d I ω a n F r) (hb : M.mem b ω) (bound : Sbound_d I F b)
    (space : M.IsFunctionSpace I E b X) (hs : M.mem s E) :
    Sft_query_d I ω X R a s ↔ Ssat_d I X R E F n r s := by
  refine ⟨?_,fun hq => ⟨b,hb,n,F,r,E,h,bound,space,hs,hq⟩⟩
  rintro ⟨l,_,m,G,j,D,h',_,sp,ds,hs⟩
  obtain ⟨rfl,rfl,rfl⟩ := sformula_unique_l I Z.1 h' h
  have e := ((sp s).mp ds).2.1.eq Z.1 ((space s).mp ‹M.mem s E›).2.1
  subst l
  exact (Z.1.eq_of_same_members D E (fun x => (sp x).trans (space x).symm)) ▸ hs

/-- 有限真值表是公式码与有限赋值的一个关系子集。 -/
theorem sft_table_l (ω X R C J : M.Domain) :
    ∃ T, (∀ p, M.mem p T → ∃ a, M.mem a C ∧ ∃ s, M.mem s J ∧ KPair_d M p a s) ∧
      ∀ a s, Rd_entry_d a s T ↔ M.mem a C ∧ M.mem s J ∧ Sft_query_d I ω X R a s := by
  let ρ : Env M 3 := ⟨fun i => [ω,X,R].get i,fun _ => ω⟩
  let φ : BinarySchema 3 := {code := closedₛ sft_query_m (𝒞 := kpair_convention_l) (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  have sat a s : φ.denote ρ a s ↔ Sft_query_d I ω X R a s := readₛ sft_query_sat_l I Z.1 ((ρ.push a).push s) ..
  obtain_dep ⟨P,prod⟩ := KP.kprod_exists_l kp C J
  obtain_dep ⟨T,hT⟩ := ZF.separation_exists_d Z (UnarySchema.relationMember kpair_convention_l φ) ρ P
  refine ⟨T,fun p hp => (prod p).mp ((hT p).mp hp).1,fun a s => ⟨?_,?_⟩⟩
  · rintro ⟨p,c,hp⟩
    obtain_dep ⟨b,hb,t,ht,d⟩ := (prod p).mp ((hT p).mp hp).1
    obtain_dep ⟨b',t',d',f⟩ := (Formula.satisfies_relationMember_iff I φ ρ p).mp ((hT p).mp hp).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d'
    exact ⟨hb,ht,(sat a s).mp f⟩
  · rintro ⟨ha,hs,f⟩
    obtain_dep ⟨p,c⟩ := (I).total a s
    exact ⟨p,c,(hT p).mpr ⟨(prod p).mpr ⟨a,ha,s,hs,c⟩,
      (Formula.satisfies_relationMember_iff I φ ρ p).mpr ⟨a,s,c,(sat a s).mpr f⟩⟩⟩

/-- 对外可用的总表带自然数大小界，覆盖全部合法程序及全部内部有限赋值。 -/
theorem sft_countable_table_l {ω X R C J : M.Domain} (hw : M.IsOmega ω)
    (codes : Scode_d I ω C) (small : M.CardinalLessOrEqual I X ω) (space : Fseq_space_d I ω X J) :
    ∃ T, M.CardinalLessOrEqual I T ω ∧
      (∀ p, M.mem p T → ∃ a, M.mem a C ∧ ∃ s, M.mem s J ∧ KPair_d M p a s) ∧
      ∀ a s, Rd_entry_d a s T ↔ M.mem a C ∧ M.mem s J ∧ Sft_query_d I ω X R a s := by
  obtain_dep ⟨T,sub,read⟩ := sft_table_l Z ω X R C J
  obtain_dep ⟨P,prod⟩ := KP.kprod_exists_l kp C J
  obtain_dep ⟨f,hf⟩ := ZF.countable_product_l I Z hw (scode_countable_l I Z hw codes)
    (ZF.countable_fseq_l I Z hw small space) prod
  obtain_dep ⟨g,cut⟩ := ZF.exists_restriction Z I f T
  exact ⟨T,⟨g,cut.isSetFunctionFromTo hf.1 (fun p hp => (prod p).mpr (sub p hp)),fun a b x ax bx =>
    hf.2 a b x ((cut.2 a x).mp ax).2 ((cut.2 b x).mp bx).2⟩,sub,read⟩

end YesMetaZFC.SetTheory.Internal
end _merged_1_FiniteTruthTable
