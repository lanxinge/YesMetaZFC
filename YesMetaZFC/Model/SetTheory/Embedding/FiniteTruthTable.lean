import YesMetaZFC.Model.SetTheory.Embedding.FiniteVerification
import YesMetaZFC.Model.SetTheory.Internal.Countable
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.Card.CountablePair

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
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain ⟨P,prod⟩ := KP.kprod_exists_l kp C J
  obtain ⟨T,hT⟩ := ZF.separation_exists_d Z (UnarySchema.relationMember kpair_convention_l φ) ρ P
  refine ⟨T,fun p hp => (prod p).mp ((hT p).mp hp).1,fun a s => ⟨?_,?_⟩⟩
  · rintro ⟨p,c,hp⟩
    obtain ⟨b,hb,t,ht,d⟩ := (prod p).mp ((hT p).mp hp).1
    obtain ⟨b',t',d',f⟩ := (Formula.satisfies_relationMember_iff I φ ρ p).mp ((hT p).mp hp).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d'
    exact ⟨hb,ht,(sat a s).mp f⟩
  · rintro ⟨ha,hs,f⟩
    obtain ⟨p,c⟩ := (I).total a s
    exact ⟨p,c,(hT p).mpr ⟨(prod p).mpr ⟨a,ha,s,hs,c⟩,
      (Formula.satisfies_relationMember_iff I φ ρ p).mpr ⟨a,s,c,(sat a s).mpr f⟩⟩⟩

/-- 对外可用的总表带自然数大小界，覆盖全部合法程序及全部内部有限赋值。 -/
theorem sft_countable_table_l {ω X R C J : M.Domain} (hw : M.IsOmega ω)
    (codes : Scode_d I ω C) (small : M.CardinalLessOrEqual I X ω) (space : Fseq_space_d I ω X J) :
    ∃ T, M.CardinalLessOrEqual I T ω ∧
      (∀ p, M.mem p T → ∃ a, M.mem a C ∧ ∃ s, M.mem s J ∧ KPair_d M p a s) ∧
      ∀ a s, Rd_entry_d a s T ↔ M.mem a C ∧ M.mem s J ∧ Sft_query_d I ω X R a s := by
  obtain ⟨T,sub,read⟩ := sft_table_l Z ω X R C J
  obtain ⟨P,prod⟩ := KP.kprod_exists_l kp C J
  obtain ⟨f,hf⟩ := ZF.countable_product_l I Z hw (scode_countable_l I Z hw codes)
    (ZF.countable_fseq_l I Z hw small space) prod
  obtain ⟨g,cut⟩ := ZF.exists_restriction Z I f T
  exact ⟨T,⟨g,cut.isSetFunctionFromTo hf.1 (fun p hp => (prod p).mpr (sub p hp)),fun a b x ax bx =>
    hf.2 a b x ((cut.2 a x).mp ax).2 ((cut.2 b x).mp bx).2⟩,sub,read⟩

end YesMetaZFC.SetTheory.Internal
