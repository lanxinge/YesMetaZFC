import YesMetaZFC.SetTheory.Definitional.Project.FlatPairing
import YesMetaZFC.SetTheory.Foundation
import YesMetaZFC.SetTheory.KP.OrdinalCore
import YesMetaZFC.SetTheory.Ord.Arithmetic.Recursion
import YesMetaZFC.Tactic.Witness
/-!
# 最小归纳集与自然数归纳
本文件为对象公式 `isInductive`、`isOmega` 补上纸面语义，并从 ZF 的无穷与分离公理
构造最小归纳集。对已给定的最小归纳集，只用 KP 证明其序数性与非零极限性，
并整理出供序数算术复用的自然数归纳核。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- `set` 包含某个空集，并且对集合后继封闭。 -/
noncomputable def IsInductive (ℳ : Structure.{u}) (set : ℳ.Domain) : Prop := (∃ empty, (∀ value, ¬ ℳ.mem value empty) ∧
        ℳ.mem empty set) ∧
    ∀ predecessor, ℳ.mem predecessor set →
      ∃ successor,
        ℳ.SuccessorOf successor predecessor ∧
          ℳ.mem successor set
/-- `ω` 是包含于每个归纳集的归纳集。 -/
noncomputable def IsOmega (ℳ : Structure.{u}) (ω : ℳ.Domain) : Prop :=
  ℳ.IsInductive ω ∧
    ∀ set, ℳ.IsInductive set → ℳ.MemberSubset ω set
namespace IsOmega
/-- 外延结构中的最小归纳集唯一。 -/
theoremₛ eq_l {ℳ : Structure.{u}} (h : Extensional ℳ)
    {ω₀ ω₁ : ℳ.Domain} (h₀ : ℳ.IsOmega ω₀) (h₁ : ℳ.IsOmega ω₁) : ω₀ = ω₁ :=
  h.eq_of_same_members ω₀ ω₁ fun x => ⟨h₀.2 ω₁ h₁.1 x, h₁.2 ω₀ h₀.1 x⟩

/-- 任意空集都属于最小归纳集 `ω`。 -/
theoremₛ empty_mem_l .. (h)
    {ω z} (hω : ℳ.IsOmega ω) (hz : ∀ x, ¬ ℳ.mem x z) : ℳ.mem z ω := by
  obtain_dep ⟨e, he, heω⟩ := hω.1.1
  exact h.eq_of_empty_l he hz ▸ heω

/-- 最小归纳集包含某个序数一。 -/
theoremₛ exists_ordinalOne_mem .. (hω) :
    ∃ one, ℳ.IsOrdinalOne one ∧ ℳ.mem one ω := by
  obtain_dep ⟨zero, hZero, hZeroω⟩ := hω.1.1
  obtain_dep ⟨one, hSucc, hOneω⟩ := hω.1.2 zero hZeroω
  exact ⟨one, ⟨zero, hZero, hSucc⟩, hOneω⟩
/--
最小归纳集上的自然数归纳核。
性质只需在 `ω` 中可分离、对空集成立并且对后继封闭。
-/
theoremₛ induction .. (hω) (property : ℳ.Domain → Prop) (hPropertySet : ∃ propertySet, ∀ value,
      ℳ.mem value propertySet ↔
        ℳ.mem value ω ∧ property value) (hEmpty : ∀ empty, (∀ value, ¬ ℳ.mem value empty) → property empty) (hSuccessor : ∀ predecessor, ℳ.mem predecessor ω →
      property predecessor →
      ∀ successor, ℳ.SuccessorOf successor predecessor →
        property successor) :
    ∀ value, ℳ.mem value ω → property value := by
  obtain_dep ⟨S, hS⟩ := hPropertySet
  have hInd : ℳ.IsInductive S :=
    ⟨let ⟨e, he, heω⟩ := hω.1.1; ⟨e, he, (hS e).mpr ⟨heω, hEmpty e he⟩⟩,
     fun k hk =>
       let ⟨hkω, hpk⟩ := (hS k).mp hk
       let ⟨s, hs, hsω⟩ := hω.1.2 k hkω
       ⟨s, hs, (hS s).mpr ⟨hsω, hSuccessor k hkω hpk s hs⟩⟩⟩
  exact fun v hv => (hS v).mp (hω.2 S hInd v hv) |>.2
end IsOmega
end Structure
namespace Definitional
namespace Project
namespace Formula
/-- 对象公式中的归纳集定义与纸面语义一致。 -/
theoremₛ satisfies_isInductive_iff {ℳ : Structure.{u}}
    {depth : Nat} (env : Env ℳ depth) (set : Term depth) :
    satisfies env (isInductive set) ↔
      ℳ.IsInductive (set.eval env) := by
  simp only [isInductive, satisfies_conj_iff, satisfies_exists_iff,
    satisfies_forallMem_iff, satisfies_isEmpty_iff, satisfies_isSuccessor_iff,
    satisfies_mem_iff, Structure.IsInductive,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  rfl

set_predicate_rule isInductive := satisfies_isInductive_iff

/-- 对象公式中的最小归纳集定义与纸面语义一致。 -/
theoremₛ satisfies_isOmega_iff .. (env) (ω : Term depth) :
    satisfies env (isOmega ω) ↔
      ℳ.IsOmega (ω.eval env) := by
  simp only [isOmega, satisfies_conj_iff,
    satisfies_isInductive_iff, satisfies_forall_iff,
    satisfies_imp_iff, satisfies_subset_iff,
    Structure.IsOmega, Structure.MemberSubset,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]

set_predicate_rule isOmega := satisfies_isOmega_iff
end Formula
end Project
end Definitional
namespace Axioms
/-- 无穷公理的项目核语义正是存在归纳集。 -/
theoremₛ satisfies_infinity_iff {ℳ : Structure.{u}} (free : FreeVarId → ℳ.Domain) :
    Definitional.Project.Formula.satisfies ({ bound := Fin.elim0, free := free } : Env ℳ 0)
        infinity.formula ↔
      ∃ set, ℳ.IsInductive set := by
  unfold infinity
  dsimp only [Definitional.Project.Sentence.ofFormula]
  change
    Definitional.Project.Formula.satisfies ({ bound := Fin.elim0, free := free } : Env ℳ 0)
        (.existsE <| Definitional.Project.Formula.isInductive Definitional.Project.Term.newest) ↔
      ∃ set, ℳ.IsInductive set
  simp only [Definitional.Project.Formula.satisfies_exists_iff,
    Definitional.Project.Formula.satisfies_isInductive_iff,
    Definitional.Term.eval_newest]
end Axioms
namespace KP
/-- KP 的无穷公理给出一个归纳集。 -/
theoremₛ exists_inductive {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP) :
    ∃ set, ℳ.IsInductive set :=
  let free : FreeVarId → ℳ.Domain := fun _ => Classical.choice ℳ.nonempty
  (Axioms.satisfies_infinity_iff free).mp (hKP.2 Axioms.infinity Axiom.infinity free)
end KP
namespace ZF
/-- ZF 中存在最小归纳集。 -/
theoremₛ exists_omega {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF) :
    ∃ ω, ℳ.IsOmega ω := by
  obtain_dep ⟨ind, hInd⟩ := KP.exists_inductive (modelsKP hZF)
  letₛ ω := ⟪v ∈ ind | ∀ set, Definitional.Project.Formula.isInductive(set) → v ∈ set⟫
  refine ⟨ω, ⟨?_, ?_⟩, fun s hs v hv => (hω v).mp hv |>.2 s hs⟩
  · obtain_dep ⟨e, he, heInd⟩ := hInd.1
    refine ⟨e, he, (hω e).mpr ⟨heInd, fun s hs => ?_⟩⟩
    obtain_dep ⟨se, hse, hseMem⟩ := hs.1
    exact hZF.1.eq_of_empty_l he hse ▸ hseMem
  · intro k hk
    have hkData := (hω k).mp hk
    obtain_dep ⟨s, hs, hsInd⟩ := hInd.2 k hkData.1
    refine ⟨s, hs, (hω s).mpr ⟨hsInd, fun t ht => ?_⟩⟩
    obtain_dep ⟨ts, hts, htsMem⟩ := ht.2 k (hkData.2 t ht)
    exact Structure.SuccessorOf.eq hZF.1 hs hts ▸ htsMem
end ZF
namespace Structure.IsOmega
/-- 最小归纳集的每个成员都是序数；归纳性质采用等价的 Δ₀ 序数公式。 -/
theoremₛ members_areOrdinals {ℳ : Structure.{u}} (hKP : ℳ.Models SetTheory.KP)
    {ω : ℳ.Domain} (hω : ℳ.IsOmega ω) :
    ∀ x, ℳ.mem x ω → ℳ.IsOrdinal x :=
  hω.induction _
    (letₛ S := ⟪x ∈ ω | Ord(x)⟫ via₀ hKP in ⟨S, hS⟩)
    (fun _ h => Structure.IsOrdinal.of_no_members h)
    (fun _ _ h _ hs => KP.successor_isOrdinal hKP h hs)

/-- 对“包含于 ω”作 Δ₀ 归纳，得到最小归纳集的传递性。 -/
theoremₛ transitive .. (hKP) (hω) : ℳ.TransitiveSet ω :=
  hω.induction _
    (letₛ S := ⟪x ∈ ω | x ⊆ ω⟫ via₀ hKP in ⟨S, hS⟩)
    (fun _ hz x hx => (hz x hx).elim)
    (fun k hk sub _ hs x hx =>
      ((hs x).mp hx).elim (sub x) (fun eq => hKP.1.eq_of_same_members x k eq ▸ hk))

/-- `ω` 中每个非零成员都是某个仍属于 `ω` 的自然数的后继。 -/
theoremₛ exists_predecessor_of_mem_of_nonempty
    .. (hZF : ℳ.Models SetTheory.ZF)
    {ω number} (hω) (hNumberOmega : ℳ.mem number ω) (hNumberNonempty : ∃ member, ℳ.mem member number) :
    ∃ predecessor,
      ℳ.mem predecessor ω ∧
        ℳ.SuccessorOf number predecessor := by
  have hProp := hω.induction
    (fun c => (∀ m, ¬ ℳ.mem m c) ∨ ∃ p, ℳ.mem p ω ∧ ℳ.SuccessorOf c p)
    (letₛ D := ⟪x ∈ ω |
      (∀ y, y ∉ x) ∨ ∃ p ∈ ω, Definitional.Project.Formula.satisfies_isSuccessor_iff(x, p)⟫ in
      ⟨D, hD⟩)
    (fun _ h => Or.inl h)
    (fun p hp _ s hs => Or.inr ⟨p, hp, hs⟩)
    number hNumberOmega
  rcases hProp with hE | hS
  · obtain_dep ⟨m, hm⟩ := hNumberNonempty
    exact (hE m hm).elim
  · exact hS
/-- 最小归纳集由隶属关系良序。 -/
theoremₛ membershipWellOrder .. (hKP) (hω) :
    ℳ.MembershipWellOrder ω := by
  have hOrd := hω.members_areOrdinals hKP
  refine ⟨{
    irrefl := fun v hv hs => (hOrd v hv).wellOrder.linear.irrefl v hs hs
    trans := fun l _ m _ r hr hlm hmr => (hOrd r hr).transitive m hmr l hlm
    compare := fun l hl r hr => Structure.IsOrdinal.trichotomy hKP.1
      (hOrd l hl) (hOrd r hr) (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP l r)
  }, fun subset hSub hNe => ?_⟩
  obtain_dep ⟨min, hMinSub, hMin⟩ := KP.mem_minimal_exists_d hKP hNe
  refine ⟨min, hMinSub, fun v hvSub => ?_⟩
  rcases Structure.IsOrdinal.trichotomy hKP.1 (hOrd min (hSub min hMinSub))
      (hOrd v (hSub v hvSub)) (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP min v) with
    hSame | hMinV | hVMin
  · exact Or.inl hSame
  · exact Or.inr hMinV
  · exact (hMin v hvSub hVMin).elim
/-- 最小归纳集是序数。 -/
theoremₛ isOrdinal .. (hKP) (hω) :
    ℳ.IsOrdinal ω :=
  ⟨hω.transitive hKP, hω.membershipWellOrder hKP⟩
/-- 最小归纳集是非零极限序数。 -/
theoremₛ isLimitOrdinal .. (hKP) (hω) :
    ℳ.IsLimitOrdinal ω :=
  ⟨hω.isOrdinal hKP,
   let ⟨e, _, heω⟩ := hω.1.1; ⟨e, heω⟩,
   fun p hp => let ⟨s, hs, hsω⟩ := hω.1.2 p hp
     ⟨s, hsω, (hs p).mpr (Or.inr fun _ => Iff.rfl)⟩⟩
/-- 每个非零极限序数都包含最小归纳集中的全部自然数。 -/
theoremₛ subset_limitOrdinal .. (hKP)
    {ω α} (hω) (hα : ℳ.IsLimitOrdinal α) :
    ℳ.MemberSubset ω α := by
  apply hω.2 α
  constructor
  · letₛ empty := ⟪∅[ℳ]⟫ with hEmpty
    exact ⟨empty, hEmpty, Structure.IsOrdinal.empty_mem_of_nonempty hKP hα.1 hα.2.1 hEmpty⟩
  · intro p hp
    obtain_dep ⟨s, hs⟩ := KP.exists_successor hKP p
    obtain_dep ⟨l, hl, hpl⟩ := hα.2.2 p hp
    refine ⟨s, hs, ?_⟩
    rcases KP.ordinal_trichotomy_l hKP (KP.successor_isOrdinal hKP (hα.1.mem hp) hs) (hα.1.mem hl) with
      rfl | hsl | hls
    · exact hl
    · exact hα.1.transitive l hl s hsl
    · rcases (hs l).mp hls with hlp | hle
      · exact (hα.1.wellOrder.linear.irrefl p hp (hα.1.wellOrder.linear.trans p hp l hl p hp hpl hlp)).elim
      · exact (hα.1.wellOrder.linear.irrefl p hp (hKP.1.eq_of_same_members l p hle ▸ hpl)).elim
end Structure.IsOmega
namespace ZF
/-- 两个自然数的序数加法值仍是自然数。 -/
theoremₛ ordinalAddition_mem_omega
    {ℳ : Structure.{u}} (hZF : ℳ.Models SetTheory.ZF)
    {𝒞 : Definitional.Project.OrderedPairConvention} (𝕀 : 𝒞.Interpretation ℳ)
    {ω left right sum : ℳ.Domain} (hω : ℳ.IsOmega ω) (hLeft : ℳ.mem left ω) (hRight : ℳ.mem right ω) (hSum : ℳ.IsOrdinalAddition 𝕀 sum left right) :
    ℳ.mem sum ω := by
  refine hω.induction (fun c => ∀ v, ℳ.IsOrdinalAddition 𝕀 v left c → ℳ.mem v ω)
    (letₛ D := ⟪x ∈ ω |
      ∀ y, Definitional.Project.Formula.satisfies_isOrdinalAddition_iff(y, left, x) → y ∈ ω⟫ using 𝕀 in
      ⟨D, hD⟩)
    (fun _ he v hv => (ordinalAddition_zero_iff hZF 𝕀 he).mp hv ▸ hLeft)
    (fun k hk hkC s hs v hv => ?_)
    right hRight sum hSum
  obtain_dep ⟨p, hp, hvs⟩ :=
    (ordinalAddition_successor_iff hZF 𝕀 (hω.members_areOrdinals (ZF.modelsKP hZF) k hk) hs).mp hv
  obtain_dep ⟨sel, hSel, hSelω⟩ := hω.1.2 p (hkC p hp)
  exact Structure.SuccessorOf.eq hZF.1 hSel hvs ▸ hSelω
/-- 两个自然数的序数乘法值仍是自然数。 -/
theoremₛ ordinalMultiplication_mem_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω left right product} (hω hLeft hRight)
    (hProduct : ℳ.IsOrdinalMultiplication 𝕀 product left right) :
    ℳ.mem product ω := by
  refine hω.induction (fun c => ∀ v, ℳ.IsOrdinalMultiplication 𝕀 v left c → ℳ.mem v ω)
    (letₛ D := ⟪x ∈ ω |
      ∀ y, Definitional.Project.Formula.satisfies_isOrdinalMultiplication_iff(y, left, x) → y ∈ ω⟫ using 𝕀 in
      ⟨D, hD⟩)
    (fun _ he v hv => hω.empty_mem_l hZF.1
      ((ordinalMultiplication_zero_iff hZF 𝕀 (hω.members_areOrdinals (ZF.modelsKP hZF) left hLeft) he).mp hv))
    (fun k hk hkC s hs v hv => ?_)
    right hRight product hProduct
  have hKP := ZF.modelsKP hZF
  obtain_dep ⟨p, hp, hvAdd⟩ := (ordinalMultiplication_successor_iff hZF 𝕀
    (hω.members_areOrdinals hKP left hLeft)
    (hω.members_areOrdinals hKP k hk) hs).mp hv
  exact ordinalAddition_mem_omega hZF 𝕀 hω (hkC p hp) hLeft hvAdd
/-- 两个自然数的序数幂值仍是自然数。 -/
theoremₛ ordinalExponentiation_mem_omega
    .. (hZF)
    {𝒞} (𝕀)
    {ω base exponent power} (hω) (hBase : ℳ.mem base ω) (hExponent : ℳ.mem exponent ω)
    (hPower : ℳ.IsOrdinalExponentiation 𝕀 power base exponent) :
    ℳ.mem power ω := by
  refine hω.induction (fun c => ∀ v, ℳ.IsOrdinalExponentiation 𝕀 v base c → ℳ.mem v ω)
    (letₛ D := ⟪x ∈ ω |
      ∀ y, Definitional.Project.Formula.satisfies_isOrdinalExponentiation_iff(y, base, x) → y ∈ ω⟫ using 𝕀 in
      ⟨D, hD⟩)
    (fun _ he v hv => ?_)
    (fun k hk hkC s hs v hv => ?_)
    exponent hExponent power hPower
  · have hvOne := (ordinalExponentiation_zero_iff hZF 𝕀
      (hω.members_areOrdinals (ZF.modelsKP hZF) base hBase) he).mp hv
    obtain_dep ⟨one, hOne, hOneω⟩ := hω.exists_ordinalOne_mem
    exact Structure.IsOrdinalOne.eq hZF.1 hvOne hOne ▸ hOneω
  · have hKP := ZF.modelsKP hZF
    obtain_dep ⟨p, hp, hvMul⟩ := (ordinalExponentiation_successor_iff hZF 𝕀
      (hω.members_areOrdinals hKP base hBase)
      (hω.members_areOrdinals hKP k hk) hs).mp hv
    exact ordinalMultiplication_mem_omega hZF 𝕀 hω (hkC p hp) hBase hvMul
end ZF
end SetTheory
end YesMetaZFC