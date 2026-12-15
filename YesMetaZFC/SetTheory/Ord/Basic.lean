import YesMetaZFC.Tactic.DSL.SetTheory.Ordinal
import YesMetaZFC.Model.SetTheory.OrderSemantics
import YesMetaZFC.SetTheory.Separation
import YesMetaZFC.SetTheory.SetConstruction
/-!
# 序数的基础定理
本文件在纸面语义视图上证明序数的基础闭包、包含与比较定理；对象公式定义独立放在
`Ord.Syntax`，供统一记号编译器与自动化共同消费。
-/
namespace YesMetaZFC
namespace SetTheory
universe u
namespace Structure
/-- `α` 是传递且由隶属关系良序的对象。 -/
structure IsOrdinal (ℳ : SetTheory.Structure.{u}) (α : ℳ.Domain) : Prop where
  transitive : ℳ.TransitiveSet α
  wellOrder : ℳ.MembershipWellOrder α
namespace IsOrdinal
/-- 传递子集继承序数上的隶属良序。 -/
theoremₛ of_transitive_subset {ℳ : SetTheory.Structure.{u}}
    {α subset : ℳ.Domain} (hα : IsOrdinal ℳ α)
    (hSubset : ℳ.MemberSubset subset α) (hTransitive : ℳ.TransitiveSet subset) :
    IsOrdinal ℳ subset :=
  ⟨hTransitive,
    ⟨{ irrefl := fun v hv => hα.wellOrder.linear.irrefl v (hSubset v hv)
       trans := fun l hl m hm r hr =>
         hα.wellOrder.linear.trans l (hSubset l hl) m (hSubset m hm) r (hSubset r hr)
       compare := fun l hl r hr =>
         hα.wellOrder.linear.compare l (hSubset l hl) r (hSubset r hr) },
     fun part hp => hα.wellOrder.least part fun v hv => hSubset v (hp v hv)⟩⟩
/--
没有成员的对象满足序数定义。
全称无成员前提通过现有结构接口关闭传递性、线性序和最小元义务。
-/
theoremₛ of_no_members {ℳ : SetTheory.Structure.{u}} {empty : ℳ.Domain}
    (hEmpty : ∀ value, ¬ ℳ.mem value empty) :
    IsOrdinal ℳ empty :=
  ⟨fun _ h => (hEmpty _ h).elim,
    ⟨{ irrefl := fun _ h => (hEmpty _ h).elim
       trans := fun _ h => (hEmpty _ h).elim
       compare := fun _ h => (hEmpty _ h).elim },
     fun _ hs ⟨v, hv⟩ => (hEmpty v (hs v hv)).elim⟩⟩
/--
序数的每个成员仍然是序数。
该闭包规则的隐式对象参数可由目标与已知成员前提共同确定，适合进入声明级相继式索引。
-/
theoremₛ mem .. {β} (hα) (hβ : ℳ.mem β α) :
    IsOrdinal ℳ β := by
  have hSubset := hα.transitive β hβ
  exact of_transitive_subset hα hSubset fun _ _ _ _ => by
    balance [hα.wellOrder.linear.trans, hα.transitive, hSubset]
/-- 两个序数之间的真包含可由差集的最小元识别为隶属。 -/
theoremₛ mem_of_properSubset {ℳ : SetTheory.Structure.{u}} {α β : ℳ.Domain}
    (hExt : Extensional ℳ) (hα) (hβ : IsOrdinal ℳ β)
    (hProper : ℳ.MemberSubset α β ∧ ¬ ℳ.SameMembers α β)
    (hDifference : ∃ difference, ∀ value,
      ℳ.mem value difference ↔ ℳ.mem value β ∧ ¬ ℳ.mem value α) :
    ℳ.mem α β := by
  classical
  obtain_dep ⟨difference, hD⟩ := hDifference
  have hNe : ∃ v, ℳ.mem v difference := Classical.byContradiction fun hE =>
    hProper.2 fun v => ⟨hProper.1 v, fun hv => Classical.byContradiction fun ha =>
      hE ⟨v, (hD v).2 ⟨hv, ha⟩⟩⟩
  obtain_dep ⟨γ, hγD, hLeast⟩ :=
    hβ.wellOrder.least difference (fun v hv => (hD v).1 hv |>.1) hNe
  have ⟨hγβ, hγNotα⟩ := (hD γ).1 hγD
  have hSame : ℳ.SameMembers α γ := fun v => ⟨fun hvα => by
    rcases hβ.wellOrder.linear.compare v (hProper.1 v hvα) γ hγβ with hS | hvγ | hγv
    · exact (hγNotα (hExt.eq_of_same_members v γ hS ▸ hvα)).elim
    · exact hvγ
    · exact (hγNotα (hα.transitive v hvα γ hγv)).elim,
    fun hvγ => Classical.byContradiction fun hvα => by
      have hvβ := hβ.transitive γ hγβ v hvγ
      rcases hLeast v ((hD v).2 ⟨hvβ, hvα⟩) with hS | hγv
      · exact hβ.wellOrder.linear.irrefl v hvβ (hExt.eq_of_same_members γ v hS ▸ hvγ)
      · balance [hβ.wellOrder.linear.irrefl, hβ.wellOrder.linear.trans]⟩
  exact hExt.eq_of_same_members α γ hSame |>.symm ▸ hγβ
/-- 任意两个序数相等，或其中一个属于另一个。 -/
theoremₛ trichotomy .. {α β}
    (hExt hα) (hβ : IsOrdinal ℳ β)
    (hDifference : ∀ left right, ∃ difference, ∀ value,
      ℳ.mem value difference ↔ ℳ.mem value right ∧ ¬ ℳ.mem value left)
    (hIntersection : ∃ intersection, ∀ value,
      ℳ.mem value intersection ↔ ℳ.mem value α ∧ ℳ.mem value β) :
    ℳ.SameMembers α β ∨ ℳ.mem α β ∨ ℳ.mem β α := by
  classical
  by_cases hSame : ℳ.SameMembers α β
  · exact Or.inl hSame
  obtain_dep ⟨inter, hI⟩ := hIntersection
  have hIα : ℳ.MemberSubset inter α := fun v hv => (hI v).1 hv |>.1
  have hIβ : ℳ.MemberSubset inter β := fun v hv => (hI v).1 hv |>.2
  have hIOrd := of_transitive_subset hα hIα fun m hm v hv =>
    have hm' := (hI m).1 hm
    (hI v).2 ⟨hα.transitive m hm'.1 v hv, hβ.transitive m hm'.2 v hv⟩
  have sub_mem {X Y} (hX : IsOrdinal ℳ X) (hY : IsOrdinal ℳ Y)
      (hIX : ℳ.MemberSubset inter X) (hIY : ℳ.MemberSubset inter Y)
      (hSX : ℳ.SameMembers inter X) (hNS : ¬ ℳ.SameMembers X Y) : ℳ.mem X Y :=
    mem_of_properSubset hExt hX hY
      ⟨hExt.eq_of_same_members inter X hSX ▸ hIY, hNS⟩ (hDifference X Y)
  by_cases hSα : ℳ.SameMembers inter α
  · exact Or.inr (Or.inl (sub_mem hα hβ hIα hIβ hSα hSame))
  by_cases hSβ : ℳ.SameMembers inter β
  · exact Or.inr (Or.inr (sub_mem hβ hα hIβ hIα hSβ fun h => hSame fun v => (h v).symm))
  have hSelf : ℳ.mem inter inter := (hI inter).2
    ⟨mem_of_properSubset hExt hIOrd hα ⟨hIα, hSα⟩ (hDifference inter α),
     mem_of_properSubset hExt hIOrd hβ ⟨hIβ, hSβ⟩ (hDifference inter β)⟩
  exact (hIOrd.wellOrder.linear.irrefl inter hSelf hSelf).elim
/-- 任一空对象都属于每个非空序数。 -/
theoremₛ empty_mem_of_nonempty .. (hKP : ℳ.Models SetTheory.KP)
    {α empty} (hα) (hNonempty : ∃ value, ℳ.mem value α)
    (hEmpty) :
    ℳ.mem empty α := by
  rcases trichotomy hKP.1 (of_no_members hEmpty) hα
      (KP.difference_exists_d hKP) (KP.intersection_exists_d hKP empty α) with
    hSame | hMem | hMem
  · have hEq := hKP.1.eq_of_same_members empty α hSame
    subst α
    obtain_dep ⟨v, hv⟩ := hNonempty
    exact (hEmpty v hv).elim
  · exact hMem
  · exact (hEmpty α hMem).elim
/-- 序数族的并仍是序数。 -/
theoremₛ of_union .. (hKP) {union family : ℳ.Domain}
    (hUnion : ℳ.IsUnionOf union family)
    (hFamily : ∀ member, ℳ.mem member family → ℳ.IsOrdinal member) :
    ℳ.IsOrdinal union := by
  have memberOrd {v} (hv : ℳ.mem v union) : ℳ.IsOrdinal v :=
    let ⟨m, hm, hvm⟩ := (hUnion v).mp hv; (hFamily m hm).mem hvm
  refine ⟨fun m hm v hv => ?_, ⟨{
    irrefl := fun v hv hs => (memberOrd hv).wellOrder.linear.irrefl v hs hs
    trans := fun l _ m _ r hr hlm hmr => (memberOrd hr).transitive m hmr l hlm
    compare := fun _ _ _ _ => by
      balance [trichotomy, memberOrd, KP.difference_exists_d, KP.intersection_exists_d, hKP.1]
  }, fun subset hSub ⟨pivot, hPiv⟩ => ?_⟩⟩
  · obtain_dep ⟨k, hk, hmk⟩ := (hUnion m).mp hm
    exact (hUnion v).mpr ⟨k, hk, (hFamily k hk).transitive m hmk v hv⟩
  · obtain_dep ⟨container, hCF, hPC⟩ := (hUnion pivot).mp (hSub pivot hPiv)
    have hCO := hFamily container hCF
    obtain_dep ⟨inter, hI⟩ := KP.intersection_exists_d hKP subset container
    obtain_dep ⟨cand, hCI, hLeast⟩ := hCO.wellOrder.least inter
      (fun v hv => (hI v).mp hv |>.2) ⟨pivot, (hI pivot).mpr ⟨hPiv, hPC⟩⟩
    have hC := (hI cand).mp hCI
    refine ⟨cand, hC.1, fun v hvSub => ?_⟩
    have hCO' := memberOrd (hSub cand hC.1)
    have hVO : ℳ.IsOrdinal v := by balance [memberOrd, hSub]
    rcases trichotomy hKP.1 hCO' hVO (KP.difference_exists_d hKP)
        (KP.intersection_exists_d hKP cand v) with hSame | hcv | hvc
    · exact Or.inl hSame
    · exact Or.inr hcv
    · have hvI : ℳ.mem v inter :=
        (hI v).mpr ⟨hvSub, by balance [hCO.transitive, hC.2]⟩
      rcases hLeast v hvI with hSame | hcv
      · have hEq := hKP.1.eq_of_same_members cand v hSame
        subst v
        exact (hCO'.wellOrder.linear.irrefl cand hvc hvc).elim
      · have hSelf : ℳ.mem v v := by balance [hVO.transitive]
        exact (hVO.wellOrder.linear.irrefl v hSelf hSelf).elim
/-- 序数内两成员的外延三歧比较。 -/
theoremₛ compare_eq_l {ℳ : SetTheory.Structure.{u}} (h : Extensional ℳ)
    {γ α β : ℳ.Domain} (hγ : IsOrdinal ℳ γ) (hα : ℳ.mem α γ) (hβ : ℳ.mem β γ) :
    α = β ∨ ℳ.mem α β ∨ ℳ.mem β α :=
  (hγ.wellOrder.linear.compare α hα β hβ).imp_left (h.eq_of_same_members α β)

/-- 序数的非空子集具有外延意义下的最小元。 -/
theoremₛ least_eq_l {ℳ} (h) {α A} (hα) (hsub : ℳ.MemberSubset A α)
    (hne : ∃ x, ℳ.mem x A) :
    ∃ β, ℳ.mem β A ∧ ∀ γ, ℳ.mem γ A → β = γ ∨ ℳ.mem β γ := by
  obtain_dep ⟨β, hβ, hmin⟩ := hα.wellOrder.least A hsub hne
  exact ⟨β, hβ, fun γ hγ => (hmin γ hγ).imp_left (h.eq_of_same_members β γ)⟩

end IsOrdinal
end Structure

namespace KP

/-- KP 模型中任意两个序数满足等式形式的三歧律。 -/
theoremₛ ordinal_trichotomy_l {ℳ : SetTheory.Structure.{u}} (hKP : ℳ.Models SetTheory.KP)
    {α β : ℳ.Domain} (hα : ℳ.IsOrdinal α) (hβ : ℳ.IsOrdinal β) :
    α = β ∨ ℳ.mem α β ∨ ℳ.mem β α :=
  (hα.trichotomy hKP.1 hβ (KP.difference_exists_d hKP)
    (KP.intersection_exists_d hKP α β)).imp_left (hKP.1.eq_of_same_members α β)

/-- 包含于传递集内某序数的序数仍属于该传递集。 -/
theoremₛ ordinal_mem_transitive_of_subset_l .. (hKP) {α β Y : ℳ.Domain}
    (hα) (hβ : ℳ.IsOrdinal β) (hle : ℳ.MemberSubset α β) (hY : ℳ.TransitiveSet Y) (hβY : ℳ.mem β Y) :
    ℳ.mem α Y := by
  rcases ordinal_trichotomy_l hKP hα hβ with rfl | hlt | hgt
  · exact hβY
  · balance [hY]
  · exact (hα.wellOrder.linear.irrefl β hgt (hle β hgt)).elim

end KP
namespace Definitional.Project.Formula
/-- 对象公式中的传递集定义与纸面语义一致。 -/
theoremₛ satisfies_isTransitive_iff {ℳ : SetTheory.Structure.{u}}
    {depth : Nat} (env : Env ℳ depth) (set : Term depth) :
    satisfies env (isTransitive set) ↔
      ℳ.TransitiveSet (set.eval env) := by
  simp only [isTransitive, satisfies_forallMem_iff,
    satisfies_mem_iff, SetTheory.Structure.TransitiveSet,
    Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
/-- 对象公式中的序数定义与纸面语义一致。 -/

theoremₛ satisfies_isOrdinal_iff .. (env) (α : Term depth) :
    satisfies env (isOrdinal α) ↔
      Structure.IsOrdinal ℳ (α.eval env) := by
  simp only [isOrdinal, satisfies_conj_iff, satisfies_isTransitive_iff,
    mem_well_order_sat_iff_d]
  exact ⟨fun ⟨ht, hw⟩ => ⟨ht, hw⟩, fun h => ⟨h.transitive, h.wellOrder⟩⟩
end Definitional.Project.Formula
namespace Ordinal
open Definitional.Project Definitional.Project.Formula

private theoremₛ entails_all1 {T : Theory} {s : Sentence} {P Q : Formula 1 1}
    (hs : s.formula = .forallE (.imp P Q))
    (h : ∀ {ℳ : SetTheory.Structure.{0}}, ℳ.Models T →
      ∀ (env : Env ℳ 1), satisfies env P → satisfies env Q) :
    SemanticallyEntails.{0} T s := by
  intro ℳ hM
  rw [Structure.satisfiesSentence_iff, hs]
  intro free α hP
  exact h hM _ hP

private theoremₛ entails_all2 {T : Theory} {s : Sentence} {P Q : Formula 1 2}
    (hs : s.formula = .forallE (.forallE (.imp P Q)))
    (h : ∀ {ℳ : SetTheory.Structure.{0}}, ℳ.Models T →
      ∀ (env : Env ℳ 2), satisfies env P → satisfies env Q) :
    SemanticallyEntails.{0} T s := by
  intro ℳ hM
  rw [Structure.satisfiesSentence_iff, hs]
  intro free α β hP
  exact h hM _ hP

/-- 每个序数都是传递集。 -/
noncomputable def transitiveSentence : Definitional.Project.Sentence :=
  sentence! ⟪∀ α, Ord(α) → Trans(α)⟫
theoremₛ transitive :
    SemanticallyEntails.{0} Theory.empty transitiveSentence :=
  entails_all1 rfl fun _ _ hα =>
    (satisfies_isTransitive_iff _ _).mpr ((satisfies_isOrdinal_iff _ _).mp hα).transitive
/-- 没有成员的对象是序数。 -/

noncomputable def emptyOrdSentence : Definitional.Project.Sentence :=
  sentence! ⟪∀ empty, (∀ element, element ∉ empty) → Ord(empty)⟫
theoremₛ emptyOrd :
    SemanticallyEntails.{0} Theory.empty emptyOrdSentence :=
  entails_all1 rfl fun _ _ hE => (satisfies_isOrdinal_iff _ _).mpr <|
    Structure.IsOrdinal.of_no_members <| by
      simpa only [satisfies_forall_iff, satisfies_neg_iff, satisfies_mem_iff,
        Definitional.Term.eval_newest, Definitional.Term.eval_weaken] using hE
/-- 序数的任意成员仍然是序数。 -/

noncomputable def memOrdSentence : Definitional.Project.Sentence :=
  sentence! ⟪∀ α β, (Ord(α) ∧ β <ₒ α) → Ord(β)⟫
theoremₛ memOrd :
    SemanticallyEntails.{0} Theory.empty memOrdSentence :=
  entails_all2 rfl fun _ _ h => by
    simp only [satisfies_conj_iff, satisfies_isOrdinal_iff, satisfies_mem_iff] at h
    exact (satisfies_isOrdinal_iff _ _).mpr (h.1.mem h.2)
/-- 对序数而言，真包含等价于严格隶属的正向部分。 -/

noncomputable def subsetMemSentence : Definitional.Project.Sentence :=
  sentence! ⟪∀ α β, (Ord(α) ∧ Ord(β) ∧ α ⊊ β) → α <ₒ β⟫
theoremₛ subsetMem :
    SemanticallyEntails.{0} SetTheory.KP subsetMemSentence :=
  entails_all2 rfl fun hKP _ h => by
    simp only [satisfies_conj_iff, satisfies_isOrdinal_iff, proper_subset_sat_iff_d] at h
    rw [satisfies_mem_iff]
    balance [Structure.IsOrdinal.mem_of_properSubset hKP.1 h.1 h.2.1, h.2.2, KP.difference_exists_d]
/-- 任意两个序数满足相等或严格隶属的三歧律。 -/

noncomputable def trichotomySentence : Definitional.Project.Sentence :=
  sentence! ⟪∀ α β, (Ord(α) ∧ Ord(β)) → (α = β ∨ α <ₒ β ∨ β <ₒ α)⟫
theoremₛ trichotomy :
    SemanticallyEntails.{0} SetTheory.KP trichotomySentence :=
  entails_all2 rfl fun hKP _ h => by
    simp only [satisfies_conj_iff, satisfies_isOrdinal_iff] at h
    simpa only [satisfies_disj_iff, satisfies_extensionalEq_iff, satisfies_mem_iff,
      Structure.SameMembers] using
      Structure.IsOrdinal.trichotomy hKP.1 h.1 h.2 (KP.difference_exists_d hKP)
        (KP.intersection_exists_d hKP _ _)
end Ordinal
end SetTheory
end YesMetaZFC