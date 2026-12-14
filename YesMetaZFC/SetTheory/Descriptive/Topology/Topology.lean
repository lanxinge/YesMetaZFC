import YesMetaZFC.SetTheory.Descriptive.Coding.Prefix
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 内部柱集及其基性质

柱集 [s] 是空间中包含有限函数图 s 的全部点。成员判据只用图包含，柱集本身
由 KP 的有界分离构造。空间与节点的有效性在各条基定理中显式给出。
-/

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Cyl_d / cyl_m (B s U) in M :=
  ⟪∀ f, f ∈ U ↔ f ∈ B ∧ s ⊆ f⟫

theoremₛ cyl_exists_l (hKP : M.Models KP) (B s : M.Domain) : ∃ U, Cyl_d B s U := by
  obtainₛ U, hU := ⟪f ∈ B | s ⊆ f⟫ via₀ hKP
  exact ⟨U, hU⟩

theoremₛ cyl_unique_l (hE : Extensional M) {B s U V : M.Domain}
    (hU : Cyl_d B s U) (hV : Cyl_d B s V) : U = V :=
  hE.eq_of_same_members U V (fun f => (hU f).trans (hV f).symm)

theoremₛ cyl_subset_l .. (hU) : M.MemberSubset U B :=
  fun f hf => ((hU f).mp hf).1

/-- 前缀越长，柱集越小。 -/
theoremₛ cyl_antitone_l {B s t U V} (hU) (hV : Cyl_d B t V)
    (hst : M.MemberSubset s t) : M.MemberSubset V U :=
  fun f hf => (hU f).mpr ⟨((hV f).mp hf).1, fun p hp => ((hV f).mp hf).2 p (hst p hp)⟩

/-- 同一点的两个序数长度前缀按包含可比较。 -/
theoremₛ ds_prefix_compare_l (hE) {ω X s t f n m}
    (hω : M.IsOrdinal ω) (hn : M.mem n ω) (hm : M.mem m ω)
    (hs : M.IsSetFunctionFromTo I s n X) (ht : M.IsSetFunctionFromTo I t m X)
    (hf : M.IsSetFunction I f) (hsf : M.MemberSubset s f) (htf : M.MemberSubset t f) :
    M.MemberSubset s t ∨ M.MemberSubset t s := by
  have hr := (ds_restrict_iff_l I hs hf).mpr hsf
  have hk := (ds_restrict_iff_l I ht hf).mpr htf
  rcases hω.compare_eq_l hE hn hm with he | hnm | hmn
  · have e := he
    subst m
    have e := hr.eq hE hk
    exact Or.inl (fun p hp => e ▸ hp)
  · exact Or.inl (ds_prefix_mono_l I hs ht.1 hr hk ((hω.mem hm).transitive n hnm))
  · exact Or.inr (ds_prefix_mono_l I ht hs.1 hk hr ((hω.mem hn).transitive m hmn))

/-- 非空字母表上的每个合法柱集非空。 -/
theoremₛ cyl_nonempty_l (hZF : M.Models ZF) ..
    (hω : M.IsOmega ω) (hB : M.IsFunctionSpace I B ω X) (hn hs hU) (hX : ∃ a, M.mem a X) :
    ∃ f, M.mem f U := by
  obtain_dep ⟨a, ha⟩ := hX
  obtain_dep ⟨f, hf, hr, _⟩ := ds_extend_l I hZF hω hn hs ha
  exact ⟨f, (hU f).mpr ⟨(hB f).mpr hf, (ds_restrict_iff_l I hs hf.1).mp hr⟩⟩

/-- 两个合法柱集或者不交，或者其中一个包含另一个。 -/
theoremₛ cyl_nested_l (hE) {ω X B s t n m U V}
    (hω : M.IsOrdinal ω) (hB hn hm hs ht hU) (hV : Cyl_d B t V) :
    M.IsDisjoint U V ∨ M.MemberSubset U V ∨ M.MemberSubset V U := by
  classical
  by_cases h : ∃ f, M.mem f U ∧ M.mem f V
  · obtain_dep ⟨f, hf, hg⟩ := h
    have a := (hU f).mp hf
    have b := (hV f).mp hg
    exact Or.inr ((ds_prefix_compare_l I hE hω hn hm hs ht ((hB f).mp a.1).1 a.2 b.2).elim
      (fun h => Or.inr (cyl_antitone_l hU hV h)) (fun h => Or.inl (cyl_antitone_l hV hU h)))
  · exact Or.inl (fun f hf => h ⟨f, hf⟩)

/-- 不同点有不交的基本邻域，见证前缀的长度也属于内部 ω。 -/
theoremₛ ds_separate_l (hZF) {ω X B S f g}
    (hω : M.IsOmega ω) (hB) (hS : Fseq_space_d I ω X S)
    (hf : M.mem f B) (hg : M.mem g B) (hne : f ≠ g) :
    ∃ s t U V, M.mem s S ∧ M.mem t S ∧ Cyl_d B s U ∧ Cyl_d B t V ∧
      M.mem f U ∧ M.mem g V ∧ M.IsDisjoint U V := by
  obtain_dep ⟨i, a, b, hi, hfa, hgb, hab⟩ := ds_differ_l I hZF.1 ((hB f).mp hf) ((hB g).mp hg) hne
  obtain_dep ⟨n, hni, hn⟩ := hω.1.2 i hi
  obtain_dep ⟨s, hs, hsf, _⟩ := ds_prefix_l I hZF hω ((hB f).mp hf) hn
  obtain_dep ⟨t, ht, htg, _⟩ := ds_prefix_l I hZF hω ((hB g).mp hg) hn
  obtain_dep ⟨U, hU⟩ := cyl_exists_l (ZF.modelsKP hZF) B s
  obtain_dep ⟨V, hV⟩ := cyl_exists_l (ZF.modelsKP hZF) B t
  refine_pack ⟨s, t, U, V, (hS s).mpr ⟨n, hn, hs⟩, (hS t).mpr ⟨n, hn, ht⟩, hU, hV,
    (hU f).mpr ⟨hf, (ds_restrict_iff_l I hs ((hB f).mp hf).1).mp hsf⟩,
    (hV g).mpr ⟨hg, (ds_restrict_iff_l I ht ((hB g).mp hg).1).mp htg⟩, ?_⟩
  intro x ⟨hxU, hxV⟩
  obtain_dep ⟨hx, hsx⟩ := (hU x).mp hxU
  have htx := ((hV x).mp hxV).2
  have ha := ((ds_restrict_iff_l I hs ((hB x).mp hx).1).mpr hsx).2 i a
  have hb := ((ds_restrict_iff_l I ht ((hB x).mp hx).1).mpr htx).2 i b
  exact hab (((hB x).mp hx).1.2 i a b
    ((ha.mp ((hsf.2 i a).mpr ⟨hni.predecessor_mem, hfa⟩)).2)
    ((hb.mp ((htg.2 i b).mpr ⟨hni.predecessor_mem, hgb⟩)).2))

/-- 柱集外的每个点都有与它不交的柱邻域，供补集开放性直接调用。 -/
theoremₛ cyl_outside_l (hZF) {ω X B S s n U f}
    (hω : M.IsOmega ω) (hB hS hn hs hU)
    (hf : M.mem f B) (hfu : ¬ M.mem f U) :
    ∃ t V, M.mem t S ∧ Cyl_d B t V ∧ M.mem f V ∧ M.IsDisjoint U V := by
  obtain_dep ⟨t, ht, htf, _⟩ := ds_prefix_l I hZF hω ((hB f).mp hf) hn
  obtain_dep ⟨V, hV⟩ := cyl_exists_l (ZF.modelsKP hZF) B t
  have hsub := (ds_restrict_iff_l I ht ((hB f).mp hf).1).mp htf
  refine_pack ⟨t, V, (hS t).mpr ⟨n, hn, ht⟩, hV, (hV f).mpr ⟨hf, hsub⟩, ?_⟩
  intro g ⟨hgu, hgv⟩
  obtain_dep ⟨hg, hsg⟩ := (hU g).mp hgu
  have htg := ((hV g).mp hgv).2
  have e := ((ds_restrict_iff_l I hs ((hB g).mp hg).1).mpr hsg).eq hZF.1
    ((ds_restrict_iff_l I ht ((hB g).mp hg).1).mpr htg)
  exact hfu ((hU f).mpr ⟨hf, e.symm ▸ hsub⟩)

end YesMetaZFC.SetTheory.Descriptive

/-! ## 由内部有限前缀生成的拓扑

开集及拓扑族本身都是模型中的集合。任意并仅量化模型中的开集族；基本邻域
使用全部内部有限列。先核验基，再由幂集分离构造完整拓扑。
-/

namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Open_d / open_m (S B U) in M :=
  ⟪U ⊆ B ∧ (∀ f ∈ U, ∃ s ∈ S, s ⊆ f ∧ (∀ g ∈ B, s ⊆ g → g ∈ U))⟫

/-- 给定内部开集族的通常拓扑公理。 -/
noncomputable def Top_d (B τ : M.Domain) : Prop :=
  (∀ U, M.mem U τ → M.MemberSubset U B) ∧ M.mem B τ ∧
  (∃ e, (∀ x, ¬ M.mem x e) ∧ M.mem e τ) ∧
  (∀ U V, M.mem U τ → M.mem V τ → ∃ W,
    (∀ x, M.mem x W ↔ M.mem x U ∧ M.mem x V) ∧ M.mem W τ) ∧
  ∀ A, M.MemberSubset A τ → ∃ U, M.IsUnionOf U A ∧ M.mem U τ

set_predicate Top_basis_d / top_m (B τ) in M satisfies top_read_l :=
  ⟪(∀ U ∈ τ, U ⊆ B) ∧ B ∈ τ ∧ (∃ e, Formula.satisfies_isEmpty_iff(e) ∧ e ∈ τ) ∧
    (∀ U ∈ τ, ∀ V ∈ τ, ∃ W, (∀ x, x ∈ W ↔ x ∈ U ∧ x ∈ V) ∧ W ∈ τ) ∧
    (∀ A, A ⊆ τ → ∃ U, Formula.satisfies_isUnion_iff(U, A) ∧ U ∈ τ)⟫

@[simp] theoremₛ top_closed_l {d} (B τ : Term d) (hB : B.freeSupport = []) (hτ : τ.freeSupport = []) :
    (top_m B τ).FreeClosed := by
  simp -implicitDefEqProofs [top_m, Definitional.Formula.FreeClosed, hB, hτ]

theoremₛ top_sat_l .. (ρ : Env M d) (B τ) :
    Formula.satisfies ρ (top_m B τ) ↔ Top_d (M := M) (B.eval ρ) (τ.eval ρ) := by
  rw [top_read_l, Top_basis_d, Top_d]
  constructor
  · rintro ⟨h, hB, he, hi, hu⟩
    exact ⟨h, hB, he, fun U V hU hV => hi U hU V hV, hu⟩
  · rintro ⟨h, hB, he, hi, hu⟩
    exact ⟨h, hB, he, fun U hU V hV => hi U V hU hV, hu⟩

theoremₛ ds_open_empty_l {S B e} (he : ∀ x, ¬ M.mem x e) : Open_d S B e :=
  ⟨fun x hx => (he x hx).elim, fun x hx => (he x hx).elim⟩

theoremₛ ds_open_cyl_l {S B s U} (hs : M.mem s S) (hU : Cyl_d B s U) : Open_d S B U :=
  ⟨cyl_subset_l hU, fun f hf => ⟨s, hs, ((hU f).mp hf).2, fun g hg hsg => (hU g).mpr ⟨hg, hsg⟩⟩⟩

theoremₛ ds_open_union_l {S B A U} (hA : ∀ V, M.mem V A → Open_d S B V)
    (hU : M.IsUnionOf U A) : Open_d S B U := by
  refine ⟨fun f hf => ((hU f).mp hf).elim fun V h => (hA V h.1).1 f h.2, ?_⟩
  intro f hf
  obtain_dep ⟨V, hV, hf⟩ := (hU f).mp hf
  obtain_dep ⟨s, hs, hsf, h⟩ := (hA V hV).2 f hf
  exact ⟨s, hs, hsf, fun g hg hsg => (hU g).mpr ⟨V, hV, h g hg hsg⟩⟩

theoremₛ ds_open_inter_l (hE : Extensional M) {ω X B S U V W}
    (hω : M.IsOrdinal ω) (hB : M.IsFunctionSpace I B ω X) (hS : Fseq_space_d I ω X S)
    (hU : Open_d S B U) (hV : Open_d S B V)
    (hW : ∀ f, M.mem f W ↔ M.mem f U ∧ M.mem f V) : Open_d S B W := by
  refine ⟨fun f hf => hU.1 f ((hW f).mp hf).1, fun f hf => ?_⟩
  obtain_dep ⟨hu, hv⟩ := (hW f).mp hf
  obtain_dep ⟨s, hs, hsf, hsu⟩ := hU.2 f hu
  obtain_dep ⟨t, ht, htf, htv⟩ := hV.2 f hv
  obtain_dep ⟨n, hn, hsn⟩ := (hS s).mp hs
  obtain_dep ⟨m, hm, htm⟩ := (hS t).mp ht
  rcases ds_prefix_compare_l I hE hω hn hm hsn htm ((hB f).mp (hU.1 f hu)).1 hsf htf with hst | hts
  · exact ⟨t, ht, htf, fun g hg htg => (hW g).mpr
      ⟨hsu g hg (fun p hp => htg p (hst p hp)), htv g hg htg⟩⟩
  · exact ⟨s, hs, hsf, fun g hg hsg => (hW g).mpr
      ⟨hsu g hg hsg, htv g hg (fun p hp => hsg p (hts p hp))⟩⟩

theoremₛ ds_open_whole_l (hZF : M.Models ZF) ..
    (hω : M.IsOmega ω) (hB hS) : Open_d S B B := by
  refine ⟨fun _ h => h, fun f hf => ?_⟩
  obtain_dep ⟨n, _, hn⟩ := hω.1.1
  obtain_dep ⟨s, hs, hr, _⟩ := ds_prefix_l I hZF hω ((hB f).mp hf) hn
  exact ⟨s, (hS s).mpr ⟨n, hn, hs⟩, (ds_restrict_iff_l I hs ((hB f).mp hf).1).mp hr, fun _ h _ => h⟩

/-- 从实际空间和全部有限列直接构造拓扑，并核验全部内部拓扑公理。 -/
theoremₛ ds_topology_l (hZF) ..
    (hω : M.IsOmega ω) (hB hS) :
    ∃ τ, Top_d B τ ∧ ∀ U, M.mem U τ ↔ Open_d S B U := by
  obtainₛ P, hP := ⟪𝒫(B)⟫
  obtainₛ τ, hτ := ⟪U ∈ P | Open_d(S, B, U)⟫
  have ht U : M.mem U τ ↔ Open_d S B U := by
    have h := hτ U
    exact h.trans ⟨And.right, fun h => ⟨(hP U).mpr h.1, h⟩⟩
  refine ⟨τ, ⟨fun U hU => ((ht U).mp hU).1, by balance [Iff.mpr, ht, ds_open_whole_l] , ?_, ?_, ?_⟩, ht⟩
  · obtainₛ e, he := ⟪∅[M]⟫
    exact ⟨e, he, (ht e).mpr (ds_open_empty_l he)⟩
  · intro U V hU hV
    obtainₛ W, hW := ⟪z ∈ U | z ∈ V⟫
    exact ⟨W, hW, (ht W).mpr (ds_open_inter_l I hZF.1 (hω.isOrdinal (ZF.modelsKP hZF)) hB hS
      ((ht U).mp hU) ((ht V).mp hV) hW)⟩
  · intro A hA
    obtainₛ U, hU := ⟪⋃A⟫
    exact ⟨U, hU, (ht U).mpr (ds_open_union_l (fun V hV => (ht V).mp (hA V hV)) hU)⟩

/-- 柱集的相对补也是开集。 -/
theoremₛ ds_cyl_clopen_l (hZF) {ω X B S s U}
    (hω : M.IsOmega ω) (hB hS hs) (hU : Cyl_d B s U) : Open_d S B U ∧
      ∃ V, (∀ f, M.mem f V ↔ M.mem f B ∧ ¬ M.mem f U) ∧ Open_d S B V := by
  obtainₛ V, hV := ⟪z ∈ B | z ∉ U⟫
  refine ⟨ds_open_cyl_l hs hU, V, hV, fun f hf => ((hV f).mp hf).1, fun f hf => ?_⟩
  obtain_dep ⟨n, hn, hsn⟩ := (hS s).mp hs
  obtain_dep ⟨hfB, hfU⟩ := (hV f).mp hf
  obtain_dep ⟨t, W, ht, hW, hfW, hUW⟩ := cyl_outside_l I hZF hω hB hS hn hsn hU hfB hfU
  exact ⟨t, ht, ((hW f).mp hfW).2, fun g hg htg => (hV g).mpr
    ⟨hg, fun hgu => hUW g ⟨hgu, (hW g).mpr ⟨hg, htg⟩⟩⟩⟩

/-- 字母表至少有两个元素时，每个点的任意开邻域都含有另一个点。 -/
theoremₛ ds_no_isolated_l (hZF) {ω X B S U f a b}
    (hω : M.IsOmega ω) (hB hS)
    (ha : M.mem a X) (hb : M.mem b X) (hab : a ≠ b) (hU) (hf : M.mem f U) :
    ∃ g, M.mem g U ∧ g ≠ f := by
  classical
  obtain_dep ⟨s, hs, _, hu⟩ := hU.2 f hf
  obtain_dep ⟨n, hn, hsn⟩ := (hS s).mp hs
  obtain_dep ⟨g, h, hg, hh, hsg, hsh, hgh⟩ := ds_split_l I hZF hω hn hsn ha hb hab
  by_cases e : g = f
  · exact ⟨h, hu h ((hB h).mpr hh) hsh, fun eh => hgh (e.trans eh.symm)⟩
  · exact ⟨g, hu g ((hB g).mpr hg) hsg, e⟩

/-- 有限列到柱集的索引也是内部函数图，可直接作为可数基的编码使用。 -/
theoremₛ ds_basis_l (hZF) {B S P} (hP : M.IsPowerSetOf P B) :
    ∃ F, M.IsSetFunctionFromTo I F S P ∧ ∀ s U, M.PairMember I s U F ↔ M.mem s S ∧ Cyl_d B s U := by
  obtainₛ F, hF, hf := ⟪s ∈ S ↦ U ∈ P | Cyl_d(B, s, U)⟫
  case total => exact fun s _ => cyl_exists_l (ZF.modelsKP hZF) B s
  case unique => exact fun _ _ _ _ h k => cyl_unique_l hZF.1 h k
  case bound => exact fun _ U _ h => (hP U).mpr (cyl_subset_l h)
  exact ⟨F, hF, hf⟩

/-- 把可数前缀索引收集为实际可数基；重名柱集通过最小原像编号消去。 -/
theoremₛ ds_countable_basis_l (hZF) {ω B S}
    (hω : M.IsOmega ω) (hs : M.CardinalLessOrEqual I S ω) : ∃ K,
    M.CardinalLessOrEqual I K ω ∧
    (∀ V, M.mem V K ↔ ∃ s, M.mem s S ∧ Cyl_d B s V) ∧
    ∀ U, Open_d S B U ↔ M.MemberSubset U B ∧
      ∀ f, M.mem f U → ∃ V, M.mem V K ∧ M.mem f V ∧ M.MemberSubset V U := by
  obtainₛ P, hP := ⟪𝒫(B)⟫
  obtain_dep ⟨F, hF, hf⟩ := ds_basis_l I hZF (S := S) hP
  obtainₛ K, hK := ⟪ranₛ(F)⟫
  have hk V : M.mem V K ↔ ∃ s, M.mem s S ∧ Cyl_d B s V :=
    (hK V).trans (exists_congr fun s => hf s V)
  have fk : M.IsSetFunctionFromTo I F S K := ⟨hF.1, hF.2.1, fun s hs =>
    (hF.2.2 s hs).elim fun V hV => ⟨V, (hK V).mpr ⟨s, hV.2⟩, hV.2⟩⟩
  have fs : M.IsSetSurjectiveOnto I F S K := fun V hV =>
    ((hK V).mp hV).elim fun s hs => ⟨s, hF.input_mem_of_pairMember hs, hs⟩
  refine ⟨K, by balance [ZF.ordinal_image_bound_l, hω.isOrdinal, ZF.modelsKP] , hk, fun U => ⟨?_, ?_⟩⟩
  · intro hU
    refine ⟨hU.1, fun f hfU => ?_⟩
    obtain_dep ⟨s, hs, hsf, hu⟩ := hU.2 f hfU
    obtain_dep ⟨V, hV⟩ := cyl_exists_l (ZF.modelsKP hZF) B s
    exact ⟨V, (hk V).mpr ⟨s, hs, hV⟩, (hV f).mpr ⟨hU.1 f hfU, hsf⟩,
      fun g hg => hu g ((hV g).mp hg).1 ((hV g).mp hg).2⟩
  · rintro ⟨hUB, hU⟩
    refine ⟨hUB, fun f hfU => ?_⟩
    obtain_dep ⟨V, hVK, hfV, hVU⟩ := hU f hfU
    obtain_dep ⟨s, hs, hV⟩ := (hk V).mp hVK
    exact ⟨s, hs, ((hV f).mp hfV).2, fun g hg hsg => hVU g ((hV g).mpr ⟨hg, hsg⟩)⟩

end YesMetaZFC.SetTheory.Descriptive
