import YesMetaZFC.Model.Forcing.Check.Syntax
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.Extension.Isomorphism
import YesMetaZFC.Model.Forcing.Check.SupportBound

section _merged_0_Syntax
/-! # 内部名称搬运的递归图规格

K 是标签关系：每个条目 (s,b) 变成所有 (H(s),c)，其中 (b,c)∈K。
允许标签被删除或展开为多个标签；阶段嵌入图是其中的实际函数实例。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Nmap_step_d / nmap_step_m (K H x t) in M :=
  ⟪(∀ s b, entry_sat_l(s, b, x) → (∃ a, entry_sat_l(s, a, H))) ∧ (∀ v, v ∈ t ↔
    (∃ s b a c, entry_sat_l(s, b, x) ∧ entry_sat_l(s, a, H) ∧ entry_sat_l(b, c, K) ∧ kpair_sat_l(v, a, c)))⟫

set_predicate Nmap_graph_d / nmap_graph_m (K H) in M :=
  ⟪(∀ v ∈ H, ∃ x t, kpair_sat_l(v, x, t)) ∧ (∀ x t, entry_sat_l(x, t, H) → nmap_step_sat_l(K, H, x, t))⟫

set_predicate Nmap_d / nmap_m (K x t) in M :=
  ⟪∃ H, nmap_graph_sat_l(K, H) ∧ entry_sat_l(x, t, H)⟫




end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Syntax

section _merged_1_Basic
/-! # 名称搬运递归的唯一性与部分图装配

唯一性使用原公式的内部条目归纳。部分图的并与添加新根由此相容，所有标签
关系和递归图都保留为模型内集合；不选取外部递归函数。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

section
variable {M : YesMetaZFC.SetTheory.Structure}

private set_predicate nmap_unique_native_d / nmap_unique_m (K x) in M satisfies nmap_unique_shape_l :=
  ⟪∀ y z', (Nmap_d(K, x, y) ∧ Nmap_d(K, x, z')) → Formula.satisfies_extensionalEq_iff_eq(y, z')⟫

end

theorem nmap_unique_l (hE : Extensional M) (hI : Mem_ind_d M) (K x : M.Domain) :
    ∀ s t, Nmap_d M K x s → Nmap_d M K x t → s = t := by
  let ρ : Env M 1 := ⟨fun _ => K, fun _ => K⟩
  let φ : UnarySchema 1 := { code := closedₛ nmap_unique_m (.bound 1) .newest }
  have hφ x : φ.denote ρ x ↔ ∀ s t, Nmap_d M K x s ∧ Nmap_d M K x t → s = t := by
    simp only [schema_eval, φ, nmap_unique_m, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_conj_iff, nmap_sat_l M hE,
      Formula.satisfies_extensionalEq_iff_eq hE, Definitional.Term.eval_weaken,
      Definitional.Term.eval_newest]
    rfl
  have hall := entry_ind_l hI φ ρ (fun x ih => (hφ x).mpr (by
    rintro s t ⟨⟨H, hH, hs⟩, ⟨J, hJ, ht⟩⟩
    have sub {H J s t} (hH : Nmap_graph_d M K H) (hJ : Nmap_graph_d M K J)
        (hs : Entry_d M x s H) (ht : Entry_d M x t J) : ∀ v, M.mem v s → M.mem v t := by
      intro v hv
      obtain_dep ⟨a, b, c, d, hab, hac, hbd, hv⟩ := ((hH.2 x s hs).2 v).mp hv
      obtain_dep ⟨e, hae⟩ := (hJ.2 x t ht).1 a b hab
      have he := (hφ a).mp (ih a b hab) c e ⟨⟨H, hH, hac⟩, ⟨J, hJ, hae⟩⟩
      exact ((hJ.2 x t ht).2 v).mpr ⟨a, b, e, d, hab, hae, hbd, he ▸ hv⟩
    exact hE.eq_of_same_members s t (fun v => ⟨sub hH hJ hs ht v, sub hJ hH ht hs v⟩)))
  exact fun s t hs ht => (hφ x).mp (hall x) s t ⟨hs, ht⟩

/-- 搬运后的逐成员递归式，不再向调用者暴露部分递归图。 -/
theorem nmap_mem_l (hE : Extensional M) (hI : Mem_ind_d M) {K x t} (h : Nmap_d M K x t) (v) :
    M.mem v t ↔ ∃ s b a c, Entry_d M s b x ∧ Nmap_d M K s a ∧ Entry_d M b c K ∧ KPair_d M v a c := by
  obtain_dep ⟨H, hH, ht⟩ := h
  constructor
  · intro hv
    obtain_dep ⟨s, b, a, c, hs, ha, hc, hv⟩ := ((hH.2 x t ht).2 v).mp hv
    exact_pack ⟨s, b, a, c, hs, ⟨H, hH, ha⟩, hc, hv⟩
  · rintro ⟨s, b, a, c, hs, ha, hc, hv⟩
    obtain_dep ⟨a', ha'⟩ := (hH.2 x t ht).1 s b hs
    have he := nmap_unique_l M hE hI K s a a' ha ⟨H, hH, ha'⟩
    exact ((hH.2 x t ht).2 v).mpr ⟨s, b, a', c, hs, ha', hc, he ▸ hv⟩

theorem nmap_union_l (hE : Extensional M) (hI : Mem_ind_d M) {K A H}
    (hA : ∀ J, M.mem J A → Nmap_graph_d M K J) (hH : M.IsUnionOf H A) : Nmap_graph_d M K H := by
  constructor
  · intro v hv
    obtain_dep ⟨J, hJ, hv⟩ := (hH v).mp hv
    exact (hA J hJ).1 v hv
  · intro x t ht
    obtain_dep ⟨J, hJ, ht⟩ := (entry_union_l M hH x t).mp ht
    have hj := hA J hJ
    refine ⟨fun s b hs => ?_, fun v => ?_⟩
    · obtain_dep ⟨a, ha⟩ := (hj.2 x t ht).1 s b hs
      exact ⟨a, (entry_union_l M hH s a).mpr ⟨J, hJ, ha⟩⟩
    · constructor
      · intro hv
        obtain_dep ⟨s, b, a, c, hs, ha, hc, hv⟩ := ((hj.2 x t ht).2 v).mp hv
        exact_pack ⟨s, b, a, c, hs, (entry_union_l M hH s a).mpr ⟨J, hJ, ha⟩, hc, hv⟩
      · rintro ⟨s, b, a, c, hs, ha, hc, hv⟩
        obtain_dep ⟨F, hF, ha⟩ := (entry_union_l M hH s a).mp ha
        obtain_dep ⟨a', ha'⟩ := (hj.2 x t ht).1 s b hs
        have he := nmap_unique_l M hE hI K s a a' ⟨F, hA F hF, ha⟩ ⟨J, hj, ha'⟩
        exact ((hj.2 x t ht).2 v).mpr ⟨s, b, a', c, hs, ha', hc, he ▸ hv⟩

theorem nmap_adjoin_l (hE : Extensional M) (hI : Mem_ind_d M)
    (hP : ∀ a b, ∃ p, Pair_d M p a b) (hU : ∀ F, ∃ S, M.IsUnionOf S F)
    {K H x t} (hH : Nmap_graph_d M K H) (ht : Nmap_step_d M K H x t) : Nmap_d M K x t := by
  obtain_dep ⟨p, hp⟩ := (kpair_interpretation_l M hE hP).total x t
  obtain_dep ⟨J, hJ⟩ := set_insert_l M hP hU H p
  have hj y s : Entry_d M y s J ↔ Entry_d M y s H ∨ (y = x ∧ s = t) := by
    constructor
    · rintro ⟨v, hv, hvJ⟩
      rcases (hJ v).mp hvJ with hvH | rfl
      · exact Or.inl ⟨v, hv, hvH⟩
      · exact Or.inr (kpair_injective_l M hv hp)
    · rintro (⟨v, hv, hvH⟩ | ⟨rfl, rfl⟩)
      · exact ⟨v, hv, (hJ v).mpr (Or.inl hvH)⟩
      · exact ⟨p, hp, (hJ p).mpr (Or.inr rfl)⟩
  have agree {y s a} (hs : Entry_d M y s J) (ha : Entry_d M y a H) : s = a := by
    rcases (hj y s).mp hs with hs | ⟨rfl, rfl⟩
    · exact nmap_unique_l M hE hI K y s a ⟨H, hH, hs⟩ ⟨H, hH, ha⟩
    · exact hE.eq_of_same_members _ _ (fun v => (ht.2 v).trans ((hH.2 y a ha).2 v).symm)
  have step {y s} (hs : Nmap_step_d M K H y s) : Nmap_step_d M K J y s := by
    refine ⟨fun a b hab => ?_, fun v => ?_⟩
    · obtain_dep ⟨c, hc⟩ := hs.1 a b hab
      exact ⟨c, (hj a c).mpr (Or.inl hc)⟩
    · constructor
      · intro hv
        obtain_dep ⟨a, b, c, d, hab, hac, hbd, hv⟩ := (hs.2 v).mp hv
        exact_pack ⟨a, b, c, d, hab, (hj a c).mpr (Or.inl hac), hbd, hv⟩
      · rintro ⟨a, b, c, d, hab, hac, hbd, hv⟩
        obtain_dep ⟨c', hc'⟩ := hs.1 a b hab
        exact (hs.2 v).mpr ⟨a, b, c', d, hab, hc', hbd, agree hac hc' ▸ hv⟩
  refine ⟨J, ⟨?_, ?_⟩, (hj x t).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro v hv
    rcases (hJ v).mp hv with hv | rfl
    · exact hH.1 v hv
    · exact ⟨x, t, hp⟩
  · intro y s hs
    rcases (hj y s).mp hs with hs | ⟨rfl, rfl⟩
    · exact step (hH.2 y s hs)
    · exact step ht

theorem nmap_entry_l (hE : Extensional M) (hI : Mem_ind_d M)
    (hP : ∀ a b, ∃ p, Pair_d M p a b) {K x t} (h : Nmap_d M K x t) (a c) :
    Entry_d M a c t ↔ ∃ s b, Entry_d M s b x ∧ Nmap_d M K s a ∧ Entry_d M b c K := by
  constructor
  · rintro ⟨v, hv, hvt⟩
    obtain_dep ⟨s, b, a', c', hs, ha, hc, hv'⟩ := (nmap_mem_l M hE hI h v).mp hvt
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv'
    exact ⟨s, b, hs, ha, hc⟩
  · rintro ⟨s, b, hs, ha, hc⟩
    obtain_dep ⟨v, hv⟩ := (kpair_interpretation_l M hE hP).total a c
    exact ⟨v, hv, (nmap_mem_l M hE hI h v).mpr ⟨s, b, a, c, hs, ha, hc, hv⟩⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Basic

section _merged_2_Construction
/-! # 原 ZF 内的名称搬运存在定理

先收集全部子名称的部分递归图，再取并、分离加权像并加入当前根。内部条目
归纳的正文始终是实际原公式，故构造适用于外部非良基的任意地模型。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

/-- 任意关系对象的左坐标集合由二重并集分离得到，允许对象包含非有序对成员。 -/
theorem entry_domain_l (hZF : M.Models ZF) (x : M.Domain) :
    ∃ D, ∀ s, M.mem s D ↔ ∃ b, Entry_d M s b x := by
  obtain_dep ⟨U, hU⟩ := KP.exists_union (ZF.modelsKP hZF) x
  obtain_dep ⟨V, hV⟩ := KP.exists_union (ZF.modelsKP hZF) U
  let ρ : Env M 1 := ⟨fun _ => x, fun _ => x⟩
  let φ : UnarySchema 1 := { code := closedₛ .existsE (entry_m (.bound 1) .newest (.bound 2)) }
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ρ V
  have hφ s : φ.denote ρ s ↔ ∃ b, Entry_d M s b x := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, entry_sat_l M hZF.1]
    rfl
  refine ⟨D, fun s => (hD s).trans ?_⟩
  change (M.mem s V ∧ φ.denote ρ s) ↔ _
  rw [hφ]
  refine ⟨And.right, fun ⟨b, p, hp, hpx⟩ => ?_⟩
  obtain_dep ⟨a, hap, hsa⟩ := (kpair_union_l M hp s).mpr (Or.inl rfl)
  exact ⟨(hV s).mpr ⟨a, (hU a).mpr ⟨p, hpx, hap⟩, hsa⟩, b, p, hp, hpx⟩

private theorem nmap_image_l (hZF : M.Models ZF) (K H x : M.Domain) : ∃ t, ∀ v,
    M.mem v t ↔ ∃ s b a c, Entry_d M s b x ∧ Entry_d M s a H ∧ Entry_d M b c K ∧ KPair_d M v a c := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨A, hA⟩ := check_range_l M hZF H
  obtain_dep ⟨C, hC⟩ := check_range_l M hZF K
  obtain_dep ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I A C
  let ρ : Env M 3 := ((⟨fun _ => K, fun _ => K⟩ : Env M 1).push H).push x
  let φ : BinarySchema 3 := {
    code := closedₛ .existsE (.existsE (.conj (entry_m (.bound 1) .newest (.bound 4))
      (.conj (entry_m (.bound 1) (.bound 3) (.bound 5)) (entry_m .newest (.bound 2) (.bound 6))))) }
  have hφ a c : φ.denote ρ a c ↔ ∃ s b, Entry_d M s b x ∧ Entry_d M s a H ∧ Entry_d M b c K := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, entry_sat_l M hZF.1]
    rfl
  obtain_dep ⟨t, ht⟩ := ZF.separation_exists_d hZF (UnarySchema.relationMember kpair_convention_l φ) ρ P
  refine ⟨t, fun v => (ht v).trans ?_⟩
  rw [hP v, Formula.satisfies_relationMember_iff I φ ρ v]
  constructor
  · rintro ⟨_, a, c, hv, h⟩
    obtain_dep ⟨s, b, hs, ha, hc⟩ := (hφ a c).mp h
    exact_pack ⟨s, b, a, c, hs, ha, hc, hv⟩
  · rintro ⟨s, b, a, c, hs, ha, hc, hv⟩
    exact ⟨⟨a, (hA a).mpr ⟨s, ha⟩, c, (hC c).mpr ⟨b, hc⟩, hv⟩,
      a, c, hv, (hφ a c).mpr ⟨s, b, hs, ha, hc⟩⟩

private theorem nmap_collect_l (hZF : M.Models ZF) (K x : M.Domain)
    (h : ∀ s b, Entry_d M s b x → ∃ t, Nmap_d M K s t) :
    ∃ C, (∀ H, M.mem H C → Nmap_graph_d M K H) ∧
      ∀ s b, Entry_d M s b x → ∃ H t, M.mem H C ∧ Entry_d M s t H := by
  obtain_dep ⟨D, hD⟩ := entry_domain_l M hZF x
  let ρ : Env M 1 := ⟨fun _ => K, fun _ => K⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .conj (nmap_graph_m (.bound 2) .newest) (.existsE (entry_m (.bound 2) .newest (.bound 1))) }
  have hφ s H : φ.denote ρ s H ↔ Nmap_graph_d M K H ∧ ∃ t, Entry_d M s t H := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      nmap_graph_sat_l M hZF.1, entry_sat_l M hZF.1]
    rfl
  obtain ⟨C₀, hc⟩ := ZF.collection_exists_d hZF φ ρ D (fun s hs => by
    obtain_dep ⟨b, hs⟩ := (hD s).mp hs
    obtain_dep ⟨t, H, hH, ht⟩ := h s b hs
    exact ⟨H, (hφ s H).mpr ⟨hH, t, ht⟩⟩)
  let ψ : UnarySchema 1 := { code := closedₛ nmap_graph_m (.bound 1) .newest }
  obtain_dep ⟨C, hC'⟩ := ZF.separation_exists_d hZF ψ ρ C₀
  have hC H : M.mem H C ↔ M.mem H C₀ ∧ Nmap_graph_d M K H :=
    (hC' H).trans (and_congr_right fun _ => readₛ nmap_graph_sat_l M hZF.1 (ρ.push H) _ _)
  refine ⟨C, fun H hH => ((hC H).mp hH).2, fun s b hs => ?_⟩
  obtain_dep ⟨H, hH, hφH⟩ := hc s ((hD s).mpr ⟨b, hs⟩)
  obtain_dep ⟨hH', t, ht⟩ := (hφ s H).mp hφH
  exact ⟨H, t, (hC H).mpr ⟨hH, hH'⟩, ht⟩

/-- 只消费原 ZF，一次构造任意标签关系的内部递归搬运图。 -/
theorem nmap_exists_l (hZF : M.Models ZF) (K x : M.Domain) : ∃ t, Nmap_d M K x t := by
  let ρ : Env M 1 := ⟨fun _ => K, fun _ => K⟩
  let φ : UnarySchema 1 := { code := closedₛ .existsE (nmap_m (.bound 2) (.bound 1) .newest) }
  have hφ x : φ.denote ρ x ↔ ∃ t, Nmap_d M K x t := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, nmap_sat_l M hZF.1]
    rfl
  apply (hφ x).mp
  apply entry_ind_l (check_ind_l M hZF) φ ρ
  intro x ih
  apply (hφ x).mpr
  obtain_dep ⟨C, hC, hc⟩ := nmap_collect_l M hZF K x (fun s b hs => (hφ s).mp (ih s b hs))
  obtain_dep ⟨H, hH⟩ := KP.exists_union (ZF.modelsKP hZF) C
  have hg := nmap_union_l M hZF.1 (check_ind_l M hZF) hC hH
  obtain_dep ⟨t, ht⟩ := nmap_image_l M hZF K H x
  refine ⟨t, nmap_adjoin_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF))
    (KP.exists_union (ZF.modelsKP hZF)) hg ⟨?_, ht⟩⟩
  intro s b hs
  obtain_dep ⟨J, a, hJ, ha⟩ := hc s b hs
  exact ⟨a, (entry_union_l M hH s a).mpr ⟨J, hJ, ha⟩⟩

/-- 递归图的值域直接给出目标名称的闭支撑。 -/
theorem nmap_name_l (hZF : M.Models ZF) {K Q x t}
    (hK : ∀ b c, Entry_d M b c K → M.mem c Q) (h : Nmap_d M K x t) : Name_d M Q t := by
  obtain_dep ⟨H, hH, ht⟩ := h
  obtain_dep ⟨W, hW⟩ := check_range_l M hZF H
  refine ⟨W, (hW t).mpr ⟨x, ht⟩, fun a ha v hva => ?_⟩
  obtain_dep ⟨y, hya⟩ := (hW a).mp ha
  obtain_dep ⟨s, b, c, d, _, hsc, hbd, hv⟩ := ((hH.2 y a hya).2 v).mp hva
  exact ⟨c, d, hv, (hW c).mpr ⟨s, hsc⟩, hK b d hbd⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Construction
