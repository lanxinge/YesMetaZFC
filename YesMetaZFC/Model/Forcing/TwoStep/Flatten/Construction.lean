import YesMetaZFC.Model.Forcing.Names.Depth
import YesMetaZFC.Model.Forcing.TwoStep.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Syntax
/-! # 二步名称摊平的内部递归规格

τ 的三层条目后继 a 递归摊平；条件 (p,s) 在 p 迫使 (a,s)∈τ 时接入其值。
三层后继构成实际集合，所有力迫测试使用已有原公式，递归图仍为原模型内对象。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

set_predicate Flat_step_d / flat_step_m (B R z C H x t) in M :=
  ⟪(∀ a, entry_path_sat_l[3] (x, a) → (∃ u, entry_sat_l(a, u, H))) ∧ (∀ v, v ∈ t ↔
    (∃ a c p s u, entry_path_sat_l[3] (x, a) ∧ c ∈ C ∧ kpair_sat_l(c, p, s) ∧
    rel_force_sat_l(B, R, z, x, p, a, s) ∧ entry_sat_l(a, u, H) ∧ kpair_sat_l(v, u, c)))⟫

set_predicate Flat_graph_d / flat_graph_m (B R z C H) in M :=
  ⟪(∀ v ∈ H, ∃ x t, kpair_sat_l(v, x, t)) ∧ (∀ x t, entry_sat_l(x, t, H) → flat_step_sat_l(B, R, z, C, H, x, t))⟫

set_predicate Flat_d / flat_m (B R z C x t) in M :=
  ⟪∃ H, flat_graph_sat_l(B, R, z, C, H) ∧ entry_sat_l(x, t, H)⟫




end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Syntax

section _merged_1_Recursion
/-! # 三层条目递归的唯一性及部分图装配

摊平的递归参数严格沿三层原名称条目下降。部分图以实际模型集合取并及添根，
唯一性由固定深度的内部公式归纳给出。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

section
variable {M : YesMetaZFC.SetTheory.Structure}

private set_predicate flat_unique_native_d / flat_unique_m (B R z C x) in M satisfies flat_unique_shape_l :=
  ⟪∀ y z', (Flat_d(B, R, z, C, x, y) ∧ Flat_d(B, R, z, C, x, z')) → Formula.satisfies_extensionalEq_iff_eq(y, z')⟫

end

theorem flat_unique_l (hE : Extensional M) (hI : Mem_ind_d M) (B R z C x : M.Domain) :
    ∀ s t, Flat_d M B R z C x s → Flat_d M B R z C x t → s = t := by
  let ρ : Env M 4 := (((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push C
  let φ : UnarySchema 4 := { code := closedₛ flat_unique_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ x : φ.denote ρ x ↔ ∀ s t, Flat_d M B R z C x s ∧ Flat_d M B R z C x t → s = t := by
    simp only [schema_eval, φ, flat_unique_m, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_conj_iff, flat_sat_l M hE,
      Formula.satisfies_extensionalEq_iff_eq hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
    rfl
  have hall := entry_path_ind_l hE hI 3 (by decide) φ ρ (fun x ih => (hφ x).mpr (by
    rintro s t ⟨⟨H, hH, hs⟩, ⟨J, hJ, ht⟩⟩
    have sub {H J s t} (hH : Flat_graph_d M B R z C H) (hJ : Flat_graph_d M B R z C J)
        (hs : Entry_d M x s H) (ht : Entry_d M x t J) : ∀ v, M.mem v s → M.mem v t := by
      intro v hv
      obtain_dep ⟨a, c, p, b, u, ha, hc, hcp, hf, hau, hv⟩ := ((hH.2 x s hs).2 v).mp hv
      obtain_dep ⟨w, haw⟩ := (hJ.2 x t ht).1 a ha
      have he := (hφ a).mp (ih a ha) u w ⟨⟨H, hH, hau⟩, ⟨J, hJ, haw⟩⟩
      exact ((hJ.2 x t ht).2 v).mpr ⟨a, c, p, b, w, ha, hc, hcp, hf, haw, he ▸ hv⟩
    exact hE.eq_of_same_members s t (fun v => ⟨sub hH hJ hs ht v, sub hJ hH ht hs v⟩)))
  exact fun s t hs ht => (hφ x).mp (hall x) s t ⟨hs, ht⟩

/-- 摊平后的成员递归式直接消费子名称的摊平关系。 -/
theorem flat_mem_l (hE : Extensional M) (hI : Mem_ind_d M) {B R z C x t}
    (h : Flat_d M B R z C x t) (v) : M.mem v t ↔ ∃ a c p s u,
      Entry_path_d M 3 x a ∧ M.mem c C ∧ KPair_d M c p s ∧ Rel_force_d M B R z x p a s ∧
        Flat_d M B R z C a u ∧ KPair_d M v u c := by
  obtain_dep ⟨H, hH, ht⟩ := h
  constructor
  · intro hv
    obtain_dep ⟨a, c, p, s, u, ha, hc, hcp, hf, hau, hv⟩ := ((hH.2 x t ht).2 v).mp hv
    exact_pack ⟨a, c, p, s, u, ha, hc, hcp, hf, ⟨H, hH, hau⟩, hv⟩
  · rintro ⟨a, c, p, s, u, ha, hc, hcp, hf, hu, hv⟩
    obtain_dep ⟨w, haw⟩ := (hH.2 x t ht).1 a ha
    have he := flat_unique_l M hE hI B R z C a u w hu ⟨H, hH, haw⟩
    exact ((hH.2 x t ht).2 v).mpr ⟨a, c, p, s, w, ha, hc, hcp, hf, haw, he ▸ hv⟩

theorem flat_union_l (hE : Extensional M) (hI : Mem_ind_d M) {B R z C A H}
    (hA : ∀ J, M.mem J A → Flat_graph_d M B R z C J) (hH : M.IsUnionOf H A) : Flat_graph_d M B R z C H := by
  refine ⟨fun v hv => ?_, fun x t ht => ?_⟩
  · obtain_dep ⟨J, hJ, hv⟩ := (hH v).mp hv
    exact (hA J hJ).1 v hv
  · obtain_dep ⟨J, hJ, ht⟩ := (entry_union_l M hH x t).mp ht
    have hj := hA J hJ
    refine ⟨fun a ha => ?_, fun v => ?_⟩
    · obtain_dep ⟨u, hau⟩ := (hj.2 x t ht).1 a ha
      exact ⟨u, (entry_union_l M hH a u).mpr ⟨J, hJ, hau⟩⟩
    · constructor
      · intro hv
        obtain_dep ⟨a, c, p, s, u, ha, hc, hcp, hf, hau, hv⟩ := ((hj.2 x t ht).2 v).mp hv
        exact_pack ⟨a, c, p, s, u, ha, hc, hcp, hf, (entry_union_l M hH a u).mpr ⟨J, hJ, hau⟩, hv⟩
      · rintro ⟨a, c, p, s, u, ha, hc, hcp, hf, hau, hv⟩
        obtain_dep ⟨F, hF, hau⟩ := (entry_union_l M hH a u).mp hau
        obtain_dep ⟨w, haw⟩ := (hj.2 x t ht).1 a ha
        have he := flat_unique_l M hE hI B R z C a u w ⟨F, hA F hF, hau⟩ ⟨J, hj, haw⟩
        exact ((hj.2 x t ht).2 v).mpr ⟨a, c, p, s, w, ha, hc, hcp, hf, haw, he ▸ hv⟩

theorem flat_adjoin_l (hE : Extensional M) (hI : Mem_ind_d M)
    (hP : ∀ a b, ∃ p, Pair_d M p a b) (hU : ∀ F, ∃ S, M.IsUnionOf S F)
    {B R z C H x t} (hH : Flat_graph_d M B R z C H) (ht : Flat_step_d M B R z C H x t) : Flat_d M B R z C x t := by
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
    · exact flat_unique_l M hE hI B R z C y s a ⟨H, hH, hs⟩ ⟨H, hH, ha⟩
    · exact hE.eq_of_same_members _ _ (fun v => (ht.2 v).trans ((hH.2 y a ha).2 v).symm)
  have step {y s} (hs : Flat_step_d M B R z C H y s) : Flat_step_d M B R z C J y s := by
    refine ⟨fun a ha => ?_, fun v => ?_⟩
    · obtain_dep ⟨u, hau⟩ := hs.1 a ha
      exact ⟨u, (hj a u).mpr (Or.inl hau)⟩
    · constructor
      · intro hv
        obtain_dep ⟨a, c, p, b, u, ha, hc, hcp, hf, hau, hv⟩ := (hs.2 v).mp hv
        exact_pack ⟨a, c, p, b, u, ha, hc, hcp, hf, (hj a u).mpr (Or.inl hau), hv⟩
      · rintro ⟨a, c, p, b, u, ha, hc, hcp, hf, hau, hv⟩
        obtain_dep ⟨w, haw⟩ := hs.1 a ha
        exact (hs.2 v).mpr ⟨a, c, p, b, w, ha, hc, hcp, hf, haw, agree hau haw ▸ hv⟩
  refine ⟨J, ⟨?_, ?_⟩, (hj x t).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro v hv
    rcases (hJ v).mp hv with hv | rfl
    · exact hH.1 v hv
    · exact ⟨x, t, hp⟩
  · intro y s hs
    rcases (hj y s).mp hs with hs | ⟨rfl, rfl⟩
    · exact step (hH.2 y s hs)
    · exact step ht

theorem flat_entry_l (hE : Extensional M) (hI : Mem_ind_d M) (hP : ∀ a b, ∃ p, Pair_d M p a b)
    {B R z C x t} (h : Flat_d M B R z C x t) (u c) : Entry_d M u c t ↔ ∃ a p s,
      Entry_path_d M 3 x a ∧ M.mem c C ∧ KPair_d M c p s ∧ Rel_force_d M B R z x p a s ∧ Flat_d M B R z C a u := by
  constructor
  · rintro ⟨v, hv, hvt⟩
    obtain_dep ⟨a, c', p, s, u', ha, hc, hcp, hf, hau, hv'⟩ := (flat_mem_l M hE hI h v).mp hvt
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv'
    exact_pack ⟨a, p, s, ha, hc, hcp, hf, hau⟩
  · rintro ⟨a, p, s, ha, hc, hcp, hf, hau⟩
    obtain_dep ⟨v, hv⟩ := (kpair_interpretation_l M hE hP).total u c
    exact ⟨v, hv, (flat_mem_l M hE hI h v).mpr ⟨a, c, p, s, u, ha, hc, hcp, hf, hau, hv⟩⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Recursion

section _merged_2_Construction
/-! # 原 ZF 内二步名称摊平的实际构造

固定深度的子名称集合收集部分递归图；其并的值域与二步条件集作笛卡尔积，
按真实关系力迫分离当前值，再添入当前根。目标名称支撑直接取递归图的值域。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

private theorem flat_image_l (hZF : M.Models ZF) (B R z C H x : M.Domain) : ∃ t, ∀ v,
    M.mem v t ↔ ∃ a c p s u, Entry_path_d M 3 x a ∧ M.mem c C ∧ KPair_d M c p s ∧
      Rel_force_d M B R z x p a s ∧ Entry_d M a u H ∧ KPair_d M v u c := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨A, hA⟩ := check_range_l M hZF H
  obtain_dep ⟨P, hP⟩ := ZF.exists_cartesianProduct hZF I A C
  let ρ : Env M 5 := ((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push H).push x
  let φ : BinarySchema 5 := {
    code := closedₛ .existsE (.existsE (.existsE (.conj (entry_path_m 3 (.bound 5) (.bound 2))
      (.conj (kpair_m (.bound 3) (.bound 1) .newest)
        (.conj (rel_force_m (.bound 9) (.bound 8) (.bound 7) (.bound 5) (.bound 1) (.bound 2) .newest)
          (entry_m (.bound 2) (.bound 4) (.bound 6))))))) }
  have hφ u c : φ.denote ρ u c ↔ ∃ a p s, Entry_path_d M 3 x a ∧ KPair_d M c p s ∧
      Rel_force_d M B R z x p a s ∧ Entry_d M a u H := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      entry_path_sat_l hZF.1, kpair_sat_l M hZF.1, rel_force_sat_l M hZF.1, entry_sat_l M hZF.1]
    rfl
  obtain_dep ⟨t, ht⟩ := ZF.separation_exists_d hZF (UnarySchema.relationMember kpair_convention_l φ) ρ P
  refine ⟨t, fun v => (ht v).trans ?_⟩
  rw [hP v, Formula.satisfies_relationMember_iff I φ ρ v]
  constructor
  · rintro ⟨⟨u, _, c, hc, hv⟩, u', c', hv', hφ'⟩
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hv hv'
    obtain_dep ⟨a, p, s, ha, hcp, hf, hau⟩ := (hφ u c).mp hφ'
    exact_pack ⟨a, c, p, s, u, ha, hc, hcp, hf, hau, hv⟩
  · rintro ⟨a, c, p, s, u, ha, hc, hcp, hf, hau, hv⟩
    exact ⟨⟨u, (hA u).mpr ⟨a, hau⟩, c, hc, hv⟩, u, c, hv, (hφ u c).mpr ⟨a, p, s, ha, hcp, hf, hau⟩⟩

private theorem flat_collect_l (hZF : M.Models ZF) (B R z C x : M.Domain)
    (h : ∀ a, Entry_path_d M 3 x a → ∃ t, Flat_d M B R z C a t) :
    ∃ D, (∀ H, M.mem H D → Flat_graph_d M B R z C H) ∧
      ∀ a, Entry_path_d M 3 x a → ∃ H t, M.mem H D ∧ Entry_d M a t H := by
  obtain_dep ⟨A, hA⟩ := entry_path_set_l M hZF 3 x
  let ρ : Env M 4 := (((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push C
  let φ : BinarySchema 4 := {
    code := closedₛ .conj (flat_graph_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) .newest)
      (.existsE (entry_m (.bound 2) .newest (.bound 1))) }
  have hφ a H : φ.denote ρ a H ↔ Flat_graph_d M B R z C H ∧ ∃ t, Entry_d M a t H := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      flat_graph_sat_l M hZF.1, entry_sat_l M hZF.1]
    rfl
  obtain ⟨D₀, hd⟩ := ZF.collection_exists_d hZF φ ρ A (fun a ha => by
    obtain_dep ⟨t, H, hH, ht⟩ := h a ((hA a).mp ha)
    exact ⟨H, (hφ a H).mpr ⟨hH, t, ht⟩⟩)
  let ψ : UnarySchema 4 := { code := closedₛ flat_graph_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨D, hD'⟩ := ZF.separation_exists_d hZF ψ ρ D₀
  have hD H : M.mem H D ↔ M.mem H D₀ ∧ Flat_graph_d M B R z C H :=
    (hD' H).trans (and_congr_right fun _ => readₛ flat_graph_sat_l M hZF.1 (ρ.push H) _ _ _ _ _)
  refine ⟨D, fun H hH => ((hD H).mp hH).2, fun a ha => ?_⟩
  obtain_dep ⟨H, hH, hφH⟩ := hd a ((hA a).mpr ha)
  obtain_dep ⟨hH', t, ht⟩ := (hφ a H).mp hφH
  exact ⟨H, t, (hD H).mpr ⟨hH, hH'⟩, ht⟩

/-- 只需原 ZF，任意输入对象都有实际内部摊平递归图。 -/
theorem flat_exists_l (hZF : M.Models ZF) (B R z C x : M.Domain) : ∃ t, Flat_d M B R z C x t := by
  let hI : Mem_ind_d M := check_ind_l M hZF
  let ρ : Env M 4 := (((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push C
  let φ : UnarySchema 4 := {
    code := closedₛ .existsE (flat_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest) }
  have hφ x : φ.denote ρ x ↔ ∃ t, Flat_d M B R z C x t := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, flat_sat_l M hZF.1]
    rfl
  apply (hφ x).mp
  apply entry_path_ind_l hZF.1 hI 3 (by decide) φ ρ
  intro x ih
  apply (hφ x).mpr
  obtain_dep ⟨D, hD, hd⟩ := flat_collect_l M hZF B R z C x (fun a ha => (hφ a).mp (ih a ha))
  obtain_dep ⟨H, hH⟩ := KP.exists_union (ZF.modelsKP hZF) D
  have hg := flat_union_l M hZF.1 hI hD hH
  obtain_dep ⟨t, ht⟩ := flat_image_l M hZF B R z C H x
  refine ⟨t, flat_adjoin_l M hZF.1 hI (KP.exists_pair (ZF.modelsKP hZF))
    (KP.exists_union (ZF.modelsKP hZF)) hg ⟨?_, ht⟩⟩
  intro a ha
  obtain_dep ⟨J, u, hJ, hau⟩ := hd a ha
  exact ⟨u, (entry_union_l M hH a u).mpr ⟨J, hJ, hau⟩⟩

/-- 摊平图的值域本身是目标名称的闭支撑，不增加任何外部递归实例。 -/
theorem flat_name_l (hZF : M.Models ZF) {B R z C x t} (h : Flat_d M B R z C x t) : Name_d M C t := by
  obtain_dep ⟨H, hH, ht⟩ := h
  obtain_dep ⟨Z, hZ⟩ := check_range_l M hZF H
  refine ⟨Z, (hZ t).mpr ⟨x, ht⟩, fun u hu v hv => ?_⟩
  obtain_dep ⟨a, hau⟩ := (hZ u).mp hu
  obtain_dep ⟨d, c, p, s, w, _, hc, _, _, hdw, hv⟩ := ((hH.2 a u hau).2 v).mp hv
  exact ⟨w, c, hv, (hZ w).mpr ⟨d, hdw⟩, hc⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Construction
