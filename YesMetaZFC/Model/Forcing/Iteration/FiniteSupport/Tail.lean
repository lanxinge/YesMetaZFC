import YesMetaZFC.Model.Forcing.Iteration.FiniteSupport.DirectUnion
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.CCC.Predense
import YesMetaZFC.Model.Forcing.Iteration.Fusion.Countable

section _merged_0_AmalgamationSyntax
/-! # 有限支撑尾部合并的原公式

两个条件在指定前缀之外没有共同坐标时，前缀相容性应提升为整条条件相容性。
这里把该断言写成原公式，下一模块在模型内部对阶段序数归纳。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

set_predicate Row_disjoint_d / row_disjoint_m (α p q) in M :=
  ⟪∀ i s t, entry_sat_l(i, s, p) → entry_sat_l(i, t, q) → i ∈ α⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_cmp_d / row_cmp_m (α B R p q) in M using I :=
  ⟪∃ a b, Formula.satisfies_isRestriction_iff(a, p, α) ∧ Formula.satisfies_isRestriction_iff(b, q, α) ∧
    cmp_sat_l(B, R, B, a, b)⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_amalgam_d / row_amalgam_m (α B R F H β) in M using I :=
  ⟪∀ D V p q, entry_sat_l(β, D, F) → entry_sat_l(β, V, H) → p ∈ D → q ∈ D → α ⊆ β →
    row_disjoint_sat_l(α, p, q) → row_cmp_sat_l(α, B, R, p, q) → cmp_sat_l(D, V, D, p, q)⟫


end YesMetaZFC.Model.Forcing.Internal
end _merged_0_AmalgamationSyntax

section _merged_1_Amalgamation
/-! # 有限支撑条件的尾部合并

在模型内部对阶段归纳。支撑并的最大坐标至多出现在一侧；另一侧已属于该坐标
之前的阶段。先在那里合并前缀，再用实际阶段链接保留剩余尾部。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

/-- 前缀相容且尾部坐标不交的两个有限支撑条件相容；只需原 ZF。 -/
theorem row_amalgam_l (hZF : M.Models ZF) {δ F H e ω α B R β D V p q}
    (h : Row_system_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) δ F H e)
    (hω : M.IsOmega ω)
    (hS : Row_system_supp_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) false ω F)
    (hB : Entry_d M α B F) (hR : Entry_d M α R H) (hD : Entry_d M β D F) (hV : Entry_d M β V H)
    (hp : M.mem p D) (hq : M.mem q D) (hαβ : M.MemberSubset α β)
    (hdis : Row_disjoint_d α p q)
    (hcmp : Row_cmp_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α B R p q) :
    Cmp_d M D V D p q := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  let ρ : Env M 5 := ((((⟨fun _ => α, fun _ => α⟩ : Env M 1).push B).push R).push F).push H
  let φ : UnarySchema 5 := { code := closedₛ row_amalgam_m (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ γ : φ.denote ρ γ ↔ Row_amalgam_d I α B R F H γ := readₛ row_amalgam_sat_l I hZF.1 _ _ _ _ _ _ _
  have all : ∀ γ, M.mem γ δ → φ.denote ρ γ := by
    intro θ hθ
    apply (h.conditions.1.mem hθ).induction (fun γ => φ.denote ρ γ)
    · obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φ.neg ρ θ
      exact ⟨C, fun γ => by simpa only [schema_eval, UnarySchema.neg, Formula.satisfies_neg_iff] using hC γ⟩
    · intro γ hγo ih
      apply (hφ γ).mpr
      intro D V p q hD hV hp hq hαγ hdis hcmp
      have hs := h.stages γ D V hD hV
      have hγ := (h.conditions.2.2 γ).mpr ⟨D, hD⟩
      have root := h.links α γ B R D V hB hR hD hV hαγ
      have self {θ r} (hr : Row_d M θ r) : M.IsRestrictionOf I r r θ :=
        ⟨hr.graph, fun i s => ⟨fun hh => ⟨hr.domain i s hh, hh⟩, And.right⟩⟩
      obtain_dep ⟨P, hP, hPf⟩ := hS γ D hD p hp
      obtain_dep ⟨Q, hQ, hQf⟩ := hS γ D hD q hq
      obtain_dep ⟨T, hT⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) P Q
      have hTf := ZF.finite_union_l I hZF hω hPf hQf hT
      have hTγ : M.MemberSubset T γ := fun i hi => ((hT i).mp hi).elim
        (fun hi => (hP i).mp hi |>.elim fun s hs' => (hs.rows p hp).domain i s hs')
        (fun hi => (hQ i).mp hi |>.elim fun s hs' => (hs.rows q hq).domain i s hs')
      classical
      by_cases ht : M.MemberSubset T α
      · have hpα : Row_d M α p := ⟨(hs.rows p hp).graph, (hs.rows p hp).functional,
          fun i s hi => ht i ((hT i).mpr (Or.inl ((hP i).mpr ⟨s, hi⟩)))⟩
        have hqα : Row_d M α q := ⟨(hs.rows q hq).graph, (hs.rows q hq).functional,
          fun i s hi => ht i ((hT i).mpr (Or.inr ((hQ i).mpr ⟨s, hi⟩)))⟩
        obtain_dep ⟨a, b, ha, hb, r, hra, hrb⟩ := hcmp
        have he := ha.eq hZF.1 (self hpα)
        subst a
        have he := hb.eq hZF.1 (self hqα)
        subst b
        obtain_dep ⟨p', hp', hpp⟩ := root.restrict p hp
        have he := hpp.eq hZF.1 (self hpα)
        subst p'
        obtain_dep ⟨q', hq', hqq⟩ := root.restrict q hq
        have he := hqq.eq hZF.1 (self hqα)
        subst q'
        have hrD := root.mem r hra.1
        exact ⟨r, ⟨hrD, fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) D (he ▸ hrD),
          (root.order r p hra.1 hp').mpr hra.2.2⟩, (root.order r q hra.1 hq').mpr hrb⟩
      · have hne : ∃ i, M.mem i T := by
          apply Classical.byContradiction
          intro he
          exact ht (fun i hi => False.elim (he ⟨i, hi⟩))
        obtain_dep ⟨m, hm, hmax⟩ := ZF.finite_max_l I hZF hω hγo hTf hTγ hne
        have hmγ := hTγ m hm
        have hmα : ¬ M.mem m α := by
          intro hmα
          apply ht
          intro i hi
          exact (hmax i hi).elim
            (fun him => (h.conditions.1.mem ((h.conditions.2.2 α).mpr ⟨B, hB⟩)).transitive m hmα i him)
            (fun he => he ▸ hmα)
        have hαm : M.MemberSubset α m := by
          rcases h.conditions.1.wellOrder.linear.compare α ((h.conditions.2.2 α).mpr ⟨B, hB⟩)
              m (h.conditions.1.transitive γ hγ m hmγ) with he | he | he
          · exact fun i hi => (he i).mp hi
          · exact (hγo.mem hmγ).transitive.memberSubset he
          · exact False.elim (hmα he)
        obtain_dep ⟨E, hE⟩ := (h.conditions.2.2 m).mp (h.conditions.1.transitive γ hγ m hmγ)
        obtain_dep ⟨W, hW⟩ := (h.relations.2.2 m).mp (h.conditions.1.transitive γ hγ m hmγ)
        have link := h.links m γ E W D V hE hW hD hV (hγo.transitive.memberSubset hmγ)
        have join {a b} (ha : M.mem a D) (hb : M.mem b D)
            (ham : ∀ i s, Entry_d M i s a → M.mem i m)
            (hd : Row_disjoint_d α a b) (hc : Row_cmp_d I α B R a b) : Cmp_d M D V D a b := by
          have harow : Row_d M m a := ⟨(hs.rows a ha).graph, (hs.rows a ha).functional, ham⟩
          obtain_dep ⟨a', haE, haa⟩ := link.restrict a ha
          have he := haa.eq hZF.1 (self harow)
          subst a'
          obtain_dep ⟨b', hbE, hbb⟩ := link.restrict b hb
          obtain_dep ⟨a₀, b₀, ha₀, hb₀, hc₀⟩ := hc
          have hc' : Row_cmp_d I α B R a b' := ⟨a₀, b₀, ha₀, hbb.trans hb₀ hαm, hc₀⟩
          obtain_dep ⟨r, hra, hrb⟩ := (hφ m).mp (ih m hmγ) E W a b' hE hW haE hbE hαm
            (fun i s t hi hj => hd i s t hi ((hbb.2 i t).mp hj).2) hc'
          obtain_dep ⟨s, hsp⟩ := row_splice_exists_l M hZF m r b
          obtain_dep ⟨hsD, hsb, hsr⟩ := link.splice b b' r s hb hbb hra.1 hrb hsp
          exact ⟨s, ⟨hsD, fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) D (he ▸ hsD),
            hs.order.trans s r a hsD (link.mem r hra.1) ha hsr ((link.order r a hra.1 haE).mpr hra.2.2)⟩, hsb⟩
        have lower {a} (had : ∀ i s, Entry_d M i s a → M.mem i T)
            (hn : ∀ s, ¬ Entry_d M m s a) : ∀ i s, Entry_d M i s a → M.mem i m := by
          intro i s hi
          exact (hmax i (had i s hi)).elim id (fun he => False.elim (hn s (he ▸ hi)))
        by_cases hpm : ∃ s, Entry_d M m s p
        · obtain_dep ⟨s, hps⟩ := hpm
          obtain_dep ⟨a, b, ha, hb, r, hra, hrb⟩ := hcmp
          obtain_dep ⟨t, htq, htp⟩ := join hq hp
            (lower (fun i s hi => (hT i).mpr (Or.inr ((hQ i).mpr ⟨s, hi⟩)))
              (fun t hqt => hmα (hdis m s t hps hqt)))
            (fun i s t hq hp => hdis i t s hp hq)
            ⟨b, a, hb, ha, r, ⟨hra.1, hra.2.1, hrb⟩, hra.2.2⟩
          exact ⟨t, ⟨htq.1, htq.2.1, htp⟩, htq.2.2⟩
        · exact join hp hq
            (lower (fun i s hi => (hT i).mpr (Or.inl ((hP i).mpr ⟨s, hi⟩)))
              (fun s hs => hpm ⟨s, hs⟩)) hdis hcmp
  exact (hφ β).mp (all β ((h.conditions.2.2 β).mpr ⟨D, hD⟩)) D V p q hD hV hp hq hαβ hdis hcmp

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Amalgamation

section _merged_2_Tail
/-! # 前缀之外的内部支撑大小

尾支撑用实际分离集合表示。可数个有限支撑条件的坐标并也在模型内部可数；
两个结论供有限大小归纳中的可数覆盖直接调用。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}}

set_predicate Row_tail_d / row_tail_m (α p D) in M :=
  ⟪∀ i, i ∈ D ↔ (∃ s, entry_sat_l(i, s, p)) ∧ ¬ i ∈ α⟫


variable (I : kpair_convention_l.Interpretation M) in
set_predicate Row_tail_bound_d / row_tail_bound_m (α p k) in M using I :=
  ⟪∃ D, row_tail_sat_l(α, p, D) ∧ Formula.satisfies_cardinalLessOrEqual_iff(D, k)⟫


theorem row_tail_exists_l (hZF : M.Models ZF) (α p : M.Domain) : ∃ D, Row_tail_d α p D := by
  obtain_dep ⟨S, hS⟩ := coord_exists_l M hZF p
  obtain_dep ⟨D, hD⟩ := KP.difference_exists_d (ZF.modelsKP hZF) α S
  exact ⟨D, fun i => (hD i).trans (and_congr_left fun _ => hS i)⟩

/-- 把一个已有尾坐标移入新前缀，尾支撑大小严格减少一个。 -/
theorem row_tail_delete_l (hZF : M.Models ZF) {α β p n s i}
    (hs : M.SuccessorOf s n) (hαβ : M.MemberSubset α β) (hiβ : M.mem i β) (hiα : ¬ M.mem i α)
    (hi : ∃ v, Entry_d M i v p)
    (hp : Row_tail_bound_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) α p s) :
    Row_tail_bound_d (kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))) β p n := by
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair (ZF.modelsKP hZF))
  obtain_dep ⟨D, hD, hd⟩ := hp
  obtain_dep ⟨E, hE⟩ := ZF.erase_set_l hZF i D
  obtain_dep ⟨f, hf⟩ := ZF.delete_bound_l I hZF hs hd ((hD i).mpr ⟨hi, hiα⟩) hE
  obtain_dep ⟨T, hT⟩ := row_tail_exists_l hZF β p
  obtain ⟨g, hg⟩ := ZF.exists_inclusionInjection hZF I (show M.MemberSubset T E from fun j hj => by
    obtain ⟨hj, hjβ⟩ := (hT j).mp hj
    exact (hE j).mpr ⟨(hD j).mpr ⟨hj, fun hjα => hjβ (hαβ j hjα)⟩, fun he => hjβ (he ▸ hiβ)⟩)
  exact ⟨T, hT, ZF.exists_compositionInjection hZF I hg hf⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Tail
