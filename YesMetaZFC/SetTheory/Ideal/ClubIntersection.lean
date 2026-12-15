import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 纯 ZF 中正则基数上的闭无界集交

在任意内部正则不可数基数 κ 上证明：函数闭点集为 club、二元 club 交为 club、
对角交为 club，以及少于 κ 个 club 的交仍为 club。全程只消费模型 ZF 与内部迭代，
不使用任何选择公理。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theoremₛ ordinal_max_mem_l (hE : Extensional M) {κ α β}
    (hκ : M.IsLimitOrdinal κ) (hα : M.mem α κ) (hβ : M.mem β κ) :
    ∃ γ, M.mem γ κ ∧ M.mem α γ ∧ M.mem β γ := by
  rcases hκ.1.compare_eq_l hE hα hβ with rfl | hαβ | hβα
  · obtain_dep ⟨γ, hγκ, hαγ⟩ := hκ.2.2 α hα
    exact ⟨γ, hγκ, hαγ, hαγ⟩
  · obtain_dep ⟨γ, hγκ, hβγ⟩ := hκ.2.2 β hβ
    exact ⟨γ, hγκ, (hκ.1.mem hγκ).transitive β hβγ α hαβ, hβγ⟩
  · obtain_dep ⟨γ, hγκ, hαγ⟩ := hκ.2.2 α hα
    exact ⟨γ, hγκ, hαγ, (hκ.1.mem hγκ).transitive α hαγ β hβα⟩

private theoremₛ ordinal_max_le_l (hE) {α ξ β}
    (hα : M.IsOrdinal α) (hξ : M.mem ξ α) (hβ : M.mem β α) :
    ∃ γ, M.mem γ α ∧ (M.mem ξ γ ∨ ξ = γ) ∧ (M.mem β γ ∨ β = γ) := by
  rcases hα.compare_eq_l hE hξ hβ with rfl | hξβ | hβξ
  · exact ⟨ξ, hξ, .inr rfl, .inr rfl⟩
  · exact ⟨β, hβ, .inl hξβ, .inr rfl⟩
  · exact ⟨ξ, hξ, .inr rfl, .inl hβξ⟩

private theoremₛ ordinal_succ_mem_limit_l {κ γ} (hKP : M.Models KP)
    (hκ) (hγ : M.mem γ κ) :
    ∃ s, M.mem s κ ∧ ∀ x, M.mem x s ↔ M.mem x γ ∨ x = γ := by
  letₛ s := ⟪succₛ(γ)⟫
  have hsEq x : M.mem x s ↔ M.mem x γ ∨ x = γ :=
    (hs x).trans (or_congr_right ⟨hKP.1.eq_of_same_members x γ, fun h => h ▸ fun _ => Iff.rfl⟩)
  have hγOrd := hκ.1.mem hγ
  have hsOrd : M.IsOrdinal s := KP.ordinal_of_transitive_l hKP
    (fun x hx y hy => (hsEq y).mpr (.inl (((hsEq x).mp hx).elim
      (fun h => hγOrd.transitive x h y hy) (fun h => h ▸ hy))))
    (fun x hx => ((hsEq x).mp hx).elim hγOrd.mem (fun h => h.symm ▸ hγOrd))
  rcases KP.ordinal_trichotomy_l hKP hsOrd hκ.1 with rfl | hsκ | hκs
  · obtain_dep ⟨δ, hδ, hγδ⟩ := hκ.2.2 γ hγ
    rcases (hsEq δ).mp hδ with hδγ | rfl
    · exact (KP.mem_irrefl_d hKP _ (hγOrd.transitive δ hδγ γ hγδ)).elim
    · exact (KP.mem_irrefl_d hKP _ hγδ).elim
  · exact ⟨s, hsκ, hsEq⟩
  · rcases (hsEq κ).mp hκs with hκγ | rfl
    · exact (KP.mem_irrefl_d hKP _ (hκ.1.transitive γ hγ κ hκγ)).elim
    · exact (KP.mem_irrefl_d hKP _ hγ).elim

section
local_alias "K" => ZF.modelsKP hZF
local_alias "J" => kp_pair_l K

/-- 把 Kuratowski 编码函数图转写为当前有序对解释下的集合函数。 -/
theoremₛ fn0_to_interp_l (hZF : M.Models ZF) {A B F} (hF : Fn0_d A B F) :
    ∃ G, M.IsSetFunctionFromTo I G A B ∧ ∀ a b, M.PairMember I a b G ↔ Rd_entry_d a b F := by
  letₛ (point) G := ⟪a ∈ A ↦ b ∈ B | Rd_entry_d(a, b, F)⟫ using I with hG, read
  case value =>
    intro a ha
    obtain_dep ⟨b, hb, h⟩ := hF.2.1 a ha
    exact ⟨b, hb, h, fun c hc => hF.2.2 a ha b hb c (hF.bound_l hc).2 h hc⟩
  exact ⟨G, hG, fun a b => (read a b).trans ⟨fun ⟨_, h⟩ => h,
    fun h => ⟨(hF.bound_l h).1, h⟩⟩⟩

section
variable {k : Nat} (φ : BinarySchema k)

private set_predicate Zf_rel_d / zf_rel_m (e:assign[k] x y) in M using φ :=
  ⟪binary_pred_sat_l(e, x, y)⟫

private set_predicate Zf_least_d / zf_least_m (e:assign[k] κ x y) in M using φ :=
  ⟪y ∈ κ ∧ binary_pred_sat_l(e, x, y) ∧ ∀ z ∈ y, ¬ binary_pred_sat_l(e, x, z)⟫

end

/-- 在纯 ZF 中用序数极小元确定性收集 κ 中的存在见证为 Kuratowski 函数图。 -/
theoremₛ zf_least_in_ordinal_l (hZF) {k}
    (φ : BinarySchema k) (ρ : Env M k) {X κ} (hκ : M.IsOrdinal κ)
    (ht : ∀ x, M.mem x X → ∃ y, M.mem y κ ∧ φ.denote ρ x y) :
    ∃ G, Fn0_d X κ G ∧ ∀ x y, Rd_entry_d x y G → M.mem x X ∧ M.mem y κ ∧ φ.denote ρ x y := by
  letₛ G := ⟪x ∈ X ↦ y ∈ κ | Zf_least_d[φ](ρ, κ, x, y)⟫ using J with hG, read
  case total =>
    intro x hx
    letₛ S := ⟪y ∈ κ | Zf_rel_d[φ](ρ, x, y)⟫
    obtain_dep ⟨y, hyκ, hy⟩ := ht x hx
    obtain_dep ⟨y₀, hy₀, hmin⟩ := hκ.wellOrder.least S (fun z hz => ((hS z).mp hz).1)
      ⟨y, (hS y).mpr ⟨hyκ, hy⟩⟩
    exact ⟨y₀, ⟨((hS y₀).mp hy₀).1, ((hS y₀).mp hy₀).2, fun z hzy hfz =>
      let hy₀κ := ((hS y₀).mp hy₀).1
      (hmin z ((hS z).mpr ⟨hκ.transitive y₀ hy₀κ z hzy, hfz⟩)).elim
        (fun he => KP.mem_irrefl_d K _ (hZF.1.eq_of_same_members y₀ z he ▸ hzy))
        (fun hyz => KP.mem_irrefl_d K _ ((hκ.mem hy₀κ).transitive z hzy y₀ hyz))⟩⟩
  case unique =>
    intro x _ y₁ y₂ ⟨hy₁, hφ₁, hm₁⟩ ⟨hy₂, hφ₂, hm₂⟩
    rcases hκ.compare_eq_l hZF.1 hy₁ hy₂ with rfl | h₁₂ | h₂₁
    · rfl
    · exact (hm₂ y₁ h₁₂ hφ₁).elim
    · exact (hm₁ y₂ h₂₁ hφ₂).elim
  case bound => exact fun _ _ _ h => h.1
  exact ⟨G, fn0_of_function_l K hG, fun x y hxy =>
    let ⟨hx, hyκ, hφ, _⟩ := (read x y).mp hxy
    ⟨hx, hyκ, hφ⟩⟩

private theoremₛ oc_fn_bound_l (hZF) {κ F γ}
    (hκ : M.IsRegularCardinal I κ) (hF : Fn0_d κ κ F) (hγ) :
    ∃ δ, M.mem δ κ ∧ M.mem γ δ ∧
      ∀ ξ η, (M.mem ξ γ ∨ ξ = γ) → Rd_entry_d ξ η F → M.mem η δ := by
  obtain_dep ⟨G, hG, readG⟩ := fn0_to_interp_l I hZF hF
  obtain_dep ⟨s, hsκ, hs⟩ := ordinal_succ_mem_limit_l K hκ.isLimitOrdinal hγ
  letₛ R := ⟪G ↾ s⟫ using I
  have hRs : M.IsSetFunctionFromTo I R s κ := by
    refine ⟨⟨hR.1, fun a b c hab hac => hG.1.2 a b c ((hR.2 a b).mp hab).2 ((hR.2 a c).mp hac).2⟩,
      fun a => ⟨fun ha => ?_, fun ⟨b, hb⟩ => ((hR.2 a b).mp hb).1⟩, fun a ha => ?_⟩
    · have haκ := ((hs a).mp ha).elim (fun h => hκ.isCardinal.1.transitive γ hγ a h) (fun he => he ▸ hγ)
      obtain_dep ⟨b, _, hab⟩ := hG.2.2 a haκ
      exact ⟨b, (hR.2 a b).mpr ⟨ha, hab⟩⟩
    · have haκ := ((hs a).mp ha).elim (fun h => hκ.isCardinal.1.transitive γ hγ a h) (fun he => he ▸ hγ)
      obtain_dep ⟨b, hb, hab⟩ := hG.2.2 a haκ
      exact ⟨b, hb, (hR.2 a b).mpr ⟨ha, hab⟩⟩
  letₛ ran := ⟪ranₛ(R)⟫
  obtain_dep ⟨b, hbκ, hb⟩ := (hκ.range_bounded_of_domain_mem hZF I hsκ hRs hran).exists_bound
  obtain_dep ⟨δ, hδκ, hγδ, hbδ⟩ := ordinal_max_mem_l hZF.1 hκ.isLimitOrdinal hγ hbκ
  refine ⟨δ, hδκ, hγδ, fun ξ η hξ hξη => ?_⟩
  have hηran : M.mem η ran := (hran η).mpr ⟨ξ, (hR.2 ξ η).mpr ⟨(hs ξ).mpr hξ, (readG ξ η).mpr hξη⟩⟩
  rcases hb η hηran with rfl | hηb
  · exact hbδ
  · exact (hκ.isCardinal.1.mem hδκ).transitive b hbδ η hηb

private set_predicate Oc_step_cond_d / oc_step_cond_m (F γ δ) in M :=
  ⟪γ ∈ δ ∧ ∀ ξ η, (ξ ∈ γ ∨ Formula.satisfies_extensionalEq_iff_eq(ξ, γ)) →
    rd_entry0_sat_l(ξ, η, F) → η ∈ δ⟫

/-- 纯 ZF 中 κ→κ 函数的非零极限闭点构成闭无界集。 -/
theoremₛ oc_fn_club_l (hZF) {ω κ F}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal I κ) (hF) :
    ∃ C, Oc_club_d κ C ∧ ∀ α, M.mem α C ↔
      M.mem α κ ∧ M.IsLimitOrdinal α ∧ ∀ ξ η, M.mem ξ α → Rd_entry_d ξ η F → M.mem η α := by
  let ρC : Env M 1 := (⟨Fin.elim0, fun _ => F⟩ : Env M 0).push F
  letₛ C := ⟪α ∈ κ |
    Formula.satisfies_isLimitOrdinal_iff(α) ∧ ∀ ξ η, ξ ∈ α → rd_entry0_sat_l(ξ, η, F) → η ∈ α⟫ with spec
  let φS : BinarySchema 1 := { code := closedₛ oc_step_cond_m (.bound 2) (.bound 1) .newest }
  have hφS γ δ : φS.denote ρC γ δ ↔ Oc_step_cond_d F γ δ := readₛ oc_step_cond_sat_l hZF.1 ..
  obtain_dep ⟨G₀, hG₀, readG₀⟩ := zf_least_in_ordinal_l hZF φS ρC hκ.isCardinal.1
    (fun γ hγ => oc_fn_bound_l I hZF hκ hF hγ |>.imp fun δ hδ => ⟨hδ.1, (hφS γ δ).mpr hδ.2⟩)
  obtain_dep ⟨G, hG, readG⟩ := fn0_to_interp_l I hZF hG₀
  refine ⟨C, ⟨⟨fun α hα => ((spec α).mp hα).1, fun α hακ hacc => ?_⟩, fun β hβ => ?_⟩, spec⟩
  · refine (spec α).mpr ⟨hακ, hacc.limit_l (hκ.isCardinal.1.mem hακ), fun ξ η hξ hξη => ?_⟩
    obtain_dep ⟨γ, hγα, hξγ, hγC⟩ := hacc.2 ξ hξ
    exact (hκ.isCardinal.1.mem hακ).transitive γ hγα η (((spec γ).mp hγC).2.2 ξ η hξγ hξη)
  · obtain_dep ⟨β₀, hβ₀κ, hββ₀⟩ := hκ.isLimitOrdinal.2.2 β hβ
    obtain_dep ⟨g, hg, hg₀, hgs⟩ := ZFC.iterate_l I hZF hω hG hβ₀κ
    letₛ α := ⟪⋃(ranₛ(g) as ran)⟫
    obtain_dep ⟨b, hbκ, hb⟩ := (hκ.range_bounded_of_domain_mem hZF I hωκ hg hran).exists_bound
    have hαb : M.MemberSubset α b := by
      intro x hx
      obtain_dep ⟨γ, hγran, hxγ⟩ := (hα x).mp hx
      rcases hb γ hγran with rfl | hγb
      · exact hxγ
      · exact (hκ.isCardinal.1.mem hbκ).transitive γ hγb x hxγ
    have hαTrans : M.TransitiveSet α := fun x hx y hy => by
      obtain_dep ⟨γ, hγran, hxγ⟩ := (hα x).mp hx
      obtain_dep ⟨n, hng⟩ := (hran γ).mp hγran
      have hγκ := hg.output_mem_of_pairMember hng
      exact (hα y).mpr ⟨γ, hγran, (hκ.isCardinal.1.mem hγκ).transitive x hxγ y hy⟩
    have hαOrd : M.IsOrdinal α := by
      balance [Structure.IsOrdinal.of_transitive_subset, hκ.isCardinal.1.mem]
    have hακ : M.mem α κ := by balance [ordinal_down_l K, hκ.isCardinal.1]
    obtain_dep ⟨z, hz, _⟩ := hω.1.1
    have hβ₀ran : M.mem β₀ ran := (hran β₀).mpr ⟨z, hg₀ z hz⟩
    have hβα : M.mem β α := (hα β).mpr ⟨β₀, hβ₀ran, hββ₀⟩
    have hαLim : M.IsLimitOrdinal α := by
      refine ⟨hαOrd, ⟨β, hβα⟩, fun ξ hξα => ?_⟩
      obtain_dep ⟨γ, hγran, hξγ⟩ := (hα ξ).mp hξα
      obtain_dep ⟨n, hng⟩ := (hran γ).mp hγran
      obtain_dep ⟨m, hmn, hmω⟩ := hω.1.2 n (hg.input_mem_of_pairMember hng)
      obtain_dep ⟨δ, _, hmδ⟩ := hg.2.2 m hmω
      have hδran : M.mem δ ran := (hran δ).mpr ⟨m, hmδ⟩
      have hγδ := ((hφS γ δ).mp (readG₀ γ δ ((readG γ δ).mp (hgs n m γ δ hmn hng hmδ))).2.2).1
      exact ⟨γ, (hα γ).mpr ⟨δ, hδran, hγδ⟩, hξγ⟩
    refine ⟨α, (spec α).mpr ⟨hακ, hαLim, fun ξ η hξα hξη => ?_⟩, hβα⟩
    obtain_dep ⟨γ, hγran, hξγ⟩ := (hα ξ).mp hξα
    obtain_dep ⟨n, hng⟩ := (hran γ).mp hγran
    obtain_dep ⟨m, hmn, hmω⟩ := hω.1.2 n (hg.input_mem_of_pairMember hng)
    obtain_dep ⟨δ, _, hmδ⟩ := hg.2.2 m hmω
    have hstep := ((hφS γ δ).mp (readG₀ γ δ ((readG γ δ).mp (hgs n m γ δ hmn hng hmδ))).2.2).2
    exact (hα η).mpr ⟨δ, (hran δ).mpr ⟨m, hmδ⟩, hstep ξ η (Or.inl hξγ) hξη⟩

private set_predicate Oc_inter_step_d / oc_inter_step_m (C₀ C₁ β α) in M :=
  ⟪α ∈ C₁ ∧ ∃ γ ∈ C₀, β ∈ γ ∧ γ ∈ α⟫

/-- 纯 ZF 中正则不可数基数上两个 club 的交仍为 club。 -/
theoremₛ oc_inter_club_l (hZF) {ω κ C₀ C₁}
    (hω hωκ) (hκ : M.IsRegularCardinal I κ)
    (hC₀ : Oc_club_d κ C₀) (hC₁ : Oc_club_d κ C₁) :
    ∃ C, Oc_club_d κ C ∧ ∀ α, M.mem α C ↔ M.mem α C₀ ∧ M.mem α C₁ := by
  letₛ C := ⟪z ∈ C₀ | z ∈ C₁⟫
  let φ : BinarySchema 2 := { code := closedₛ oc_inter_step_m (.bound 3) (.bound 2) (.bound 1) .newest }
  let ρ : Env M 2 := ((⟨Fin.elim0, fun _ => C₀⟩ : Env M 0).push C₀).push C₁
  have hφ β α : φ.denote ρ β α ↔ Oc_inter_step_d C₀ C₁ β α := readₛ oc_inter_step_sat_l ..
  obtain_dep ⟨F, hF, readF⟩ := zf_least_in_ordinal_l hZF φ ρ hκ.isCardinal.1 (fun β hβ => by
    obtain_dep ⟨γ, hγC₀, hβγ⟩ := hC₀.2 β hβ
    obtain_dep ⟨α, hαC₁, hγα⟩ := hC₁.2 γ (hC₀.1.1 γ hγC₀)
    exact ⟨α, hC₁.1.1 α hαC₁, (hφ β α).mpr ⟨hαC₁, γ, hγC₀, hβγ, hγα⟩⟩)
  obtain_dep ⟨CF, hCF, specF⟩ := oc_fn_club_l I hZF hω hωκ hκ hF
  refine ⟨C, ⟨⟨fun α hα => hC₀.1.1 α ((hC α).mp hα).1, fun α hακ hacc => (hC α).mpr ⟨
    hC₀.1.2 α hακ ⟨hacc.1.imp (fun _ h => ⟨h.1, ((hC _).mp h.2).1⟩),
      fun β hβ => (hacc.2 β hβ).imp (fun _ h => ⟨h.1, h.2.1, ((hC _).mp h.2.2).1⟩)⟩,
    hC₁.1.2 α hακ ⟨hacc.1.imp (fun _ h => ⟨h.1, ((hC _).mp h.2).2⟩),
      fun β hβ => (hacc.2 β hβ).imp (fun _ h => ⟨h.1, h.2.1, ((hC _).mp h.2.2).2⟩)⟩⟩⟩, ?_⟩, hC⟩
  intro β hβ
  obtain_dep ⟨α, hαCF, hβα⟩ := hCF.2 β hβ
  obtain_dep ⟨hακ, hαLim, hcl⟩ := (specF α).mp hαCF
  refine ⟨α, (hC α).mpr ⟨hC₀.mem_of_limit_subset_l hαLim hακ fun ξ hξ => ?_,
    hC₁.mem_of_limit_subset_l hαLim hακ fun ξ hξ => ?_⟩, hβα⟩
  · obtain_dep ⟨η, _, hξη⟩ := hF.2.1 ξ (hκ.isCardinal.1.transitive α hακ ξ hξ)
    have ⟨_, γ, hγC₀, hξγ, hγη⟩ := (hφ ξ η).mp (readF ξ η hξη).2.2
    have hηα := hcl ξ η hξ hξη
    exact ⟨γ, (hκ.isCardinal.1.mem hακ).transitive η hηα γ hγη, hξγ, hγC₀⟩
  · obtain_dep ⟨η, _, hξη⟩ := hF.2.1 ξ (hκ.isCardinal.1.transitive α hακ ξ hξ)
    have ⟨hηC₁, γ, _, hξγ, hγη⟩ := (hφ ξ η).mp (readF ξ η hξη).2.2
    have hηα := hcl ξ η hξ hξη
    exact ⟨η, hηα, (hκ.isCardinal.1.mem (hκ.isCardinal.1.transitive α hακ η hηα)).transitive
      γ hγη ξ hξγ, hηC₁⟩

private set_predicate Oc_diag_cond_d / oc_diag_cond_m (H γ δ) in M :=
  ⟪γ ∈ δ ∧ ∀ ξ A, (ξ ∈ γ ∨ Formula.satisfies_extensionalEq_iff_eq(ξ, γ)) →
    rd_entry0_sat_l(ξ, A, H) → ∃ η ∈ A, γ ∈ η ∧ η ∈ δ⟫

private set_predicate Oc_diag_fiber_d / oc_diag_fiber_m (H γ ξ η) in M :=
  ⟪∃ A, rd_entry0_sat_l(ξ, A, H) ∧ η ∈ A ∧ γ ∈ η⟫

/-- 纯 ZF 中正则不可数基数上 κ 列 club 的对角交仍为 club。 -/
theoremₛ oc_diagonal_club_l (hZF) {ω κ P H}
    (hω hωκ) (hκ : M.IsRegularCardinal I κ)
    (hH : Fn0_d κ P H) (hC : ∀ ξ A, Rd_entry_d ξ A H → Oc_club_d κ A) :
    ∃ D, Oc_club_d κ D ∧ ∀ α, M.mem α D ↔
      M.mem α κ ∧ ∀ ξ A, M.mem ξ α → Rd_entry_d ξ A H → M.mem α A := by
  let ρH : Env M 1 := (⟨Fin.elim0, fun _ => H⟩ : Env M 0).push H
  letₛ D := ⟪α ∈ κ | ∀ ξ A, ξ ∈ α → rd_entry0_sat_l(ξ, A, H) → α ∈ A⟫ with spec
  let φS : BinarySchema 1 := { code := closedₛ oc_diag_cond_m (.bound 2) (.bound 1) .newest }
  have hφS γ δ : φS.denote ρH γ δ ↔ Oc_diag_cond_d H γ δ := readₛ oc_diag_cond_sat_l hZF.1 ..
  obtain_dep ⟨F, hF, readF⟩ := zf_least_in_ordinal_l hZF φS ρH hκ.isCardinal.1 (fun γ hγ => by
    obtain_dep ⟨s, hsκ, hs⟩ := ordinal_succ_mem_limit_l K hκ.isLimitOrdinal hγ
    let ψ : BinarySchema 2 := { code := closedₛ oc_diag_fiber_m (.bound 3) (.bound 2) (.bound 1) .newest }
    let ρψ : Env M 2 := ρH.push γ
    have hψ ξ η : ψ.denote ρψ ξ η ↔ Oc_diag_fiber_d H γ ξ η := readₛ oc_diag_fiber_sat_l hZF.1 ..
    obtain_dep ⟨g₀, hg₀, readg₀⟩ := zf_least_in_ordinal_l hZF ψ ρψ hκ.isCardinal.1 (fun ξ hξ => by
      have hξκ := ((hs ξ).mp hξ).elim (fun h => hκ.isCardinal.1.transitive γ hγ ξ h) (fun he => he ▸ hγ)
      obtain_dep ⟨A, _, hξA⟩ := hH.2.1 ξ hξκ
      obtain_dep ⟨η, hηA, hγη⟩ := (hC ξ A hξA).2 γ hγ
      exact ⟨η, (hC ξ A hξA).1.1 η hηA, (hψ ξ η).mpr ⟨A, hξA, hηA, hγη⟩⟩)
    obtain_dep ⟨g, hg, readg⟩ := fn0_to_interp_l I hZF hg₀
    letₛ ran := ⟪ranₛ(g)⟫
    obtain_dep ⟨b, hbκ, hb⟩ := (hκ.range_bounded_of_domain_mem hZF I hsκ hg hran).exists_bound
    obtain_dep ⟨δ, hδκ, hγδ, hbδ⟩ := ordinal_max_mem_l hZF.1 hκ.isLimitOrdinal hγ hbκ
    refine ⟨δ, hδκ, (hφS γ δ).mpr ⟨hγδ, fun ξ A hξ hξA => ?_⟩⟩
    obtain_dep ⟨η, _, hξη⟩ := hg₀.2.1 ξ ((hs ξ).mpr hξ)
    obtain_dep ⟨A', hξA', hηA', hγη⟩ := (hψ ξ η).mp (readg₀ ξ η hξη).2.2
    have eq := hH.2.2 ξ (hH.bound_l hξA).1 A' (hH.bound_l hξA').2 A (hH.bound_l hξA).2 hξA' hξA
    have hηran : M.mem η ran := (hran η).mpr ⟨ξ, (readg ξ η).mpr hξη⟩
    have hηδ : M.mem η δ := (hb η hηran).elim (fun he => he ▸ hbδ)
      (fun hηb => (hκ.isCardinal.1.mem hδκ).transitive b hbδ η hηb)
    exact ⟨η, eq ▸ hηA', hγη, hηδ⟩)
  obtain_dep ⟨CF, hCF, specCF⟩ := oc_fn_club_l I hZF hω hωκ hκ hF
  refine ⟨D, ⟨⟨fun α hα => ((spec α).mp hα).1, fun α hακ hacc => (spec α).mpr ⟨hακ, ?_⟩⟩, ?_⟩, spec⟩
  · intro ξ A hξα hξA
    apply (hC ξ A hξA).1.2 α hακ
    obtain_dep ⟨γ₀, hγ₀α, hξγ₀, hγ₀D⟩ := hacc.2 ξ hξα
    refine ⟨⟨γ₀, hγ₀α, ((spec γ₀).mp hγ₀D).2 ξ A hξγ₀ hξA⟩, fun β hβα => ?_⟩
    obtain_dep ⟨γ₁, hγ₁α, hγ₀, hβ⟩ := ordinal_max_le_l hZF.1 (hκ.isCardinal.1.mem hακ) hγ₀α hβα
    obtain_dep ⟨γ, hγα, hγ₁γ, hγD⟩ := hacc.2 γ₁ hγ₁α
    have hαOrd := hκ.isCardinal.1.mem hακ
    have hγOrd := hαOrd.mem hγα
    have hξγ : M.mem ξ γ := hγ₀.elim
      (fun h => hγOrd.transitive γ₁ hγ₁γ ξ ((hαOrd.mem hγ₁α).transitive γ₀ h ξ hξγ₀))
      (fun he => hγOrd.transitive γ₁ hγ₁γ ξ (he ▸ hξγ₀))
    have hβγ : M.mem β γ := hβ.elim (fun h => hγOrd.transitive γ₁ hγ₁γ β h) (fun he => he ▸ hγ₁γ)
    exact ⟨γ, hγα, hβγ, ((spec γ).mp hγD).2 ξ A hξγ hξA⟩
  · intro β hβ
    obtain_dep ⟨α, hαCF, hβα⟩ := hCF.2 β hβ
    obtain_dep ⟨hακ, hαLim, hcl⟩ := (specCF α).mp hαCF
    refine ⟨α, (spec α).mpr ⟨hακ, fun ξ A hξα hξA => ?_⟩, hβα⟩
    apply (hC ξ A hξA).1.2 α hακ
    obtain_dep ⟨δ₀, _, hξδ₀⟩ := hF.2.1 ξ (hκ.isCardinal.1.transitive α hακ ξ hξα)
    obtain ⟨_, hstep₀⟩ := (hφS ξ δ₀).mp (readF ξ δ₀ hξδ₀).2.2
    obtain_dep ⟨η₀, hη₀A, _, hη₀δ₀⟩ := hstep₀ ξ A (Or.inr rfl) hξA
    have hδ₀α := hcl ξ δ₀ hξα hξδ₀
    have hη₀α := (hκ.isCardinal.1.mem hακ).transitive δ₀ hδ₀α η₀ hη₀δ₀
    refine ⟨⟨η₀, hη₀α, hη₀A⟩, fun β' hβ'α => ?_⟩
    obtain_dep ⟨γ, hγα, hξγ, hβ'γ⟩ := ordinal_max_le_l hZF.1 (hκ.isCardinal.1.mem hακ) hξα hβ'α
    obtain_dep ⟨δ, _, hγδ⟩ := hF.2.1 γ (hκ.isCardinal.1.transitive α hακ γ hγα)
    have hδα := hcl γ δ hγα hγδ
    obtain_dep ⟨_, hstep⟩ := (hφS γ δ).mp (readF γ δ hγδ).2.2
    obtain_dep ⟨η, hηA, hγη, hηδ⟩ := hstep ξ A hξγ hξA
    have hηα := (hκ.isCardinal.1.mem hακ).transitive δ hδα η hηδ
    have hβ'η : M.mem β' η := hβ'γ.elim
      (fun h => (hκ.isCardinal.1.mem hακ |> fun hαOrd => (hαOrd.mem hηα).transitive γ hγη β' h))
      (fun he => he ▸ hγη)
    exact ⟨η, hηα, hβ'η, hηA⟩

/-- 纯 ZF 中正则不可数基数上少于 κ 个 club 的交仍为 club。 -/
theoremₛ oc_small_inter_club_l (hZF) {ω κ δ P H}
    (hω hωκ) (hκ : M.IsRegularCardinal I κ)
    (hδ : M.mem δ κ) (hH : Fn0_d δ P H) (hC) :
    ∃ C, Oc_club_d κ C ∧ ∀ α, M.mem α C ↔
      M.mem α κ ∧ ∀ ξ A, Rd_entry_d ξ A H → M.mem α A := by
  classical
  by_cases hne : ∃ ξ₀, M.mem ξ₀ δ
  · letₛ C := ⟪α ∈ κ | ∀ ξ A, rd_entry0_sat_l(ξ, A, H) → α ∈ A⟫ with spec
    letₛ P' := ⟪P ∪ {κ}⟫
    letₛ (point) H' := ⟪ξ ∈ κ ↦ A ∈ P' | (ξ ∈ δ ∧ Rd_entry_d(ξ, A, H)) ∨ (ξ ∉ δ ∧ A = κ)⟫ using J with hH', readH'
    case value =>
      intro ξ _
      by_cases hξ : M.mem ξ δ
      · obtain_dep ⟨A, _, hξA⟩ := hH.2.1 ξ hξ
        refine ⟨A, (hP' A).mpr (.inl (hH.bound_l hξA).2), .inl ⟨hξ, hξA⟩, fun A' hA' => ?_⟩
        rcases hA' with hA' | hA'
        · exact hH.2.2 ξ hξ A (hH.bound_l hξA).2 A' (hH.bound_l hA'.2).2 hξA hA'.2
        · exact (hA'.1 hξ).elim
      · refine ⟨κ, (hP' κ).mpr (.inr rfl), .inr ⟨hξ, rfl⟩, fun A' hA' => ?_⟩
        rcases hA' with hA' | hA'
        · exact (hξ hA'.1).elim
        · exact hA'.2.symm
    have hH'Fn := fn0_of_function_l K hH'
    obtain_dep ⟨D, hD, specD⟩ := oc_diagonal_club_l I hZF hω hωκ hκ hH'Fn (fun ξ A hξA => by
      rcases ((readH' ξ A).mp hξA).2 with ⟨_, hξ⟩ | ⟨_, rfl⟩
      · balance [hC]
      · exact oc_self_club_l hκ.isLimitOrdinal)
    obtain_dep ⟨T, hT, specT⟩ := oc_tail_club_l K hκ.isLimitOrdinal hδ
    obtain_dep ⟨E, hE, specE⟩ := oc_inter_club_l I hZF hω hωκ hκ hD hT
    refine ⟨C, ⟨⟨fun α hα => ((spec α).mp hα).1, fun α hακ hacc => (spec α).mpr ⟨hακ, ?_⟩⟩, ?_⟩, spec⟩
    · intro ξ A hξA
      apply (hC ξ A hξA).1.2 α hακ
      exact ⟨hacc.1.imp (fun _ h => ⟨h.1, ((spec _).mp h.2).2 ξ A hξA⟩),
        fun β hβ => (hacc.2 β hβ).imp (fun _ h => ⟨h.1, h.2.1, ((spec _).mp h.2.2).2 ξ A hξA⟩)⟩
    · intro β hβ
      obtain_dep ⟨α, hαE, hβα⟩ := hE.2 β hβ
      obtain ⟨hαD, hαT⟩ := (specE α).mp hαE
      obtain ⟨hακ, hαcl⟩ := (specD α).mp hαD
      have hδα := ((specT α).mp hαT).2
      refine ⟨α, (spec α).mpr ⟨hακ, fun ξ A hξA => ?_⟩, hβα⟩
      have hξδ := (hH.bound_l hξA).1
      have hξα := (hκ.isCardinal.1.mem hακ).transitive δ hδα ξ hξδ
      exact hαcl ξ A hξα ((readH' ξ A).mpr ⟨hκ.isCardinal.1.transitive α hακ ξ hξα,
        (.inl ⟨hξδ, hξA⟩)⟩)
  · refine ⟨κ, oc_self_club_l hκ.isLimitOrdinal, fun α => ⟨fun hα => ⟨hα, fun ξ A hξA =>
      False.elim (hne ⟨ξ, (hH.bound_l hξA).1⟩)⟩, And.left⟩⟩

end

end YesMetaZFC.SetTheory.Ideal
