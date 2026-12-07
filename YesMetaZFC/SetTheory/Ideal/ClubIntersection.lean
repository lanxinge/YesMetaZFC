import YesMetaZFC.SetTheory.Card.Properties.Basic
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.Ideal.Club
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 纯 ZF 中正则基数上的闭无界集交

在任意内部正则不可数基数 κ 上证明：函数闭点集为 club、二元 club 交为 club、
对角交为 club，以及少于 κ 个 club 的交仍为 club。全程只消费模型 ZF 与内部迭代，
不使用任何选择公理。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem ordinal_max_mem_l (hE : Extensional M) {κ α β : M.Domain}
    (hκ : M.IsLimitOrdinal κ) (hα : M.mem α κ) (hβ : M.mem β κ) :
    ∃ γ, M.mem γ κ ∧ M.mem α γ ∧ M.mem β γ := by
  rcases hκ.1.wellOrder.linear.compare α hα β hβ with he | hαβ | hβα
  · obtain_dep ⟨γ, hγκ, hαγ⟩ := hκ.2.2 α hα
    exact ⟨γ, hγκ, hαγ, hE.eq_of_same_members α β he ▸ hαγ⟩
  · obtain_dep ⟨γ, hγκ, hβγ⟩ := hκ.2.2 β hβ
    exact ⟨γ, hγκ, (hκ.1.mem hγκ).transitive β hβγ α hαβ, hβγ⟩
  · obtain_dep ⟨γ, hγκ, hαγ⟩ := hκ.2.2 α hα
    exact ⟨γ, hγκ, hαγ, (hκ.1.mem hγκ).transitive α hαγ β hβα⟩

private theorem ordinal_max_le_l (hE : Extensional M) {α ξ β : M.Domain}
    (hα : M.IsOrdinal α) (hξ : M.mem ξ α) (hβ : M.mem β α) :
    ∃ γ, M.mem γ α ∧ (M.mem ξ γ ∨ ξ = γ) ∧ (M.mem β γ ∨ β = γ) := by
  rcases hα.wellOrder.linear.compare ξ hξ β hβ with he | hξβ | hβξ
  · exact ⟨β, hβ, Or.inr (hE.eq_of_same_members ξ β he), Or.inr rfl⟩
  · exact ⟨β, hβ, Or.inl hξβ, Or.inr rfl⟩
  · exact ⟨ξ, hξ, Or.inr rfl, Or.inl hβξ⟩

private theorem ordinal_succ_mem_limit_l {κ γ : M.Domain} (hKP : M.Models KP)
    (hκ : M.IsLimitOrdinal κ) (hγ : M.mem γ κ) :
    ∃ s, M.mem s κ ∧ ∀ x, M.mem x s ↔ M.mem x γ ∨ x = γ := by
  obtain_dep ⟨s, hs⟩ := KP.exists_insert hKP γ γ
  have hγOrd := hκ.1.mem hγ
  have hsOrd : M.IsOrdinal s := by
    refine KP.ordinal_of_transitive_l hKP (fun x hx y hy => (hs y).mpr (Or.inl ?_)) (fun x hx => ?_)
    · exact ((hs x).mp hx).elim (fun hxγ => hγOrd.transitive x hxγ y hy) (fun he => he ▸ hy)
    · exact ((hs x).mp hx).elim hγOrd.mem (fun he => he.symm ▸ hγOrd)
  obtain_dep ⟨γ', hγ', hγγ'⟩ := hκ.2.2 γ hγ
  have hsub : M.MemberSubset s γ' := fun x hx =>
    ((hs x).mp hx).elim (fun hxγ => (hκ.1.mem hγ').transitive γ hγγ' x hxγ) (fun he => he ▸ hγγ')
  exact ⟨s, ordinal_down_l hKP hsOrd hκ.1 hsub hγ', hs⟩

/-- 把 Kuratowski 编码函数图转写为当前有序对解释下的集合函数。 -/
theorem fn0_to_interp_l (hZF : M.Models ZF) {A B F : M.Domain} (hF : Fn0_d A B F) :
    ∃ G, M.IsSetFunctionFromTo I G A B ∧ ∀ a b, M.PairMember I a b G ↔ Rd_entry_d a b F := by
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let ρ : Env M 1 := (⟨Fin.elim0, fun _ => F⟩ : Env M 0).push F
  have hφ a b : φ.denote ρ a b ↔ Rd_entry_d a b F := by
    simp only [schema_eval, φ, rd_entry0_sat_l hZF.1, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Definitional.Term.eval_newest]
    rfl
  obtain_dep ⟨G, hG, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := A) (target := B)
    (fun a ha => (hF.2.1 a ha).imp fun b hb => (hφ a b).mpr hb.2)
    (fun a ha b c hb hc => hF.2.2 a ha b (hF.bound_l ((hφ a b).mp hb)).2 c
      (hF.bound_l ((hφ a c).mp hc)).2 ((hφ a b).mp hb) ((hφ a c).mp hc))
    (fun a b _ h => (hF.bound_l ((hφ a b).mp h)).2)
  exact ⟨G, hG, fun a b => (read a b).trans ⟨fun ⟨_, h⟩ => (hφ a b).mp h,
    fun h => ⟨(hF.bound_l h).1, (hφ a b).mpr h⟩⟩⟩

/-- 在纯 ZF 中用序数极小元确定性收集 κ 中的存在见证为 Kuratowski 函数图。 -/
theorem zf_least_in_ordinal_l (hZF : M.Models ZF) {k : Nat}
    (φ : BinarySchema k) (ρ : Env M k) {X κ : M.Domain} (hκ : M.IsOrdinal κ)
    (ht : ∀ x, M.mem x X → ∃ y, M.mem y κ ∧ φ.denote ρ x y) :
    ∃ G, Fn0_d X κ G ∧ ∀ x y, Rd_entry_d x y G → M.mem x X ∧ M.mem y κ ∧ φ.denote ρ x y := by
  have hKP := ZF.modelsKP hZF
  let J := kp_pair_l hKP
  let ψ : BinarySchema (k + 1) := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] .conj (.mem .newest (.bound 2)) (.conj
      (binary_pred_m φ (fun i => .bound ⟨i.val + 3, by omega⟩) (.bound 1) .newest)
      (Formula.forallMem .newest (.neg
        (binary_pred_m φ (fun i => .bound ⟨i.val + 4, by omega⟩) (.bound 2) .newest)))) }
  have hψ x y : ψ.denote (ρ.push κ) x y ↔
      M.mem y κ ∧ φ.denote ρ x y ∧ ∀ z, M.mem z y → ¬ φ.denote ρ x z := by
    have env₁ : (⟨fun i : Fin k => (Term.bound ⟨i.val + 3, by omega⟩ : Term (k + 3)).eval
        ((ρ.push κ).push x |>.push y), (((ρ.push κ).push x).push y).free⟩ : Env M k) = ρ := by
      cases ρ; rfl
    have env₂ (z : M.Domain) :
        (⟨fun i : Fin k => (Term.bound ⟨i.val + 4, by omega⟩ : Term (k + 4)).eval
          ((((ρ.push κ).push x).push y).push z), ((((ρ.push κ).push x).push y).push z).free⟩ : Env M k) = ρ := by
      cases ρ; rfl
    simp only [schema_eval, ψ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_neg_iff, binary_pred_sat_l,
      Definitional.Term.eval_newest, Term.eval_bound_two_push, Term.eval_bound_one_push, env₁, env₂]
    rfl
  obtain_dep ⟨G, hG, read⟩ := ZF.exists_setFunctionFromTo_of_denote hZF J ψ (ρ.push κ) (source := X) (target := κ)
    (fun x hx => by
      let χ : UnarySchema (k + 1) := {
        code := closedₛ[binary_pred_closed_l φ (fun i => .bound ⟨i.val + 2, by omega⟩)
          (.bound 1) .newest (fun _ => rfl) rfl rfl] binary_pred_m φ (fun i => .bound ⟨i.val + 2, by omega⟩) (.bound 1) .newest }
      obtain_dep ⟨S, hS⟩ := ZF.separation_exists_d hZF χ (ρ.push x) κ
      have hs y : M.mem y S ↔ M.mem y κ ∧ φ.denote ρ x y := by
        have env₀ : (⟨fun i : Fin k => (Term.bound ⟨i.val + 2, by omega⟩ : Term (k + 2)).eval
            ((ρ.push x).push y), ((ρ.push x).push y).free⟩ : Env M k) = ρ := by
          cases ρ; rfl
        refine (hS y).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, χ, binary_pred_sat_l, Definitional.Term.eval_newest, Term.eval_bound_one_push, env₀]
        rfl
      obtain_dep ⟨y, hyκ, hy⟩ := ht x hx
      obtain_dep ⟨y₀, hy₀, hmin⟩ := hκ.wellOrder.least S (fun z hz => ((hs z).mp hz).1)
        ⟨y, (hs y).mpr ⟨hyκ, hy⟩⟩
      exact ⟨y₀, (hψ x y₀).mpr ⟨((hs y₀).mp hy₀).1, ((hs y₀).mp hy₀).2, fun z hzy hfz =>
        let hy₀κ := ((hs y₀).mp hy₀).1
        (hmin z ((hs z).mpr ⟨hκ.transitive y₀ hy₀κ z hzy, hfz⟩)).elim
          (fun he => KP.mem_irrefl_d hKP _ (hZF.1.eq_of_same_members y₀ z he ▸ hzy))
          (fun hyz => KP.mem_irrefl_d hKP _ ((hκ.mem hy₀κ).transitive z hzy y₀ hyz))⟩⟩)
    (fun x _ y₁ y₂ h₁ h₂ => by
      obtain_dep ⟨hy₁, hφ₁, hm₁⟩ := (hψ x y₁).mp h₁
      obtain_dep ⟨hy₂, hφ₂, hm₂⟩ := (hψ x y₂).mp h₂
      rcases hκ.wellOrder.linear.compare y₁ hy₁ y₂ hy₂ with he | h₁₂ | h₂₁
      · exact hZF.1.eq_of_same_members y₁ y₂ he
      · exact (hm₂ y₁ h₁₂ hφ₁).elim
      · exact (hm₁ y₂ h₂₁ hφ₂).elim)
    (fun x y _ h => ((hψ x y).mp h).1)
  exact ⟨G, fn0_of_function_l hKP hG, fun x y hxy =>
    let ⟨hx, hy⟩ := (read x y).mp hxy
    let ⟨hyκ, hφ, _⟩ := (hψ x y).mp hy
    ⟨hx, hyκ, hφ⟩⟩

private theorem oc_fn_bound_l (hZF : M.Models ZF) {κ F γ : M.Domain}
    (hκ : M.IsRegularCardinal I κ) (hF : Fn0_d κ κ F) (hγ : M.mem γ κ) :
    ∃ δ, M.mem δ κ ∧ M.mem γ δ ∧
      ∀ ξ η, (M.mem ξ γ ∨ ξ = γ) → Rd_entry_d ξ η F → M.mem η δ := by
  have hKP := ZF.modelsKP hZF
  obtain_dep ⟨G, hG, readG⟩ := fn0_to_interp_l I hZF hF
  obtain_dep ⟨s, hsκ, hs⟩ := ordinal_succ_mem_limit_l hKP hκ.isLimitOrdinal hγ
  obtain_dep ⟨R, hR⟩ := ZF.exists_restriction hZF I G s
  have hRs : M.IsSetFunctionFromTo I R s κ := by
    refine ⟨⟨hR.1, fun a b c hab hac => hG.1.2 a b c ((hR.2 a b).mp hab).2 ((hR.2 a c).mp hac).2⟩,
      fun a => ⟨fun ha => ?_, fun ⟨b, hb⟩ => ((hR.2 a b).mp hb).1⟩, fun a ha => ?_⟩
    · have haκ := ((hs a).mp ha).elim (fun h => hκ.isCardinal.1.transitive γ hγ a h) (fun he => he ▸ hγ)
      obtain_dep ⟨b, _, hab⟩ := hG.2.2 a haκ
      exact ⟨b, (hR.2 a b).mpr ⟨ha, hab⟩⟩
    · have haκ := ((hs a).mp ha).elim (fun h => hκ.isCardinal.1.transitive γ hγ a h) (fun he => he ▸ hγ)
      obtain_dep ⟨b, hb, hab⟩ := hG.2.2 a haκ
      exact ⟨b, hb, (hR.2 a b).mpr ⟨ha, hab⟩⟩
  obtain_dep ⟨ran, hran⟩ := ZF.exists_range_of_setFunction hZF I hRs.1 hRs.2.1
  obtain_dep ⟨b, hbκ, hb⟩ := (hκ.range_bounded_of_domain_mem hZF I hsκ hRs hran).exists_bound
  obtain_dep ⟨δ, hδκ, hγδ, hbδ⟩ := ordinal_max_mem_l hZF.1 hκ.isLimitOrdinal hγ hbκ
  refine ⟨δ, hδκ, hγδ, fun ξ η hξ hξη => ?_⟩
  have hηran : M.mem η ran := (hran η).mpr ⟨ξ, (hR.2 ξ η).mpr ⟨(hs ξ).mpr hξ, (readG ξ η).mpr hξη⟩⟩
  rcases hb η hηran with rfl | hηb
  · exact hbδ
  · exact (hκ.isCardinal.1.mem hδκ).transitive b hbδ η hηb

private set_predicate oc_step_cond_native_d / oc_step_cond_m (F γ δ) in M satisfies oc_step_cond_native_sat_l :=
  ⟪γ ∈ δ ∧ ∀ x3, x3 ∈ γ ∨ Formula.satisfies_extensionalEq_iff_eq(x3, γ) → ∀ x4, rd_entry0_sat_l(x3, x4, F) →
    x4 ∈ δ⟫

private theorem oc_step_cond_sat_l (hE : Extensional M) {d} (ρ : Env M d) (F γ δ : Term d) :
    Formula.satisfies ρ (oc_step_cond_m F γ δ) ↔
      M.mem (γ.eval ρ) (δ.eval ρ) ∧
        ∀ ξ η, (M.mem ξ (γ.eval ρ) ∨ ξ = γ.eval ρ) → Rd_entry_d ξ η (F.eval ρ) → M.mem η (δ.eval ρ) := by
  simp only [oc_step_cond_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_disj_iff,
    Formula.satisfies_extensionalEq_iff_eq hE, rd_entry0_sat_l hE,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact and_congr Iff.rfl ⟨fun h ξ η hξ => h ξ hξ η, fun h ξ hξ η => h ξ η hξ⟩

/-- 纯 ZF 中 κ→κ 函数的非零极限闭点构成闭无界集。 -/
theorem oc_fn_club_l (hZF : M.Models ZF) {ω κ F : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal I κ) (hF : Fn0_d κ κ F) :
    ∃ C, Oc_club_d κ C ∧ ∀ α, M.mem α C ↔
      M.mem α κ ∧ M.IsLimitOrdinal α ∧ ∀ ξ η, M.mem ξ α → Rd_entry_d ξ η F → M.mem η α := by
  have hKP := ZF.modelsKP hZF
  let φC : UnarySchema 1 := {
    code := closedₛ .conj (KP.limit0_m .newest) (Formula.forallMem .newest
      (.forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem .newest (.bound 2))))) }
  let ρC : Env M 1 := (⟨Fin.elim0, fun _ => F⟩ : Env M 0).push F
  obtain_dep ⟨C, hC⟩ := ZF.separation_exists_d hZF φC ρC κ
  have spec α : M.mem α C ↔ M.mem α κ ∧ M.IsLimitOrdinal α ∧
      ∀ ξ η, M.mem ξ α → Rd_entry_d ξ η F → M.mem η α := by
    refine (hC α).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φC, Formula.satisfies_conj_iff, KP.limit0_sat_l hKP, Formula.satisfies_forallMem_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, rd_entry0_sat_l hZF.1,
      Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push]
    exact and_congr Iff.rfl ⟨fun h ξ η hξ => h ξ hξ η, fun h ξ hξ η => h ξ η hξ⟩
  let φS : BinarySchema 1 := { code := closedₛ oc_step_cond_m (.bound 2) (.bound 1) .newest }
  have hφS γ δ : φS.denote ρC γ δ ↔
      M.mem γ δ ∧ ∀ ξ η, (M.mem ξ γ ∨ ξ = γ) → Rd_entry_d ξ η F → M.mem η δ := by
    simp only [schema_eval, φS, oc_step_cond_sat_l hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push]
    rfl
  obtain_dep ⟨G₀, hG₀, readG₀⟩ := zf_least_in_ordinal_l hZF φS ρC hκ.isCardinal.1
    (fun γ hγ => oc_fn_bound_l I hZF hκ hF hγ |>.imp fun δ hδ => ⟨hδ.1, (hφS γ δ).mpr hδ.2⟩)
  obtain_dep ⟨G, hG, readG⟩ := fn0_to_interp_l I hZF hG₀
  refine ⟨C, ⟨⟨fun α hα => ((spec α).mp hα).1, fun α hακ hacc => ?_⟩, fun β hβ => ?_⟩, spec⟩
  · refine (spec α).mpr ⟨hακ, hacc.limit_l (hκ.isCardinal.1.mem hακ), fun ξ η hξ hξη => ?_⟩
    obtain_dep ⟨γ, hγα, hξγ, hγC⟩ := hacc.2 ξ hξ
    exact (hκ.isCardinal.1.mem hακ).transitive γ hγα η (((spec γ).mp hγC).2.2 ξ η hξγ hξη)
  · obtain_dep ⟨β₀, hβ₀κ, hββ₀⟩ := hκ.isLimitOrdinal.2.2 β hβ
    obtain_dep ⟨g, hg, hg₀, hgs⟩ := ZFC.iterate_l I hZF hω hG hβ₀κ
    obtain_dep ⟨ran, hran⟩ := ZF.exists_range_of_setFunction hZF I hg.1 hg.2.1
    obtain ⟨α, hα⟩ := KP.exists_union hKP ran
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
    have hαOrd : M.IsOrdinal α :=
      Structure.IsOrdinal.of_transitive_subset (hκ.isCardinal.1.mem hbκ) hαb hαTrans
    have hακ : M.mem α κ := ordinal_down_l hKP hαOrd hκ.isCardinal.1 hαb hbκ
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

/-- 纯 ZF 中正则不可数基数上两个 club 的交仍为 club。 -/
theorem oc_inter_club_l (hZF : M.Models ZF) {ω κ C₀ C₁ : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal I κ)
    (hC₀ : Oc_club_d κ C₀) (hC₁ : Oc_club_d κ C₁) :
    ∃ C, Oc_club_d κ C ∧ ∀ α, M.mem α C ↔ M.mem α C₀ ∧ M.mem α C₁ := by
  obtain_dep ⟨C, hC⟩ := KP.intersection_exists_d (ZF.modelsKP hZF) C₀ C₁
  let φ : BinarySchema 2 := {
    code := closedₛ .conj (.mem .newest (.bound 2)) (Formula.existsMem (.bound 3)
      (.conj (.mem (.bound 2) .newest) (.mem .newest (.bound 1)))) }
  let ρ : Env M 2 := ((⟨Fin.elim0, fun _ => C₀⟩ : Env M 0).push C₀).push C₁
  have hφ β α : φ.denote ρ β α ↔ M.mem α C₁ ∧ ∃ γ, M.mem γ C₀ ∧ M.mem β γ ∧ M.mem γ α := by
    simp only [schema_eval, φ, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_existsMem_iff, Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_two_push, Term.eval_bound_three_push]
    rfl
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

private set_predicate oc_diag_cond_native_d / oc_diag_cond_m (H γ δ) in M satisfies oc_diag_cond_native_sat_l :=
  ⟪γ ∈ δ ∧ ∀ x3, x3 ∈ γ ∨ Formula.satisfies_extensionalEq_iff_eq(x3, γ) → ∀ x4, rd_entry0_sat_l(x3, x4, H) →
    ∃ x5, x5 ∈ x4 ∧ γ ∈ x5 ∧ x5 ∈ δ⟫

private theorem oc_diag_cond_sat_l (hE : Extensional M) {d} (ρ : Env M d) (H γ δ : Term d) :
    Formula.satisfies ρ (oc_diag_cond_m H γ δ) ↔ M.mem (γ.eval ρ) (δ.eval ρ) ∧
      ∀ ξ A, (M.mem ξ (γ.eval ρ) ∨ ξ = γ.eval ρ) → Rd_entry_d ξ A (H.eval ρ) →
        ∃ η, M.mem η A ∧ M.mem (γ.eval ρ) η ∧ M.mem η (δ.eval ρ) := by
  simp only [oc_diag_cond_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_disj_iff,
    Formula.satisfies_extensionalEq_iff_eq hE, rd_entry0_sat_l hE, Formula.satisfies_exists_iff,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  exact and_congr Iff.rfl ⟨fun h ξ A hξ => h ξ hξ A, fun h ξ hξ A => h ξ A hξ⟩

/-- 纯 ZF 中正则不可数基数上 κ 列 club 的对角交仍为 club。 -/
theorem oc_diagonal_club_l (hZF : M.Models ZF) {ω κ P H : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal I κ)
    (hH : Fn0_d κ P H) (hC : ∀ ξ A, Rd_entry_d ξ A H → Oc_club_d κ A) :
    ∃ D, Oc_club_d κ D ∧ ∀ α, M.mem α D ↔
      M.mem α κ ∧ ∀ ξ A, M.mem ξ α → Rd_entry_d ξ A H → M.mem α A := by
  have hKP := ZF.modelsKP hZF
  let φD : UnarySchema 1 := {
    code := closedₛ Formula.forallMem .newest (.forallE
      (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest))) }
  let ρH : Env M 1 := (⟨Fin.elim0, fun _ => H⟩ : Env M 0).push H
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φD ρH κ
  have spec α : M.mem α D ↔ M.mem α κ ∧ ∀ ξ A, M.mem ξ α → Rd_entry_d ξ A H → M.mem α A := by
    refine (hD α).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φD, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push]
    exact ⟨fun h ξ A hξ => h ξ hξ A, fun h ξ hξ A => h ξ A hξ⟩
  let φS : BinarySchema 1 := { code := closedₛ oc_diag_cond_m (.bound 2) (.bound 1) .newest }
  have hφS γ δ : φS.denote ρH γ δ ↔ M.mem γ δ ∧
      ∀ ξ A, (M.mem ξ γ ∨ ξ = γ) → Rd_entry_d ξ A H →
        ∃ η, M.mem η A ∧ M.mem γ η ∧ M.mem η δ := by
    simp only [schema_eval, φS, oc_diag_cond_sat_l hZF.1, Definitional.Term.eval_newest,
      Term.eval_bound_one_push, Term.eval_bound_two_push]
    rfl
  obtain_dep ⟨F, hF, readF⟩ := zf_least_in_ordinal_l hZF φS ρH hκ.isCardinal.1 (fun γ hγ => by
    obtain_dep ⟨s, hsκ, hs⟩ := ordinal_succ_mem_limit_l hKP hκ.isLimitOrdinal hγ
    let ψ : BinarySchema 2 := {
      code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
        (.conj (.mem (.bound 1) .newest) (.mem (.bound 3) (.bound 1)))) }
    let ρψ : Env M 2 := ρH.push γ
    have hψ ξ η : ψ.denote ρψ ξ η ↔ ∃ A, Rd_entry_d ξ A H ∧ M.mem η A ∧ M.mem γ η := by
      simp only [schema_eval, ψ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push]
      rfl
    obtain_dep ⟨g₀, hg₀, readg₀⟩ := zf_least_in_ordinal_l hZF ψ ρψ hκ.isCardinal.1 (fun ξ hξ => by
      have hξκ := ((hs ξ).mp hξ).elim (fun h => hκ.isCardinal.1.transitive γ hγ ξ h) (fun he => he ▸ hγ)
      obtain_dep ⟨A, _, hξA⟩ := hH.2.1 ξ hξκ
      obtain_dep ⟨η, hηA, hγη⟩ := (hC ξ A hξA).2 γ hγ
      exact ⟨η, (hC ξ A hξA).1.1 η hηA, (hψ ξ η).mpr ⟨A, hξA, hηA, hγη⟩⟩)
    obtain_dep ⟨g, hg, readg⟩ := fn0_to_interp_l I hZF hg₀
    obtain_dep ⟨ran, hran⟩ := ZF.exists_range_of_setFunction hZF I hg.1 hg.2.1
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
theorem oc_small_inter_club_l (hZF : M.Models ZF) {ω κ δ P H : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ) (hκ : M.IsRegularCardinal I κ)
    (hδ : M.mem δ κ) (hH : Fn0_d δ P H) (hC : ∀ ξ A, Rd_entry_d ξ A H → Oc_club_d κ A) :
    ∃ C, Oc_club_d κ C ∧ ∀ α, M.mem α C ↔
      M.mem α κ ∧ ∀ ξ A, Rd_entry_d ξ A H → M.mem α A := by
  classical
  have hKP := ZF.modelsKP hZF
  by_cases hne : ∃ ξ₀, M.mem ξ₀ δ
  · let φC : UnarySchema 2 := {
      code := closedₛ Formula.forallMem (.bound 2) (.forallE
        (.imp (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest))) }
    let ρC : Env M 2 := ((⟨Fin.elim0, fun _ => H⟩ : Env M 0).push δ).push H
    obtain_dep ⟨C, hC'⟩ := ZF.separation_exists_d hZF φC ρC κ
    have spec α : M.mem α C ↔ M.mem α κ ∧ ∀ ξ A, Rd_entry_d ξ A H → M.mem α A := by
      refine (hC' α).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φC, Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
        Formula.satisfies_imp_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff,
        Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push]
      exact ⟨fun h ξ A hξA => h ξ (hH.bound_l hξA).1 A hξA, fun h ξ _ A hξA => h ξ A hξA⟩
    obtain_dep ⟨P', hP'⟩ := KP.exists_insert hKP P κ
    let φH' : BinarySchema 3 := {
      code := closedₛ .disj (.conj (.mem (.bound 1) (.bound 4)) (rd_entry0_m (.bound 1) .newest (.bound 3)))
        (.conj (.neg (.mem (.bound 1) (.bound 4))) (Formula.extensionalEq .newest (.bound 2))) }
    let ρH' : Env M 3 := (((⟨Fin.elim0, fun _ => H⟩ : Env M 0).push δ).push H).push κ
    have hφH' ξ A : φH'.denote ρH' ξ A ↔
        (M.mem ξ δ ∧ Rd_entry_d ξ A H) ∨ (¬ M.mem ξ δ ∧ A = κ) := by
      simp only [schema_eval, φH', Formula.satisfies_disj_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_neg_iff,
        Formula.satisfies_extensionalEq_iff_eq hZF.1, Definitional.Term.eval_newest,
        Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
        Term.eval_bound_four_push]
      rfl
    let J := kp_pair_l hKP
    obtain_dep ⟨H', hH', readH'⟩ := ZF.exists_setFunctionFromTo_of_denote hZF J φH' ρH' (source := κ) (target := P')
      (fun ξ _ => by
        by_cases hξ : M.mem ξ δ
        · obtain_dep ⟨A, _, hξA⟩ := hH.2.1 ξ hξ
          exact ⟨A, (hφH' ξ A).mpr (.inl ⟨hξ, hξA⟩)⟩
        · exact ⟨κ, (hφH' ξ κ).mpr (.inr ⟨hξ, rfl⟩)⟩)
      (fun ξ _ A₁ A₂ h₁ h₂ => by
        rcases (hφH' ξ A₁).mp h₁ with h₁ | h₁ <;> rcases (hφH' ξ A₂).mp h₂ with h₂ | h₂
        · exact hH.2.2 ξ h₁.1 A₁ (hH.bound_l h₁.2).2 A₂ (hH.bound_l h₂.2).2 h₁.2 h₂.2
        · exact (h₂.1 h₁.1).elim
        · exact (h₁.1 h₂.1).elim
        · exact h₁.2.trans h₂.2.symm)
      (fun ξ A _ h => by
        rcases (hφH' ξ A).mp h with h | h
        · exact (hP' A).mpr (Or.inl (hH.bound_l h.2).2)
        · exact (hP' A).mpr (Or.inr h.2))
    have hH'Fn := fn0_of_function_l hKP hH'
    obtain_dep ⟨D, hD, specD⟩ := oc_diagonal_club_l I hZF hω hωκ hκ hH'Fn (fun ξ A hξA => by
      rcases (hφH' ξ A).mp ((readH' ξ A).mp hξA).2 with ⟨_, hξ⟩ | ⟨_, rfl⟩
      · exact hC ξ A hξ
      · exact oc_self_club_l hκ.isLimitOrdinal)
    obtain_dep ⟨T, hT, specT⟩ := oc_tail_club_l hKP hκ.isLimitOrdinal hδ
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
        (hφH' ξ A).mpr (.inl ⟨hξδ, hξA⟩)⟩)
  · refine ⟨κ, oc_self_club_l hκ.isLimitOrdinal, fun α => ⟨fun hα => ⟨hα, fun ξ A hξA =>
      False.elim (hne ⟨ξ, (hH.bound_l hξA).1⟩)⟩, And.left⟩⟩

end YesMetaZFC.SetTheory.Ideal
