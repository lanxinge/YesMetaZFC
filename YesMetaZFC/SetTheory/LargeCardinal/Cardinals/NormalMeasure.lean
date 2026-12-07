import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.SourceProjection

/-! # 临界点种子产生的实际正规测度

回归函数在种子 κ 处的像值严格小于 κ，因而被原嵌入固定。将这个值的
纤维送回源，得到同一个派生测度中的常值集。这里不把任意可测见证视作正规测度。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 正规性以实际函数图及其精确常值纤维表述。 -/
noncomputable def Nm_normal_d (κ U : M.Domain) : Prop := ∀ A f,
  M.mem A U → Fn0_d κ κ f →
  (∀ x y, M.mem x A → Rd_entry_d x y f → M.mem y x) →
  ∃ β B, M.mem β κ ∧ M.mem B U ∧
    ∀ x, M.mem x B ↔ M.mem x A ∧ Rd_entry_d x β f

/-- 同一超滤的非主性、完备性及正规性。 -/
structure Nm_measure_d (κ U : M.Domain) : Prop where
  ultra : FilterZF.Maximal_d (ℳ := M) κ U
  nonprincipal : Ed_nonprincipal_d U
  complete : Ed_complete_d κ κ U
  normal : Nm_normal_d κ U

set_predicate Nm_normal_native_d / nm_normal_m (κ U) in M satisfies nm_normal_read_l :=
  ⟪∀ A ∈ U, ∀ f, Fn0_d(κ, κ, f) →
    (∀ x ∈ A, ∀ y, esp_entry(x, y, f) → y ∈ x) →
    (∃ b ∈ κ, ∃ B ∈ U, ∀ x, x ∈ B ↔ x ∈ A ∧ esp_entry(x, b, f))⟫

theorem nm_normal_sat_l (hE : Extensional M) {d} (σ : Env M d) (κ U : Term d) :
    Formula.satisfies σ (nm_normal_m κ U) ↔ Nm_normal_d (κ.eval σ) (U.eval σ) := by
  simp (disch := assumption) only [nm_normal_read_l, Nm_normal_native_d, Nm_normal_d]
  exact ⟨fun h A f hA hf reg => by
    obtain_dep ⟨b,hb,B,hB,read⟩ := h A hA f hf (fun x hx y xy => reg x y hx xy)
    exact ⟨b,B,hb,hB,read⟩,fun h A hA f hf reg => by
    obtain_dep ⟨b,B,hb,hB,read⟩ := h A f hA hf (fun x y hx xy => reg x hx y xy)
    exact ⟨b,hb,B,hB,read⟩⟩

set_predicate Nm_measure_native_d / nm_measure_m (κ U) in M satisfies nm_measure_read_l :=
  ⟪FilterZF.maximal_sat_d(κ, U) ∧ Ed_nonprincipal_d(U) ∧ Ed_complete_d(κ, κ, U) ∧ nm_normal_sat_l(κ, U)⟫

theorem nm_measure_sat_l (hE : Extensional M) {d} (σ : Env M d) (κ U : Term d) :
    Formula.satisfies σ (nm_measure_m κ U) ↔ Nm_measure_d (κ.eval σ) (U.eval σ) := by
  rw [nm_measure_read_l hE]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.ultra,h.nonprincipal,h.complete,h.normal⟩⟩

/-- 临界点派生测度的每个回归函数都有一个实际的测度一常值纤维。 -/
theorem ed_critical_normal_l (hZF : M.Models ZF) {ω δ X C Y E j κ k U : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d I δ X) (hδ : M.IsLimitOrdinal δ)
    (h : Spred_emb_d I ω X C Y E j) (hY : M.TransitiveSet Y)
    (hc : Wd_crit_d I X j κ k) (hU : Ed_filter_d I j κ κ U) : Nm_normal_d κ U := by
  have hX := v_transitive_l I hV
  have hj : M.IsSetFunctionFromTo I j X Y := by
    obtain_dep ⟨_, _, _, _, _, _, hj⟩ := h
    exact hj.1.1
  intro A f hAU hf regressive
  obtain_dep ⟨hAκ, A', hjA, hκA⟩ := (hU A).mp hAU
  -- 同一个种子属于 j(A)，故可以在种子 κ 处求 j(f) 的值。
  have hκk : M.mem κ k := (ed_subset_l I hZF hω h hX hY hjA hc.image).mp hAκ κ hκA
  have hfX : M.mem f X := v_relation_mem_l I hV hδ hc.source (fun p hp => hf.1 p hp)
  obtain_dep ⟨f', _, hjf⟩ := hj.2.2 f hfX
  have hf' := (spred_function_l I hZF hω h hX hY hc.image hc.image hjf).mp hf
  obtain_dep ⟨β, hβk, hκβ⟩ := hf'.2.1 κ hκk
  let φ : Formula 1 3 := Formula.forallMem (.bound 2)
    (Formula.forallMem (.bound 2)
      (.imp (rd_entry0_m (.bound 1) .newest (.bound 2)) (.mem .newest (.bound 1))))
  have tr := spred_delta_l I hZF hω h hX hY φ
    (by simp -implicitDefEqProofs [φ, Definitional.Formula.FreeClosed])
    (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.mem _ _))))
    ⟨Fin.cases f (Fin.cases κ (fun _ => A)), fun _ => κ⟩
    ⟨Fin.cases f' (Fin.cases k (fun _ => A')), fun _ => κ⟩
    (Fin.cases hjf (Fin.cases hc.image (fun _ => hjA)))
  simp only [φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
    rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff] at tr
  -- 回归性给 β=j(f)(κ)<κ；临界点以下的 β 因而被 j 固定。
  have hβκ : M.mem β κ := tr.mp (fun x hx y _ hxy => regressive x y hx hxy) κ hκA β hβk hκβ
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF κ
  have hPX := hX P (v_power_mem_l I hV hδ hc.source hP)
  let ψ : Delta0UnarySchema 3 := {
    code := closedₛ .conj (.mem .newest (.bound 3)) (rd_entry0_m .newest (.bound 1) (.bound 2))
    delta0 := deltaₛ .conj (.mem _ _) (rd_entry0_delta_l ..) }
  -- 分离实际纤维 A∩f⁻¹{β}，并用种子在像纤维中的成员关系证明它仍属于原 U。
  obtain_dep ⟨B, _, spec, large⟩ := ed_separate_delta_l I hZF hω h hX hY hP hPX hc.image hκk hU ψ
    ⟨Fin.cases β (Fin.cases f (fun _ => A)), fun _ => κ⟩
    ⟨Fin.cases β (Fin.cases f' (fun _ => A')), fun _ => κ⟩
    (Fin.cases (hc.fixed β hβκ) (Fin.cases hjf (fun _ => hjA)))
  simp only [ψ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
    rd_entry0_sat_l hZF.1] at spec large
  exact ⟨β, B, hβκ, large.mpr ⟨hκA, hκβ⟩,
    fun x => (spec x).trans ⟨And.right, fun hx => ⟨hAκ x hx.1, hx⟩⟩⟩

/-- 同一个临界点种子同时给出非主、极大、κ 完备与正规性。 -/
theorem ed_critical_normal_measure_l (hZF : M.Models ZF) {ω δ X C Y E j κ k P : M.Domain}
    (hω : M.IsOmega ω) (hV : V_d I δ X) (hδ : M.IsLimitOrdinal δ)
    (h : Spred_emb_d I ω X C Y E j) (hY : M.TransitiveSet Y)
    (hc : Wd_crit_d I X j κ k) (hκk : M.mem κ k) (hP : M.IsPowerSetOf P κ) :
    ∃ U, Ed_filter_d I j κ κ U ∧ FilterZF.Maximal_d (ℳ := M) κ U ∧
      Ed_nonprincipal_d U ∧ Ed_complete_d κ κ U ∧ Nm_normal_d κ U := by
  obtain_dep ⟨U, hU, hu, hn⟩ := ed_critical_measure_l I hZF hω h (v_transitive_l I hV) hY hc hκk hP
    (v_power_mem_l I hV hδ hc.source hP)
  exact_pack ⟨U, hU, hu, hn, ed_complete_l I hZF hω h hY hV hδ hc hc.image hκk hU,
    ed_critical_normal_l I hZF hω hV hδ h hY hc hU⟩

/-- 武丁性提供任意指定界以上的实际正规非主完备测度，所有性质属于同一个 U。 -/
theorem wd_normal_ultrafilter_l (hZF : M.Models ZF) {δ α : M.Domain}
    (hd : Woodin_d I δ) (hα : M.mem α δ) :
    ∃ ω κ U, M.IsOmega ω ∧ M.mem ω κ ∧ M.mem α κ ∧ M.mem κ δ ∧
      M.IsCardinal I κ ∧ FilterZF.Maximal_d (ℳ := M) κ U ∧ Ed_nonprincipal_d U ∧
      Ed_complete_d κ κ U ∧ Nm_normal_d κ U := by
  obtain_dep ⟨ω, X, hω, _, hr, _, hV, hd⟩ := hd
  obtain_dep ⟨F, hF⟩ := hr.2.1
  have hl := hF.1
  obtain_dep ⟨β, hβ, hαβ⟩ := hl.2.2 α hα
  obtain_dep ⟨ν, hν, hβν⟩ := hl.2.2 β hβ
  have hβX : M.MemberSubset β X := fun x hx => ZF.v_ordinal_subset_l I hZF hV x (hl.1.transitive β hβ x hx)
  obtain_dep ⟨κ, hκδ, hk⟩ := hd β hβX
  obtain_dep ⟨N, B, j, W, k, hN, _, _, hW, _, hj, hc, hνk, trace⟩ := hk ν hν
  have hn : ¬ M.mem κ β := by
    intro hκβ
    have hkB := (spred_predicate_l I hZF hω hj hc.image).mp hκβ
    have hβB := spred_transitive_l I hZF hω hj hN (hl.1.mem hβ).transitive k hkB β
      (hc.ordinal_image.transitive ν hνk β hβν)
    exact KP.mem_irrefl_d (ZF.modelsKP hZF) β ((trace β (ZF.v_ordinal_mem_l I hZF hW hβν)).mpr hβB)
  have hακ : M.mem α κ := by
    rcases Structure.IsOrdinal.trichotomy hZF.1 (hl.1.mem hα) hc.ordinal
        (KP.difference_exists_d (ZF.modelsKP hZF)) (KP.intersection_exists_d (ZF.modelsKP hZF) α κ) with he | he | he
    · exact (hn ((hZF.1.eq_of_same_members α κ he) ▸ hαβ)).elim
    · exact he
    · exact (hn ((hl.1.mem hβ).transitive α hαβ κ he)).elim
  have hκk : M.mem κ k := by
    have hs : M.MemberSubset κ k := fun x hx =>
      (ed_member_l I hZF hω hj (v_transitive_l I hV) hN (hc.fixed x hx) hc.image).mp hx
    exact Structure.IsOrdinal.mem_of_properSubset hZF.1 hc.ordinal hc.ordinal_image
      ⟨hs, fun he => hc.moved (hZF.1.eq_of_same_members κ k he)⟩
      (KP.difference_exists_d (ZF.modelsKP hZF) κ k)
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF κ
  obtain_dep ⟨U, hU, hu, hp, complete, normal⟩ :=
    ed_critical_normal_measure_l I hZF hω hV hl hj hN hc hκk hP
  exact_pack ⟨ω, κ, U, hω, ed_critical_omega_l I hZF hω hj (v_transitive_l I hV) hN hc,
    hακ, hκδ, ed_cardinal_l I hZF hc.ordinal hu hp complete, hu, hp, complete, normal⟩

end YesMetaZFC.SetTheory.LargeCardinal
