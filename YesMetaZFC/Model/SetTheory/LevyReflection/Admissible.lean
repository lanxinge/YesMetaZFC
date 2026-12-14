import YesMetaZFC.Model.SetTheory.LevyReflection.SmallModel

/-! # 从外部有界分离和收集构造传递可容许集合
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

/-- 把背景中的封闭性译为集合模型中的 KP 和成员归纳。 -/
theoremₛ rt_model_admissible_l (Z : M.Models ZF) {ω H} (hw : M.IsOmega ω)
    (tr : M.TransitiveSet H) (wh : M.mem ω H) (ne : Nonempty {x // M.mem x H})
    (pairing : ∀ {x y}, M.mem x H → M.mem y H → ∃ z, M.mem z H ∧ ∀ v, M.mem v z ↔ v = x ∨ v = y)
    (unions : ∀ {x}, M.mem x H → ∃ z, M.mem z H ∧ ∀ v, M.mem v z ↔ ∃ u, M.mem u x ∧ M.mem v u)
    (sep : ∀ {x}, M.mem x H → ∀ {n} (φ : Delta0UnarySchema n) (ρ : Env M n),
      (∀ i, M.mem (ρ.bound i) H) → ∃ y, M.mem y H ∧ ∀ v, M.mem v y ↔ M.mem v x ∧ φ.denote ρ v)
    (collect : ∀ {x}, M.mem x H → ∀ {n} (φ : Delta0BinarySchema n) (ρ : Env M n),
      (∀ i, M.mem (ρ.bound i) H) → (∀ v, M.mem v x → ∃ w, M.mem w H ∧ φ.denote ρ v w) →
        ∃ y, M.mem y H ∧ ∀ v, M.mem v x → ∃ w, M.mem w y ∧ φ.denote ρ v w) :
    (rt_model_l H ne).Models KPi := by
  let k := ZF.modelsKP Z
  let N := rt_model_l H ne
  let e : N.Domain → M.Domain := Subtype.val
  have ext := rt_model_ext_l Z.1 tr ne
  have same (x y : N.Domain) : (∀ z, N.mem z x ↔ N.mem z y) ↔ x.val = y.val :=
    ⟨fun q => congrArg e (ext.eq_of_same_members x y q), fun q =>
      (show x = y from Subtype.ext q) ▸ fun _ => Iff.rfl⟩
  have delta {n} {φ : Formula 1 n} (d : φ.IsDelta0) (ρ : Env N n) :=
    delta0_image_l (M := N) (N := M) e (fun _ _ q => Subtype.ext q) (rt_model_full_l tr ne) d ρ
  apply rt_model_kpi_l Z tr ne
  refine ⟨ext, fun s hs => ?_⟩
  rw [Structure.satisfiesSentence_iff]
  intro f
  cases hs with
  | extensionality =>
    simp only [Axioms.extensionality, Sentence.ofFormula, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq ext]
    exact ext.eq_of_same_members
  | emptySet =>
    obtain_dep ⟨o, zero, ow⟩ := hw.1.1
    exact (Axioms.satisfies_emptySet_iff f).mpr ⟨⟨o, tr ω wh o ow⟩, fun x => zero x.val⟩
  | pairing =>
    apply (Axioms.satisfies_pairing_iff f).mpr
    intro x y
    obtain_dep ⟨z, zh, pair⟩ := pairing x.property y.property
    exact ⟨⟨z, zh⟩, fun v => (pair v.val).trans (or_congr (same v x).symm (same v y).symm)⟩
  | union =>
    apply (Axioms.satisfies_union_iff f).mpr
    intro x
    obtain_dep ⟨U, uh, un⟩ := unions x.property
    refine ⟨⟨U, uh⟩, fun y => (un y.val).trans ⟨?_, ?_⟩⟩
    · rintro ⟨z, zx, yz⟩
      exact ⟨⟨z, tr x.val x.property z zx⟩, zx, yz⟩
    · rintro ⟨z, zx, yz⟩
      exact ⟨z.val, zx, yz⟩
  | foundation =>
    apply (Axioms.foundation_sat_iff_d f).mpr
    rintro x ⟨z, zx⟩
    obtain_dep ⟨y, yx, min⟩ := KP.mem_minimal_exists_d k (set := x.val) ⟨z.val, zx⟩
    exact ⟨⟨y, tr x.val x.property y yx⟩, yx, fun v hv => min v.val hv⟩
  | infinity =>
    apply (Axioms.satisfies_infinity_iff f).mpr
    refine ⟨⟨ω, wh⟩, ?_, fun x hx => ?_⟩
    · obtain_dep ⟨o, zero, ow⟩ := hw.1.1
      exact ⟨⟨o, tr ω wh o ow⟩, fun y => zero y.val, ow⟩
    · obtain_dep ⟨s, succ, sw⟩ := hw.1.2 x.val hx
      refine ⟨⟨s, tr ω wh s sw⟩, fun y => (succ y.val).trans (or_congr_right ?_), sw⟩
      exact ⟨fun q z => q z.val, fun q => (same y x).mp q ▸ fun _ => Iff.rfl⟩
  | separation φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ.toUnarySchema)).mpr
    intro v
    let ρ : Env N _ := ⟨v, f⟩
    apply (Axioms.Schema.separation_sat_iff_d ρ φ.toUnarySchema).mpr
    intro x
    obtain_dep ⟨Y, yh, cut⟩ := sep x.property φ (image_env_l (M := N) (N := M) e ρ)
      (fun i => (ρ.bound i).property)
    refine ⟨⟨Y, yh⟩, fun z => (cut z.val).trans (and_congr_right fun _ => ?_)⟩
    have abs := delta φ.delta0 (ρ.push z)
    rw [image_env_push_l (M := N) (N := M) e ρ z] at abs
    simpa only [UnarySchema.denote_iff] using abs.symm
  | collection φ =>
    apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.collectionCore φ.toBinarySchema)).mpr
    intro v
    let ρ : Env N _ := ⟨v, f⟩
    let η := image_env_l (M := N) (N := M) e ρ
    apply (Axioms.Schema.collection_sat_iff_d ρ φ.toBinarySchema).mpr
    intro x total
    have sat (y z : N.Domain) :
        φ.toBinarySchema.denote ρ y z ↔ φ.toBinarySchema.denote η y.val z.val := by
      have abs := delta φ.delta0 ((ρ.push y).push z)
      rw [image_env_push_l (M := N) (N := M) e (ρ.push y) z, image_env_push_l (M := N) (N := M) e ρ y] at abs
      simpa only [BinarySchema.denote_iff] using abs
    obtain_dep ⟨Y, yh, cover⟩ := collect x.property φ η (fun i => (ρ.bound i).property) (by
        intro y yx
        let u : N.Domain := ⟨y, tr x.val x.property y yx⟩
        obtain_dep ⟨z, hz⟩ := total u yx
        exact ⟨z.val, z.property, (sat u z).mp hz⟩)
    refine ⟨⟨Y, yh⟩, fun y yx => ?_⟩
    obtain_dep ⟨z, zy, val⟩ := cover y.val yx
    exact ⟨⟨z, tr Y yh z zy⟩, zy, (sat y ⟨z, tr Y yh z zy⟩).mpr val⟩

end YesMetaZFC.SetTheory
