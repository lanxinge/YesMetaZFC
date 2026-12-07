import YesMetaZFC.Model.Forcing.Proper.Generic.Hull
import YesMetaZFC.Model.Forcing.Proper.Elementary.Membership
import YesMetaZFC.Model.Forcing.Maximum.WitnessPool
import YesMetaZFC.Model.Forcing.Truth.OrderCongruence
import YesMetaZFC.Model.Forcing.Proper.Master.Basic
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.SetTheory.LevyReflection

section _merged_0_Witness
/-! # 主条件下的实际存在见证提升

先在地模型中构造加权见证池 A 及判定其非空纤维的稠密集 D。若内部初等 N
含这两个实际集合，接受 N 主条件的泛型就从 N 中取得见证名称。这里仅用 ZF，
不要求 N 传递，不调用选择公理，也不假定已有 N[G] 的初等性。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

/-- 见证池及判定集的具体方程，由下方的原 ZF 构造直接提供实例。 -/
structure Ng_witness_d {n} (φ : UnarySchema n) (ρ : Env M n) (A D : M.Domain) : Prop where
  name : Name_d M B A
  sound : ∀ s p, Entry_d M s p A → Forces_d M B R z φ.code.erase (ρ.push s) p
  cover : ∀ p, M.mem p B → ∀ s, Name_d M B s → Forces_d M B R z φ.code.erase (ρ.push s) p →
    ∃ t, Entry_d M t p A
  decide : ∀ p, M.mem p D ↔ M.mem p B ∧ p ≠ z ∧
    ((∃ s, Entry_d M s p A) ∨ Neg_d M B R z (fun q => ∃ s, Entry_d M s q A) p)

/-- 对任意原存在公式及名称参数实际构造两件提升数据；构造时尚未指定泛型或 N。 -/
theorem ng_witness_data_l (hZF : M.Models ZF) {n} (φ : UnarySchema n) (ρ : Env M n) :
    ∃ A D, Ng_witness_d (B := B) (R := R) (z := z) φ ρ A D := by
  obtain_dep ⟨A, hA, hs, hc⟩ := witness_pool_l hZF φ ρ
  let η : Env M 1 := ⟨fun _ => A, fun _ => A⟩
  let ψ : UnarySchema 1 := { code := closedₛ .existsE (entry_m .newest (.bound 1) (.bound 2)) }
  have hψ p : ψ.denote η p ↔ ∃ s, Entry_d M s p A := by
    simp only [schema_eval, ψ, Formula.satisfies_exists_iff, entry_sat_l M hZF.1]
    rfl
  obtain_dep ⟨k, χ, δ, hχ⟩ := defined_decide_l M hZF.1 ⟨1, ψ, η, hψ⟩ B R z
  let θ : UnarySchema (k+1) := {
    code := closedₛ .conj (.neg (Formula.extensionalEq .newest (.bound 1)))
      (pred_m χ (fun i => .bound ⟨i.val+2, by omega⟩) .newest) }
  obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF θ (δ.push z) B
  refine_pack ⟨A, D, hA, hs, hc, fun p => (hD p).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, θ, Formula.satisfies_conj_iff, Formula.satisfies_neg_iff,
    Formula.satisfies_extensionalEq_iff_eq hZF.1, pred_sat_l M]
  exact and_congr Iff.rfl (hχ p)

theorem Ng_witness_d.dense_l (O : Cond_order_d M B R z) {n φ ρ A D}
    (h : @Ng_witness_d M B R z n φ ρ A D) : Dense_set_d M B R z D := by
  classical
  refine ⟨fun p hp => ⟨((h.decide p).mp hp).1, ((h.decide p).mp hp).2.1⟩, fun p hp hz => ?_⟩
  by_cases he : ∃ q, Below_d M B R z q p ∧ ∃ s, Entry_d M s q A
  · obtain_dep ⟨q, hq, hs⟩ := he
    exact ⟨q, hq, (h.decide q).mpr ⟨hq.1, hq.2.1, Or.inl hs⟩⟩
  · exact ⟨p, below_refl_l O hp hz, (h.decide p).mpr
      ⟨hp, hz, Or.inr (fun q hq hs => he ⟨q, hq, hs⟩)⟩⟩

/-- 泛型接受主条件时，实际见证名称来自 N；正文仍在整个泛型扩张中成立。 -/
theorem Ng_witness_d.generic_l (O : Cond_order_d M B R z) (hZF : M.Models ZF)
    {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {ω c d X T N S A D q}
    (hω : M.IsOmega ω) (hS : Ssub_d I c d X T N S) (hN : Selem_d I ω c d)
    (hT : ∀ x y, M.PairMember I x y T ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hX : M.TransitiveSet X) (hA : M.mem A N) (hD : M.mem D N) (hm : Mstr_d M B R z N q)
    {n φ ρ} (h : @Ng_witness_d M B R z n φ ρ A D) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) (hq : U q)
    (η : Env (extension_l M hZF B R z U) n) (hρ : Env_val_d hZF ρ η)
    (he : ∃ x, φ.denote η x) : ∃ y, Ng_mem_d M B R z U N y ∧ φ.denote η y := by
  obtain_dep ⟨p, hpN, hpD, hpU⟩ := mstr_generic_l hZF hU hq hm hD (h.dense_l O)
  have active : ∃ s, Entry_d M s p A := by
    rcases ((h.decide p).mp hpD).2.2 with hs | hn
    · exact hs
    · obtain_dep ⟨x, hx⟩ := he
      obtain_dep ⟨t, ht, htx⟩ := value_name_l (M := M) (B := B) (R := R) (z := z) (U := U) x
      have hρt := env_val_push_l hZF hρ htx
      obtain_dep ⟨r, hr, hφ⟩ := (forcing_truth_l O hZF hU φ.code.erase φ.code.closed
        (ρ.push t) (η.push x) hρt).mpr ((UnarySchema.denote_iff φ η x).mp hx)
      obtain_dep ⟨v, hv, hvp, hvr⟩ := hU.directed p r hpU hr
      have hv' := hU.proper v hv
      have hφv := (forces_regular_l O hZF φ.code.erase (ρ.push t) (fun t => qval_name_l (hρt t))).1
        r v (hU.proper r hr).1 ⟨hv'.1, hv'.2, hvr⟩ hφ
      exact (hn v ⟨hv'.1, hv'.2, hvp⟩ (h.cover v hv'.1 t ht hφv)).elim
  obtain_dep ⟨s, hsN, hsp⟩ := selem_entry_witness_l I hT hX hZF hω hS hN hA hpN active
  obtain_dep ⟨y, hy⟩ := name_value_l (R := R) (z := z) (U := U) (name_entry_l M h.name hsp).1
  exact ⟨y, ⟨s, hsN, hy⟩, (UnarySchema.denote_iff φ η y).mpr
    ((forcing_truth_l O hZF hU φ.code.erase φ.code.closed
      (ρ.push s) (η.push y) (env_val_push_l hZF hρ hy)).mp ⟨p, hpU, h.sound s p hsp⟩)⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Witness

section _merged_1_WitnessSyntax
/-! # 泛型见证池的实际反射公式

名称参数保留为可变的 bound 槽位。完整的池、覆盖和判定方程共同组成一条原
公式，供通用 Lévy 反射使用，而不对 N 另加未实现的闭包合同。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} in
set_predicate Ng_decide_formula_d / ng_decide_m (B R z A D) in M satisfies ng_decide_formula_l :=
  ⟪∀ x, x ∈ D ↔ x ∈ B ∧ ¬ x = z ∧ ((∃ y, entry_sat_l(y, x, A)) ∨ (∀ y, below_sat_l(B, R, z, y, x) →
    ¬ (∃ u, entry_sat_l(u, y, A))))⟫

section
variable {M : YesMetaZFC.SetTheory.Structure} {n : Nat} (φ : UnarySchema n)

set_predicate ng_witness_native_d / ng_witness_m (e:assign[n] B R z A D) in M satisfies ng_witness_shape_l :=
  ⟪name_sat_l(B, A) ∧ (∀ x p, entry_sat_l(x, p, A) → force_at_sat_l[φ.code.erase] (consₛ(x, e), B, R, z, p)) ∧
    (∀ p x, p ∈ B → name_sat_l(B, x) → force_at_sat_l[φ.code.erase] (consₛ(x, e), B, R, z, p) → ∃ u, entry_sat_l(u, p, A)) ∧
    Ng_decide_formula_d(B, R, z, A, D)⟫

end

@[simp] theorem ng_witness_closed_l {n d} (φ : UnarySchema n) (e : Fin n → Term d) (B R z A D : Term d)
    (he : ∀ i, (e i).freeSupport = []) (hB : B.freeSupport = []) (hR : R.freeSupport = [])
    (hz : z.freeSupport = []) (hA : A.freeSupport = []) (hD : D.freeSupport = []) :
    (ng_witness_m φ e B R z A D).FreeClosed := by
  have hs (t : Term (d+2)) (ht : t.freeSupport = []) :
      ∀ i, (Fin.cases t (fun i => (e i).weaken.weaken) i : Term (d+2)).freeSupport = [] :=
    Fin.cases ht (fun i => by simpa using he i)
  simp -implicitDefEqProofs [ng_witness_m, Definitional.Formula.FreeClosed, φ.code.closed, *]

theorem ng_witness_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n d}
    (φ : UnarySchema n) (ρ : Env M d) (e : Fin n → Term d) (B R z A D : Term d) :
    Formula.satisfies ρ (ng_witness_m φ e B R z A D) ↔
      Ng_witness_d (B := B.eval ρ) (R := R.eval ρ) (z := z.eval ρ) φ
        ⟨fun i => (e i).eval ρ, ρ.free⟩ (A.eval ρ) (D.eval ρ) := by
  simp only [ng_witness_m, ng_decide_m, Formula.satisfies_conj_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_iff_iff, Formula.satisfies_disj_iff,
    Formula.satisfies_exists_iff, Formula.satisfies_neg_iff, Formula.satisfies_mem_iff,
    Formula.satisfies_extensionalEq_iff_eq hE, name_sat_l M hE, entry_sat_l M hE,
    below_sat_l M hE, force_at_sat_l, Surface.sp_cons, args_cons_l, Definitional.Term.eval_weaken]
  change (_ ∧ _ ∧ _ ∧ _) ↔ _
  exact ⟨fun h => ⟨h.1, h.2.1, fun p hp s hs hf => h.2.2.1 p s hp hs hf, h.2.2.2⟩,
    fun h => ⟨h.name, h.sound, fun p s hp => h.cover p hp s, h.decide⟩⟩

noncomputable def ng_data_m {n} (φ : UnarySchema n) : Formula 1 (n+5) :=
  ng_witness_m φ (fun i => .bound ⟨i.val+5, by omega⟩) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest

@[simp] theorem ng_data_closed_l {n} (φ : UnarySchema n) : (ng_data_m φ).FreeClosed :=
  ng_witness_closed_l _ _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl rfl

noncomputable def ng_exists_m {n} (φ : UnarySchema n) : Formula 1 (n+3) := .existsE (.existsE (ng_data_m φ))

@[simp] theorem ng_exists_closed_l {n} (φ : UnarySchema n) : (ng_exists_m φ).FreeClosed := by
  simp only [ng_exists_m, Definitional.Formula.FreeClosed, ng_data_closed_l]

theorem ng_data_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n} (φ : UnarySchema n)
    (ρ : Env M n) (B R z A D : M.Domain) :
    Formula.satisfies (((((ρ.push B).push R).push z).push A).push D) (ng_data_m φ) ↔
      Ng_witness_d (B := B) (R := R) (z := z) φ ρ A D := by
  have he : (⟨fun i => (Term.bound ⟨i.val+5, by omega⟩ : Term (n+5)).eval
      (((((ρ.push B).push R).push z).push A).push D), ρ.free⟩ : Env M n) = ρ := by cases ρ; rfl
  exact (ng_witness_sat_l hE φ _ _ _ _ _ _ _).trans (he ▸ Iff.rfl)

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_WitnessSyntax

section _merged_2_WitnessReflection
/-! # 由有限反射统一取得 N 中的见证池

只反射“完整池方程”和其存在式两条固定原公式；它们的参数槽位全部开放。
因此同一个内部初等 N 对任意来自 N 的名称参数均含实际见证池及判定集。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

theorem ng_witness_reflect_l (hZF : M.Models ZF) {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω c d X T N S} (hω : M.IsOmega ω) (hS : Ssub_d I c d X T N S) (hN : Selem_d I ω c d)
    (hT : ∀ x y, M.PairMember I x y T ↔ M.mem x X ∧ M.mem y X ∧ M.mem x y)
    (hX : M.TransitiveSet X) (hB : M.mem B N) (hR : M.mem R N) (hz : M.mem z N)
    {n} (φ : UnarySchema n) (hData : Lr_reflect_d (ng_data_m φ) X) (hExists : Lr_reflect_d (ng_exists_m φ) X)
    (ρ : Env M n) (hρ : ∀ i, M.mem (ρ.bound i) N) :
    ∃ A D, M.mem A N ∧ M.mem D N ∧ Ng_witness_d (B := B) (R := R) (z := z) φ ρ A D := by
  let L := smdl_structure_l I (R := T) hS.source.2.1
  let K := smdl_structure_l I (R := S) hS.target.2.1
  let δ := ((ρ.push B).push R).push z
  have hd : ∀ i, M.mem (δ.bound i) N := Fin.cases hz (Fin.cases hR (Fin.cases hB hρ))
  let θ : Env L (n+3) := ⟨fun i => ⟨δ.bound i, hS.subset _ (hd i)⟩, fun _ => ⟨B, hS.subset _ hB⟩⟩
  let η : Env K (n+3) := ⟨fun i => ⟨δ.bound i, hd i⟩, fun _ => ⟨B, hB⟩⟩
  let χ : UnarySchema (n+4) := { code := closedₛ ng_data_m φ }
  let ψ : UnarySchema (n+3) := ⟨.existsE χ.code⟩
  obtain_dep ⟨A, D, ha⟩ := ng_witness_data_l (B := B) (R := R) (z := z) hZF φ ρ
  have hex : Formula.satisfies δ (ng_exists_m φ) :=
    (Formula.satisfies_exists_iff δ _).mpr ⟨A,
      (Formula.satisfies_exists_iff (δ.push A) (ng_data_m φ)).mpr ⟨D, (ng_data_sat_l hZF.1 φ ρ B R z A D).mpr ha⟩⟩
  have hl := (lr_model_l I hS.source hT hX (ng_exists_m φ) (ng_exists_closed_l φ) hExists δ θ (fun _ => rfl)).mp hex
  have hex' : ∃ a, ψ.denote θ a := by
    obtain_dep ⟨a, ha⟩ := (Formula.satisfies_exists_iff θ _).mp hl
    refine ⟨a, (UnarySchema.denote_iff ψ θ a).mpr ?_⟩
    simpa only [ψ, χ, schema_read, Definitional.ClosedFormula.erase] using ha
  obtain_dep ⟨a, ha⟩ := selem_witness_l I hZF hω hS hN ψ θ η (fun _ => rfl) hex'
  let a' : L.Domain := ⟨a.val, hS.subset a.val a.property⟩
  obtain_dep ⟨b, hb⟩ := selem_witness_l I hZF hω hS hN χ (θ.push a') (η.push a)
    (Fin.cases rfl (fun _ => rfl)) ha
  let b' : L.Domain := ⟨b.val, hS.subset b.val b.property⟩
  have hbody := (lr_model_l I hS.source hT hX (ng_data_m φ) (ng_data_closed_l φ) hData
    ((δ.push a.val).push b.val) ((θ.push a').push b') (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))).mpr
      ((UnarySchema.read_open _ _ (θ.push a') b').mp hb)
  exact ⟨a.val, b.val, a.property, b.property, (ng_data_sat_l hZF.1 φ ρ B R z a.val b.val).mp hbody⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_WitnessReflection
