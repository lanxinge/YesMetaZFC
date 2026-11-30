import YesMetaZFC.Model.Forcing.Ground.SmallMeasureBase
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 同一小强迫扩张中的超滤基 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {B R z b κ U : M.Domain} {G : M.Domain → Prop}
variable {hZFC : M.Models ZFC}
local notation "Z" => ZFC.models_zf_l hZFC
local notation "E" => extension_l M Z B R z G

section
variable {M : YesMetaZFC.SetTheory.Structure}

private set_predicate sm_basis_native_d / sm_basis_m (U X) in M satisfies sm_basis_shape_l :=
  ⟪∃ A ∈ U, A ⊆ X⟫

end

private set_predicate Sm_large_d / sm_large_m (b t U p) in M :=
  ⟪∃ A ∈ U, ∀ a ∈ A, sm_hit_sat_l(b, t, p, a)⟫


variable (hZFC) in
/-- 小强迫扩张中的每个子集或其补集，都包含一个原测度一集。 -/
theorem sm_ultra_l (O : Cond_order_d M B R z) (gen : Generic_d M B R z G) (hb : G b)
    {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {D μ k} (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k B μ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d κ D U) :
    ∃ V, (∀ X, (E).mem X V ↔ (E).MemberSubset X (e D) ∧
      ∃ A, M.mem A U ∧ (E).MemberSubset (e A) X) ∧
      FilterZF.Maximal_d (ℳ := E) (e D) V := by
  classical
  have ZE := preserves_zf_l O Z gen
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain ⟨P,power⟩ := ZF.exists_powerSet ZE (e D)
  let ψ : UnarySchema 1 := { code := closedₛ sm_basis_m (.bound 1) .newest }
  let σ : Env E 1 := ⟨fun _ => e U,fun _ => e U⟩
  obtain ⟨V,sep⟩ := ZF.separation_exists_d ZE ψ σ P
  have basis X : (E).mem X V ↔ (E).MemberSubset X (e D) ∧
      ∃ A, M.mem A U ∧ (E).MemberSubset (e A) X := by
    have sat : ψ.denote σ X ↔ ∃ A, (E).mem A (e U) ∧ (E).MemberSubset A X := by
      simp only [ψ,sm_basis_m,schema_eval,Formula.satisfies_existsMem_iff,
        Formula.satisfies_subset_iff,Definitional.Term.eval_weaken]
      rfl
    exact (sep X).trans (and_congr (power X) (sat.trans
      ⟨fun ⟨A,hA,s⟩ => by
        obtain ⟨C,hC,rfl⟩ := (ef U A).mp hA
        exact ⟨C,hC,s⟩,
        fun ⟨A,hA,s⟩ => ⟨e A,(image_member_l e ei ef).mpr hA,s⟩⟩))
  have filter : FilterZF.IsFilter_d (ℳ := E) (e D) V := by
    refine ⟨fun X hX => ((basis X).mp hX).1,
      (basis _).mpr ⟨fun _ h => h,D,ultra.1.2.1,fun _ h => h⟩,?_,?_⟩
    · intro X Y hX xy yκ
      obtain ⟨_,A,hA,ax⟩ := (basis X).mp hX
      exact (basis Y).mpr ⟨yκ,A,hA,fun x hx => xy x (ax x hx)⟩
    · intro X Y hX hY
      obtain ⟨_,A,hA,ax⟩ := (basis X).mp hX
      obtain ⟨_,C,hC,cy⟩ := (basis Y).mp hY
      obtain ⟨D,hD,da,dc⟩ := ultra.1.2.2.2 A C hA hC
      exact ⟨e D,(basis _).mpr ⟨(image_subset_iff_l e ei ef).mpr (ultra.1.1 D hD),
        D,hD,fun _ h => h⟩,
        fun x hx => ax x ((image_subset_iff_l e ei ef).mpr da x hx),
        fun x hx => cy x ((image_subset_iff_l e ei ef).mpr dc x hx)⟩
  have proper : FilterZF.Proper_d (ℳ := E) V := by
    intro X hX
    obtain ⟨_,A,hA,sub⟩ := (basis X).mp hX
    obtain ⟨a,ha⟩ := ultra.2.1 A hA
    exact ⟨e a,sub _ ((image_member_l e ei ef).mpr ha)⟩
  refine ⟨V,basis,FilterZF.maximal_of_decides_d (ZF.modelsKP ZE) filter proper ?_⟩
  · intro X Y sub comp
    obtain ⟨t,trace⟩ := sm_trace_l O gen hb ei ec sub
    let L p := ∃ A, M.mem A U ∧ ∀ a, M.mem a A → Sm_hit_d b t p a
    by_cases h : ∃ p, G p ∧ L p
    · obtain ⟨p,hp,A,hA,hit⟩ := h
      refine Or.inl ((basis X).mpr ⟨sub,A,hA,?_⟩)
      intro y hy
      obtain ⟨a,ha,rfl⟩ := (ef A y).mp hy
      exact (trace a).mpr ⟨p,hp,hit a ha⟩
    · let ρ : Env M 3 := ⟨fun i => [b,t,U].get i,fun _ => b⟩
      let φ : BinarySchema 3 := {
        code := closedₛ .disj (sm_large_m (.bound 2) (.bound 3) (.bound 4) (.bound 1))
          (Formula.forallMem .newest (.neg (sm_hit_m (.bound 3) (.bound 4) (.bound 2) .newest))) }
      have read p A : φ.denote ρ p A ↔ L p ∨ (∀ a, M.mem a A → ¬ Sm_hit_d b t p a) := by
        simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_forallMem_iff,
          Formula.satisfies_neg_iff, sm_large_sat_l Z.1,sm_hit_sat_l Z.1,L]
        rfl
      obtain ⟨Q,qpower⟩ := ZF.exists_powerSet Z D
      obtain ⟨F,hF,law⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := B) (Y := U) (by
        intro p _
        let θ : UnarySchema 3 := { code := closedₛ sm_hit_m (.bound 1) (.bound 2) (.bound 3) .newest }
        let τ : Env M 3 := ⟨fun i => [b,t,p].get i,fun _ => b⟩
        obtain ⟨A,hA⟩ := ZF.separation_exists_d Z θ τ D
        have spec a : M.mem a A ↔ M.mem a D ∧ Sm_hit_d b t p a :=
          (hA a).trans (and_congr_right fun _ => readₛ sm_hit_sat_l Z.1 ..)
        obtain ⟨C,hC⟩ := KP.difference_exists_d K A D
        rcases FilterZF.maximal_decides_d K qpower ultra (fun a ha => ((spec a).mp ha).1) hC
          with aU | cU
        · exact ⟨D,ultra.1.2.1,(read p D).mpr (Or.inl ⟨A,aU,fun a ha => ((spec a).mp ha).2⟩)⟩
        · exact ⟨C,cU,(read p C).mpr (Or.inr fun a ha hit =>
            ((hC a).mp ha).2 ((spec a).mpr ⟨((hC a).mp ha).1,hit⟩))⟩)
      obtain ⟨C,hC,sect⟩ := sm_inter_l Z ultra.1.2.1 complete hμ size hF
      refine Or.inr ((basis Y).mpr ⟨fun x hx => ((comp x).mp hx).1,C,hC,?_⟩)
      intro y hy
      obtain ⟨a,ha,rfl⟩ := (ef C y).mp hy
      refine (comp _).mpr ⟨(image_member_l e ei ef).mpr (ultra.1.1 C hC a ha),fun ax => ?_⟩
      obtain ⟨p,hp,pHit⟩ := (trace a).mp ax
      have pB := (gen.proper p hp).1
      obtain ⟨A,_,pA⟩ := hF.2.2 p pB
      rcases (read p A).mp (law p A pA) with lg | avoids
      · exact h ⟨p,hp,lg⟩
      · exact avoids a (sect p pB A pA a ha) pHit

end YesMetaZFC.Model.Forcing.Internal
