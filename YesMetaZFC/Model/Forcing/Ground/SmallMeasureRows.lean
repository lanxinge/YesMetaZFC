import YesMetaZFC.Model.Forcing.Ground.SmallMeasureBase
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_SmallMeasure
/-! # 同一小强迫扩张中的超滤基 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {B R z b κ U : M.Domain} {G : M.Domain → Prop}
variable {hZFC : M.Models ZFC}
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "E" => extension_l M Z B R z G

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
  obtain_dep ⟨P,power⟩ := ZF.exists_powerSet ZE (e D)
  let ψ : UnarySchema 1 := { code := closedₛ sm_basis_m (.bound 1) .newest }
  let σ : Env E 1 := ⟨fun _ => e U,fun _ => e U⟩
  obtain_dep ⟨V,sep⟩ := ZF.separation_exists_d ZE ψ σ P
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
      obtain_dep ⟨_,A,hA,ax⟩ := (basis X).mp hX
      exact (basis Y).mpr ⟨yκ,A,hA,fun x hx => xy x (ax x hx)⟩
    · intro X Y hX hY
      obtain_dep ⟨_,A,hA,ax⟩ := (basis X).mp hX
      obtain_dep ⟨_,C,hC,cy⟩ := (basis Y).mp hY
      obtain_dep ⟨D,hD,da,dc⟩ := ultra.1.2.2.2 A C hA hC
      exact ⟨e D,(basis _).mpr ⟨(image_subset_iff_l e ei ef).mpr (ultra.1.1 D hD),
        D,hD,fun _ h => h⟩,
        fun x hx => ax x ((image_subset_iff_l e ei ef).mpr da x hx),
        fun x hx => cy x ((image_subset_iff_l e ei ef).mpr dc x hx)⟩
  have proper : FilterZF.Proper_d (ℳ := E) V := by
    intro X hX
    obtain_dep ⟨_,A,hA,sub⟩ := (basis X).mp hX
    obtain_dep ⟨a,ha⟩ := ultra.2.1 A hA
    exact ⟨e a,sub _ ((image_member_l e ei ef).mpr ha)⟩
  refine ⟨V,basis,FilterZF.maximal_of_decides_d (ZF.modelsKP ZE) filter proper ?_⟩
  · intro X Y sub comp
    obtain_dep ⟨t,trace⟩ := sm_trace_l O gen hb ei ec sub
    let L p := ∃ A, M.mem A U ∧ ∀ a, M.mem a A → Sm_hit_d b t p a
    by_cases h : ∃ p, G p ∧ L p
    · obtain_dep ⟨p,hp,A,hA,hit⟩ := h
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
      obtain_dep ⟨Q,qpower⟩ := ZF.exists_powerSet Z D
      obtain_dep ⟨F,hF,law⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := B) (Y := U) (by
        intro p _
        let θ : UnarySchema 3 := { code := closedₛ sm_hit_m (.bound 1) (.bound 2) (.bound 3) .newest }
        let τ : Env M 3 := ⟨fun i => [b,t,p].get i,fun _ => b⟩
        obtain_dep ⟨A,hA⟩ := ZF.separation_exists_d Z θ τ D
        have spec a : M.mem a A ↔ M.mem a D ∧ Sm_hit_d b t p a :=
          (hA a).trans (and_congr_right fun _ => readₛ sm_hit_sat_l Z.1 ..)
        obtain_dep ⟨C,hC⟩ := KP.difference_exists_d K A D
        rcases FilterZF.maximal_decides_d K qpower ultra (fun a ha => ((spec a).mp ha).1) hC
          with aU | cU
        · exact ⟨D,ultra.1.2.1,(read p D).mpr (Or.inl ⟨A,aU,fun a ha => ((spec a).mp ha).2⟩)⟩
        · exact ⟨C,cU,(read p C).mpr (Or.inr fun a ha hit =>
            ((hC a).mp ha).2 ((spec a).mpr ⟨((hC a).mp ha).1,hit⟩))⟩)
      obtain_dep ⟨C,hC,sect⟩ := sm_inter_l Z ultra.1.2.1 complete hμ size hF
      refine Or.inr ((basis Y).mpr ⟨fun x hx => ((comp x).mp hx).1,C,hC,?_⟩)
      intro y hy
      obtain ⟨a,ha,rfl⟩ := (ef C y).mp hy
      refine (comp _).mpr ⟨(image_member_l e ei ef).mpr (ultra.1.1 C hC a ha),fun ax => ?_⟩
      obtain_dep ⟨p,hp,pHit⟩ := (trace a).mp ax
      have pB := (gen.proper p hp).1
      obtain_dep ⟨A,_,pA⟩ := hF.2.2 p pB
      rcases (read p A).mp (law p A pA) with lg | avoids
      · exact h ⟨p,hp,lg⟩
      · exact avoids a (sect p pB A pA a ha) pHit

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_SmallMeasure

section _merged_1_SmallMeasureRows
/-! # 小强迫中新函数列的地面测度一界 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}} {B R z b κ U : M.Domain} {G : M.Domain → Prop}
variable {hZFC : M.Models ZFC}
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "E" => extension_l M Z B R z G

private set_predicate Sm_row_d / sm_row_m (b t p i A) in M :=
  ⟪∃ x, kpair0_sat_l(x, i, A) ∧ sm_hit_sat_l(b, t, p, x)⟫


private set_predicate Sm_func_d / sm_func_m (b t p l U) in M :=
  ⟪∀ i ∈ l, ∀ A ∈ U, ∀ C ∈ U, sm_row_sat_l(b, t, p, i, A) → sm_row_sat_l(b, t, p, i, C) →
    Formula.satisfies_extensionalEq_iff_eq(A, C)⟫


section
variable {M : YesMetaZFC.SetTheory.Structure} (diag : Bool)

private set_predicate sm_guard_native_d / sm_guard_m (i a) in M using diag satisfies sm_guard_shape_l :=
  ⟪if diag then i ∈ a else ⊤⟫

end

@[simp] private theorem sm_guard_closed_l (diag : Bool) {n} (i a : Term n)
    (hi : i.freeSupport = []) (ha : a.freeSupport = []) : (sm_guard_m diag i a).FreeClosed := by
  cases diag <;> simp [sm_guard_m,Definitional.Formula.FreeClosed,hi,ha]

section
variable {M : YesMetaZFC.SetTheory.Structure} (diag : Bool)

private set_predicate sm_bound_native_d / sm_bound_m (b t p l U C) in M using diag satisfies sm_bound_shape_l :=
  ⟪Sm_func_d(b, t, p, l, U) → (∀ a ∈ C, ∀ i ∈ l, sm_guard_shape_l(i, a) →
    ∀ A ∈ U, Sm_row_d(b, t, p, i, A) → a ∈ A)⟫

end

private theorem sm_bound_sat_l (h : Extensional M) (diag : Bool) {n} (ρ : Env M n)
    (b t p l U C : Term n) : Formula.satisfies ρ (sm_bound_m diag b t p l U C) ↔
      (Sm_func_d (b.eval ρ) (t.eval ρ) (p.eval ρ) (l.eval ρ) (U.eval ρ) →
        ∀ a, M.mem a (C.eval ρ) → ∀ i, M.mem i (l.eval ρ) →
          (diag = true → M.mem i a) → ∀ A, M.mem A (U.eval ρ) →
          Sm_row_d (b.eval ρ) (t.eval ρ) (p.eval ρ) i A → M.mem a A) := by
  cases diag <;>
    simp [sm_bound_m,sm_guard_m,Formula.satisfies_truth_iff,Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,
      sm_func_sat_l h,sm_row_sat_l h,Definitional.Term.eval_weaken]

private theorem sm_row_graph_l (hZF : M.Models ZF) {t p l D : M.Domain}
    (top : M.mem D U) (single : Sm_func_d b t p l U) :
    ∃ H, Fn0_d l U H ∧ ∀ i, M.mem i l → ∀ A, M.mem A U →
      Sm_row_d b t p i A → Rd_entry_d i A H := by
  classical
  let I := kp_pair_l (ZF.modelsKP hZF)
  let ρ : Env M 5 := ⟨fun i => [b,t,p,U,D].get i,fun _ => b⟩
  let φ : BinarySchema 5 := {
    code := closedₛ .disj
      (.conj (.mem .newest (.bound 5)) (sm_row_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest))
      (.conj (.neg (Formula.existsMem (.bound 5)
        (sm_row_m (.bound 3) (.bound 4) (.bound 5) (.bound 2) .newest)))
        (Formula.extensionalEq .newest (.bound 6))) }
  have read i A : φ.denote ρ i A ↔
      M.mem A U ∧ Sm_row_d b t p i A ∨ (¬ ∃ C, M.mem C U ∧ Sm_row_d b t p i C) ∧ A = D := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq hZF.1,
      Formula.satisfies_existsMem_iff,sm_row_sat_l hZF.1]
    rfl
  obtain_dep ⟨H,hH,graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := l) (target := U) (by
    intro i _
    by_cases h : ∃ A, M.mem A U ∧ Sm_row_d b t p i A
    · obtain_dep ⟨A,hA,row⟩ := h
      exact ⟨A,(read i A).mpr (Or.inl ⟨hA,row⟩)⟩
    · exact ⟨D,(read i D).mpr (Or.inr ⟨h,rfl⟩)⟩) (by
      intro i hi A A' h h'
      rcases (read i A).mp h with ⟨hA,row⟩ | ⟨no,rfl⟩ <;>
        rcases (read i A').mp h' with ⟨hA',row'⟩ | ⟨no',rfl⟩
      · exact single i hi A hA A' hA' row row'
      · exact (no' ⟨A,hA,row⟩).elim
      · exact (no ⟨A',hA',row'⟩).elim
      · rfl) (by
        intro i A _ h
        rcases (read i A).mp h with ⟨hA,_⟩ | ⟨_,rfl⟩
        · exact hA
        · exact top)
  have entry i hi A hA row : Rd_entry_d i A H :=
    (graph i A).mpr ⟨hi,(read i A).mpr (Or.inl ⟨hA,row⟩)⟩
  exact ⟨H,fn0_of_function_l (ZF.modelsKP hZF) hH,entry⟩

private theorem sm_envelope_l (O : Cond_order_d M B R z) (gen : Generic_d M B R z G) (hb : G b)
    {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {D μ k l} (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k B μ)
    (top : M.mem D U) (complete : Ed_complete_d κ D U)
    {V F : (E).Domain}
    (basis : ∀ X, (E).mem X V ↔ (E).MemberSubset X (e D) ∧
      ∃ A, M.mem A U ∧ (E).MemberSubset (e A) X)
    (fn : Fn0_d (e l) V F)
    (diag : Bool)
    (meet : ∀ H, Fn0_d l U H → ∃ C, M.mem C U ∧
      ∀ a, M.mem a C → ∀ i, M.mem i l → (diag = true → M.mem i a) →
        ∀ A, M.mem A U → Rd_entry_d i A H → M.mem a A) :
    ∃ C, M.mem C U ∧ ∀ a, M.mem a C → ∀ i, M.mem i l →
      (diag = true → M.mem i a) → ∀ X, (E).mem X V →
      Rd_entry_d (e i) X F → (E).mem (e a) X := by
  classical
  have CE := preserves_zfc_l O hZFC gen
  have ZE := ZFC.models_zf_l CE
  let I := kp_pair_l (ZF.modelsKP Z)
  let J := kp_pair_l (ZF.modelsKP ZE)
  let σ : Env E 2 := ⟨fun i => [V,F].get i,fun _ => V⟩
  let ψ : BinarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj
      (rd_entry0_m (.bound 2) .newest (.bound 4)) (Formula.subset (.bound 1) .newest)) }
  have read i A : ψ.denote σ i A ↔
      ∃ X, (E).mem X V ∧ Rd_entry_d i X F ∧ (E).MemberSubset A X := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_subset_iff,rd_entry0_sat_l ZE.1]
    rfl
  have fF := fn0_function_l (ZF.modelsKP ZE) fn
  obtain_dep ⟨L,hL,law⟩ := ZFC.uniformize_formula_l J CE ψ σ (X := e l) (Y := e U) (by
    intro i hi
    obtain_dep ⟨X,hX,ix⟩ := fF.2.2 i hi
    obtain_dep ⟨_,A,hA,ax⟩ := (basis X).mp hX
    exact ⟨e A,(image_member_l e ei ef).mpr hA,(read i (e A)).mpr ⟨X,hX,ix,ax⟩⟩)
  obtain_dep ⟨S,prod⟩ := ZF.exists_cartesianProduct Z I l U
  have prodE := image_product_l (hEN := ZE.1) (hPN := KP.exists_pair (ZF.modelsKP ZE)) e ei ef prod
  obtain ⟨t,trace⟩ := sm_trace_l O gen hb ei ec (D := S) (X := L) (by
    intro q hq
    obtain_dep ⟨i,A,pair⟩ := hL.1.1 q hq
    have entry : Rd_entry_d i A L := ⟨q,pair,hq⟩
    exact (prodE q).mpr ⟨i,hL.input_mem_of_pairMember entry,A,
      hL.output_mem_of_pairMember entry,pair⟩)
  have accept p (hp : G p) i A (r : Sm_row_d b t p i A) : Rd_entry_d (e i) (e A) L := by
    obtain_dep ⟨x,pair,hit⟩ := r
    exact ⟨e x,image_kpair_l e ef pair,(trace x).mpr ⟨p,hp,hit⟩⟩
  have single p (hp : G p) : Sm_func_d b t p l U :=
    fun i _ A _ A' _ row row' => ei (hL.1.2 (e i) (e A) (e A') (accept p hp i A row) (accept p hp i A' row'))
  let ρ : Env M 4 := ⟨fun i => [b,t,l,U].get i,fun _ => b⟩
  let φ : BinarySchema 4 := {
    code := closedₛ sm_bound_m diag (.bound 2) (.bound 3) (.bound 1) (.bound 4) (.bound 5) .newest }
  have spec p C : φ.denote ρ p C ↔
      (Sm_func_d b t p l U → ∀ a, M.mem a C → ∀ i, M.mem i l →
        (diag = true → M.mem i a) → ∀ A, M.mem A U → Sm_row_d b t p i A → M.mem a A) :=
    readₛ sm_bound_sat_l Z.1 diag ..
  obtain_dep ⟨J₀,fJ,rows⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := B) (Y := U) (by
    intro p _
    by_cases hp : Sm_func_d b t p l U
    · obtain_dep ⟨H,hH,entry⟩ := sm_row_graph_l Z top hp
      obtain_dep ⟨C,hC,bound⟩ := meet H hH
      exact ⟨C,hC,(spec p C).mpr (fun _ a ha i hi guard A hA row =>
        bound a ha i hi guard A hA (entry i hi A hA row))⟩
    · exact ⟨D,top,(spec p D).mpr (fun h => (hp h).elim)⟩)
  obtain_dep ⟨C,hC,inter⟩ := sm_inter_l Z top complete hμ size fJ
  refine ⟨C,hC,fun a ha i hi guard X _ ix => ?_⟩
  obtain_dep ⟨A,hAU,iA⟩ := hL.2.2 (e i) ((image_member_l e ei ef).mpr hi)
  obtain ⟨A,hA,rfl⟩ := (ef U A).mp hAU
  obtain_dep ⟨X',_,ix',sub⟩ := (read (e i) (e A)).mp (law _ _ iA)
  have eq := fF.1.2 (e i) X' X ix' ix
  obtain_dep ⟨x,pair,hx⟩ := iA
  obtain ⟨x₀,pair₀⟩ := I.total i A
  obtain rfl := kpair_unique_l E ZE.1 pair (image_kpair_l e ef pair₀)
  obtain_dep ⟨p,hp,hit⟩ := (trace x₀).mp hx
  have pB := (gen.proper p hp).1
  obtain_dep ⟨D,_,pD⟩ := fJ.2.2 p pB
  have aA := (spec p D).mp (rows p D pD) (single p hp) a (inter p pB D pD a ha) i hi guard A hA
    ⟨x₀,pair₀,hit⟩
  exact eq ▸ sub _ ((image_member_l e ei ef).mpr aA)

variable (hZFC) in
/-- 小强迫中任意载体上的 κ 完备超滤由原测度一集生成，且精确保留地面迹。 -/
theorem sm_complete_l (O : Cond_order_d M B R z) (gen : Generic_d M B R z G)
    (hb : G b) {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {D μ k} (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k B μ)
    (ultra : FilterZF.Maximal_d (ℳ := M) D U) (complete : Ed_complete_d κ D U) :
    ∃ V, FilterZF.Maximal_d (ℳ := E) (e D) V ∧ Ed_complete_d (e κ) (e D) V ∧
      (∀ X, (E).mem X V ↔ (E).MemberSubset X (e D) ∧ ∃ A, M.mem A U ∧ (E).MemberSubset (e A) X) ∧
      (∀ A, (E).mem (e A) V ↔ M.mem A U) := by
  have ZE := preserves_zf_l O Z gen
  obtain_dep ⟨V,basis,v⟩ := sm_ultra_l hZFC O gen hb ei ef ec hμ size ultra complete
  refine ⟨V,v,?_,basis,?_⟩
  · intro d hd F fn
    obtain ⟨l,hl,rfl⟩ := (ef κ d).mp hd
    obtain_dep ⟨C,hC,law⟩ := sm_envelope_l (hZFC := hZFC) O gen hb ei ef ec hμ size
      ultra.1.2.1 complete basis fn false (fun H f => by
        obtain_dep ⟨C,hC,law⟩ := complete l hl H f
        exact ⟨C,hC,fun a ha i hi _ A hA ia => ((law a).mp ha).2 i hi A hA ia⟩)
    let φ : UnarySchema 3 := { code := closedₛ ed_all_m (.bound 1) (.bound 2) (.bound 3) .newest }
    let σ : Env E 3 := ⟨fun i => [e l,V,F].get i,fun _ => V⟩
    obtain_dep ⟨D',hD⟩ := ZF.separation_exists_d ZE φ σ (e D)
    have read x : (E).mem x D' ↔ (E).mem x (e D) ∧ Ed_all_d (e l) V F x :=
      (hD x).trans (and_congr_right fun _ => readₛ ed_all_sat_l ZE.1 ..)
    refine ⟨D',(basis D').mpr ⟨fun x hx => ((read x).mp hx).1,C,hC,?_⟩,read⟩
    intro x hx
    obtain ⟨a,ha,rfl⟩ := (ef C x).mp hx
    refine (read _).mpr ⟨(image_member_l e ei ef).mpr (ultra.1.1 C hC a ha),?_⟩
    intro i hi X hX ix
    obtain ⟨i₀,hi₀,rfl⟩ := (ef l i).mp hi
    exact law a ha i₀ hi₀ (by simp) X hX ix
  · intro A
    constructor
    · intro hA
      obtain_dep ⟨sub,C,hC,ca⟩ := (basis _).mp hA
      exact ultra.1.2.2.1 C A hC ((image_subset_iff_l e ei ef).mp ca) ((image_subset_iff_l e ei ef).mp sub)
    · intro hA
      exact (basis _).mpr ⟨(image_subset_iff_l e ei ef).mpr (ultra.1.1 A hA),A,hA,fun _ h => h⟩

variable (hZFC) in
/-- 在给定的 V[G] 中，原测度生成正规测度，且其地面迹精确等于原测度。 -/
theorem sm_measure_l (O : Cond_order_d M B R z) (gen : Generic_d M B R z G)
    (hb : G b) {e : M.Domain → (E).Domain} (ei : Function.Injective e)
    (ef : ∀ a x, (E).mem x (e a) ↔ ∃ c, M.mem c a ∧ e c = x)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R z G t (e a))
    {μ k} (hμ : M.mem μ κ)
    (size : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) k B μ)
    (o : M.IsOrdinal κ) (m : Nm_measure_d κ U) :
    ∃ V, Nm_measure_d (e κ) V ∧
      (∀ X, (E).mem X V ↔ (E).MemberSubset X (e κ) ∧ ∃ A, M.mem A U ∧ (E).MemberSubset (e A) X) ∧
      (∀ A, (E).mem (e A) V ↔ M.mem A U) := by
  classical
  have CE := preserves_zfc_l O hZFC gen
  have ZE := ZFC.models_zf_l CE
  let J := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨V,ultra,complete,basis,trace⟩ := sm_complete_l hZFC O gen hb ei ef ec hμ size m.ultra m.complete
  have nonprincipal : Ed_nonprincipal_d V := by
    intro x X single hX
    obtain_dep ⟨_,A,hA,sub⟩ := (basis X).mp hX
    obtain_dep ⟨a,ha⟩ := m.ultra.2.1 A hA
    have ex : e a = x := (single _).mp (sub _ ((image_member_l e ei ef).mpr ha))
    exact m.nonprincipal a A (fun c => ⟨fun hc => ei
      (((single _).mp (sub _ ((image_member_l e ei ef).mpr hc))).trans ex.symm),
      fun h => h.symm ▸ ha⟩) hA
  refine ⟨V,⟨ultra,nonprincipal,complete,?_⟩,basis,trace⟩
  · intro A f hA ff reg
    apply Classical.byContradiction
    intro fail
    let φ : BinarySchema 2 := {
      code := closedₛ Formula.forallMem .newest
        (.neg (.conj (.mem .newest (.bound 3)) (rd_entry0_m .newest (.bound 2) (.bound 4)))) }
    let σ : Env E 2 := ⟨fun i => [A,f].get i,fun _ => V⟩
    have read i Y : φ.denote σ i Y ↔
        ∀ x, (E).mem x Y → ¬ ((E).mem x A ∧ Rd_entry_d x i f) := by
      simp only [φ,schema_eval,Formula.satisfies_forallMem_iff,Formula.satisfies_neg_iff,
        Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l ZE.1]
      rfl
    obtain_dep ⟨P,power⟩ := ZF.exists_powerSet ZE (e κ)
    obtain_dep ⟨F,hF,rows⟩ := ZFC.uniformize_formula_l J CE φ σ (X := e κ) (Y := V) (by
      intro i hi
      let ψ : UnarySchema 3 := { code := closedₛ .conj (.mem .newest (.bound 1)) (rd_entry0_m .newest (.bound 2) (.bound 3)) }
      let τ : Env E 3 := ⟨fun j => [A,i,f].get j,fun _ => f⟩
      obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d ZE ψ τ (e κ)
      have fiber x : (E).mem x D ↔ (E).mem x A ∧ Rd_entry_d x i f := by
        have sat : ψ.denote τ x ↔ (E).mem x A ∧ Rd_entry_d x i f := by
          simp only [ψ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
            rd_entry0_sat_l ZE.1]
          rfl
        exact (hD x).trans ⟨fun h => sat.mp h.2,fun h => ⟨ultra.1.1 A hA x h.1,sat.mpr h⟩⟩
      obtain_dep ⟨Y,hY⟩ := KP.difference_exists_d (ZF.modelsKP ZE) D (e κ)
      rcases FilterZF.maximal_decides_d (ZF.modelsKP ZE) power ultra
        (fun x hx => ultra.1.1 A hA x ((fiber x).mp hx).1) hY with dV | yV
      · exact (fail ⟨i,D,hi,dV,fiber⟩).elim
      · exact ⟨Y,yV,(read i Y).mpr (fun x hx h => ((hY x).mp hx).2 ((fiber x).mpr h))⟩)
    obtain_dep ⟨C,hC,diag⟩ := sm_envelope_l (hZFC := hZFC) O gen hb ei ef ec hμ size
      m.ultra.1.2.1 m.complete basis (fn0_of_function_l (ZF.modelsKP ZE) hF) true (fun H f => by
        obtain_dep ⟨C,hC,law⟩ := nm_diagonal_l Z o m.ultra m.normal f
        exact ⟨C,hC,fun a ha i _ guard A hA ia => ((law a).mp ha).2 i (guard rfl) A hA ia⟩)
    have cV : (E).mem (e C) V := (basis _).mpr ⟨(image_subset_iff_l e ei ef).mpr
      (m.ultra.1.1 C hC),C,hC,fun _ h => h⟩
    obtain_dep ⟨D,dV,da,dc⟩ := ultra.1.2.2.2 A (e C) hA cV
    obtain_dep ⟨x,hx⟩ := ultra.2.1 D dV
    obtain ⟨a,ha,rfl⟩ := (ef C x).mp (dc x hx)
    have aA := da (e a) hx
    have aκ := ultra.1.1 A hA (e a) aA
    obtain_dep ⟨i,hi,ai⟩ := (fn0_function_l (ZF.modelsKP ZE) ff).2.2 (e a) aκ
    obtain ⟨i₀,hi₀,rfl⟩ := (ef κ i).mp hi
    have ia := (image_member_l e ei ef).mp (reg (e a) (e i₀) aA ai)
    obtain_dep ⟨Y,hY,iy⟩ := hF.2.2 (e i₀) ((image_member_l e ei ef).mpr hi₀)
    exact (read (e i₀) Y).mp (rows _ _ iy) (e a)
      (diag a ha i₀ hi₀ (fun _ => ia) Y hY iy) ⟨aA,ai⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_SmallMeasureRows
