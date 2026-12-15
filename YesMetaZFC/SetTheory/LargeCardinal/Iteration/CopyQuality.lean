import YesMetaZFC.SetTheory.LargeCardinal.Iteration.TreeSyntax
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawRankSource
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.FrameUnion

/-! # nice 树的强度与支撑列编码

一般原关系树编码由 IterationTreeSyntax 提供；本层记录 nice 条件及其
现有支撑列。每个条件继续读取原扩展器，不把填充步作为活动扩展器。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate It_strength_native_d / it_strength_m (ω κ L X F) in M using hZF, hZF.1, (ZF.modelsKP hZF), I satisfies it_strength_fields_read_l :=
  ⟪∃ K H, Fseq_space_d(ω,κ,K) ∧ Fseq_space_d(ω,L,H) ∧ Ex_strength0_fields_d(ω,κ,L,X,F,K,H)⟫

/-- 用 7 元坐标环境直接从字段谓词读取原强度的真值。 -/
private theoremₛ ic_strength0_fields_sat_l (hKP : M.Models KP) {ω κ L X F K H : M.Domain}
    (sk : Fseq_space_d (kp_pair_l hKP) ω κ K) (sl : Fseq_space_d (kp_pair_l hKP) ω L H) :
    Ex_strength0_fields_d ω κ L X F K H ↔ Ex_strength_d (kp_pair_l hKP) ω κ L X F := by
  let σ : Env M 7 := ⟨Fin.cases H (Fin.cases K (Fin.cases F (Fin.cases X
    (Fin.cases L (Fin.cases κ (fun _ => ω)))))), fun _ => ω⟩
  exact (ex_strength0_read_l hKP σ (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
    (.bound 1) .newest).symm.trans
      (ex_strength0_sat_l hKP σ (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
        (.bound 1) .newest sk sl)

theoremₛ it_strength_sat_l {d} (η : Env M d) (ω κ L X F : Term d) (hω : M.IsOmega (ω.eval η)) :
    Formula.satisfies η (it_strength_m ω κ L X F) ↔
      Ex_strength_d (kp_pair_l (ZF.modelsKP hZF)) (ω.eval η) (κ.eval η) (L.eval η) (X.eval η) (F.eval η) := by
  rw [it_strength_fields_read_l hZF]
  constructor
  · rintro ⟨K, H, sk, sl, h⟩
    exact (ic_strength0_fields_sat_l (ZF.modelsKP hZF) sk sl).mp h
  · intro strength
    obtain_dep ⟨K, sk⟩ := ZF.fseq_space_exists_l I hZF hω (κ.eval η)
    obtain_dep ⟨H, sl⟩ := ZF.fseq_space_exists_l I hZF hω (L.eval η)
    exact ⟨K, H, sk, sl, (ic_strength0_fields_sat_l (ZF.modelsKP hZF) sk sl).mpr strength⟩

/-- 从原值域读取强度原生谓词。 -/
private theoremₛ ic_strength_native_iff_l {ω κ L X F : M.Domain} (hω : M.IsOmega ω) :
    It_strength_native_d hZF ω κ L X F ↔ Ex_strength_d I ω κ L X F := by
  let σ : Env M 5 := ⟨Fin.cases F (Fin.cases X (Fin.cases L (Fin.cases κ (fun _ => ω)))), fun _ => ω⟩
  exact (it_strength_fields_read_l hZF σ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest).symm.trans
    (it_strength_sat_l hZF σ (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest hω)

/-- 所属模型的不可达性通过同一原关系读取，避免从节点条件推断传递性。 -/
noncomputable def it_inaccessible_m {d} (ω X R κ : Term d) : Formula 1 d :=
  rr_truth_m (𝒞 := kpair_convention_l) (sc_inaccessible_m (.bound 1) (.newest : Term 2)) X R
    (Fin.cases κ (fun _ => ω))

@[simp] theoremₛ it_inaccessible_closed_l {d} (ω X R κ : Term d)
    (hw : ω.freeSupport = []) (hx : X.freeSupport = []) (hr : R.freeSupport = []) (hk : κ.freeSupport = []) :
    (it_inaccessible_m ω X R κ).FreeClosed :=
  rr_truth_closed_l _ (sc_inaccessible_m_freeClosed _ _ rfl rfl) X R _ hx hr (Fin.cases hk (fun _ => hw))

private theoremₛ ic_inaccessible_truth_l (J : kpair_convention_l.Interpretation M) {c}
    {ω X R κ : M.Domain} (model : Smem_d J c X R) :
    Rr_truth_d J X R (sc_inaccessible_m (.bound 1) (.newest : Term 2)) (Fin.cases κ (fun _ => ω)) ↔
      Sc_inaccessible_d ω X κ := by
  let φ := sc_inaccessible_m (.bound 1) (.newest : Term 2)
  have closed : φ.FreeClosed := sc_inaccessible_m_freeClosed _ _ rfl rfl
  constructor
  · rintro ⟨bounds, valid⟩
    refine ⟨bounds 1, bounds 0, ?_⟩
    let nx : Nonempty {x // M.mem x X} := ⟨⟨ω, bounds 1⟩⟩
    let η : Env (rt_model_l X nx) 2 :=
      ⟨Fin.cases ⟨κ, bounds 0⟩ (fun _ => ⟨ω, bounds 1⟩), fun _ => ⟨ω, bounds 1⟩⟩
    apply (smem_formula_l J model nx φ η).mpr
    exact (Formula.closed_env_l φ closed
      (funext (Fin.cases (Subtype.ext rfl) (fun _ => Subtype.ext rfl)))).mp valid
  · rintro ⟨hw, hk, valid⟩
    let nx : Nonempty {x // M.mem x X} := ⟨⟨ω, hw⟩⟩
    let η : Env (rt_model_l X nx) 2 :=
      ⟨Fin.cases ⟨κ, hk⟩ (fun _ => ⟨ω, hw⟩), fun _ => ⟨ω, hw⟩⟩
    refine ⟨Fin.cases hk (fun _ => hw), ?_⟩
    exact (Formula.closed_env_l φ closed
      (funext (Fin.cases (Subtype.ext rfl) (fun _ => Subtype.ext rfl)))).mp
        ((smem_formula_l J model nx φ η).mp valid)

private theoremₛ it_inaccessible_sat_l (J : kpair_convention_l.Interpretation M) {c d}
    (ρ : Env M d) (ω X R κ) (model : Smem_d J c (X.eval ρ) (R.eval ρ)) :
    Formula.satisfies ρ (it_inaccessible_m ω X R κ) ↔ Sc_inaccessible_d (ω.eval ρ) (X.eval ρ) (κ.eval ρ) := by
  have eq : (fun i : Fin 2 => Definitional.Term.eval ρ (Fin.cases κ (fun _ => ω) i)) =
      Fin.cases (κ.eval ρ) (fun _ => ω.eval ρ) :=
    funext (Fin.cases rfl (fun _ : Fin 1 => rfl))
  rw [it_inaccessible_m, rr_truth_sat_l J ρ _ (sc_inaccessible_m_freeClosed _ _ rfl rfl), eq]
  exact ic_inaccessible_truth_l J model

set_predicate It_pnice_native_d / it_pnice_m (ω c α T Q G E L) in M using I, hZF, hZF.1, (sc_inaccessible_m (.bound 1) (.newest : Term 2)),
    (sc_inaccessible_m_freeClosed (.bound 1 : Term 2) .newest rfl rfl) satisfies it_pnice_read_l :=
  ⟪it_tree_sat_l(ω, c, α, T, Q, G, E) ∧
    esp_function(L) ∧
    (∀ i ρ, esp_entry(i, ρ, L) ↔ ∃ p κ F, esp_entry(i, p, E) ∧ It_payload_d(p, κ, ρ, F)) ∧
    (∀ i p κ ρ F, esp_entry(i, p, E) → It_payload_d(p, κ, ρ, F) →
    ∃ a X R, esp_entry(i, a, Q) ∧ Smem_d(a, X, R) ∧
    sb_transitive(X) ∧ It_strength_native_d(ω, κ, ρ, X, F) ∧ rr_truth_sat_l(X, R, consₛ(ρ, constₛ(1, ω)))) ∧
    (∀ i j ρ φ, esp_entry(i, ρ, L) → esp_entry(j, φ, L) → i ∈ j → ρ ∈ φ)⟫

theoremₛ it_pnice_sat_l .. (η) (ω c α T Q G E L : Term d) :
    Formula.satisfies η (it_pnice_m ω c α T Q G E L) ↔
      It_pnice_d hZF (ω.eval η) (c.eval η) (α.eval η) (T.eval η) (Q.eval η) (G.eval η) (E.eval η) (L.eval η) := by
  rw [it_pnice_read_l hZF]
  have row {ρ w : M.Domain} :
      Surface.sp_cons ρ (Surface.sp_cons w Fin.elim0) = Fin.cases ρ (fun _ : Fin 1 => w) :=
    funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))
  constructor
  · rintro ⟨tree, fn, levels, exactness, increasing⟩
    refine ⟨tree, fn, levels, ?_, increasing⟩
    intro i p κ ρ F hp pay
    obtain_dep ⟨a, X, R, ha, mx, trans, strength, card⟩ := exactness i p κ ρ F hp pay
    exact_pack ⟨a, X, R, ha, mx, trans, (ic_strength_native_iff_l hZF tree.omega).mp strength,
      (ic_inaccessible_truth_l I mx).mp (row ▸ card)⟩
  · intro nice
    refine ⟨nice.tree, nice.function, nice.levels, ?_, nice.increasing⟩
    intro i p κ ρ F hp pay
    obtain_dep ⟨a, X, R, ha, mx, trans, strength, card⟩ := nice.exactness i p κ ρ F hp pay
    exact_pack ⟨a, X, R, ha, mx, trans, (ic_strength_native_iff_l hZF nice.tree.omega).mpr strength,
      row.symm ▸ (ic_inaccessible_truth_l I mx).mpr card⟩

/-! ## 同一工作扩展器的所属模型、不可达支撑及最大强度 -/

noncomputable def Ic_quality_d (ω κ L F u U : M.Domain) : Prop := ∃ R,
  M.IsOmega ω ∧ M.TransitiveSet U ∧ Smem_d I u U R ∧ It_local_d I ω U R κ L F ∧
    Ex_strength_d I ω κ L U F ∧ Sc_inaccessible_d ω U L

set_predicate Ic_quality_fields_d / ic_quality_m (ω κ L F u U) in M
    using hZF, hZF.1, (ZF.modelsKP hZF), I satisfies ic_quality_fields_read_l :=
  ⟪∃ R, Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isTransitive_iff(U) ∧ Smem_d(u,U,R) ∧
    it_local_sat_l(ω,U,R,κ,L,F) ∧ It_strength_native_d(ω,κ,L,U,F) ∧ Ex_inaccessible_fields_d(ω,U,L)⟫

theoremₛ ic_quality_sat_l {d} (η : Env M d) (ω κ L F u U : Term d) :
    Formula.satisfies η (ic_quality_m ω κ L F u U) ↔
      Ic_quality_d hZF (ω.eval η) (κ.eval η) (L.eval η) (F.eval η) (u.eval η) (U.eval η) := by
  rw [ic_quality_fields_read_l hZF]
  refine exists_congr fun R => ?_
  have inac (ht : M.TransitiveSet (U.eval η)) :
      Ex_inaccessible_fields_d (ω.eval η) (U.eval η) (L.eval η) ↔
        Sc_inaccessible_d (ω.eval η) (U.eval η) (L.eval η) := by
    let σ : Env M 3 := ⟨Fin.cases (L.eval η) (Fin.cases (U.eval η) (fun _ => ω.eval η)), fun _ => ω.eval η⟩
    exact (ex_inaccessible_fields_read_l σ (.bound 2) (.bound 1) .newest).symm.trans
      (ex_inaccessible_sat_l σ (.bound 2) (.bound 1) .newest ht)
  constructor
  · rintro ⟨hw, ht, code, loc, strength, card⟩
    exact_pack ⟨hw, ht, code, loc, (ic_strength_native_iff_l hZF hw).mp strength, (inac ht).mp card⟩
  · rintro ⟨hw, ht, code, loc, strength, card⟩
    exact_pack ⟨hw, ht, code, loc, (ic_strength_native_iff_l hZF hw).mpr strength, (inac ht).mpr card⟩

end YesMetaZFC.SetTheory.LargeCardinal
