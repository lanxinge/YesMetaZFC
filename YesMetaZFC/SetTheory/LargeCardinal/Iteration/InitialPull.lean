import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Reflection
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Coherence
import YesMetaZFC.Model.SetTheory.Source.CollectionBasis
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawCoherence

/-! # 下降历史的实际模型行及全前驱公式

历史行只记录模型、嵌入图及可数编号；原树的模型码和支撑图作为固定参数。
所有前驱一致性都由同一个公式检查，不对宿主自然数作任何有限性假设。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

section
variable (hKP : M.Models KP)

set_predicate Pn_rank_native_d / pn_rank_m (X α V) in M using hKP satisfies pn_rank_read_l :=
  ⟪∃ B ∈ X,  ∃ F ∈ X,  ∀ t ∈ X, vc_matrix_sat_l(α, V, B, F, t)⟫

end

theorem pn_rank_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (X α V : Term d) :
    Formula.satisfies ρ (pn_rank_m X α V) ↔ Vr_d (X.eval ρ) (α.eval ρ) (V.eval ρ) := by
  simp (disch := assumption) only [pn_rank_read_l, Pn_rank_native_d]
  exact ⟨fun ⟨B, hB, F, hF, h⟩ => ⟨B, F, hB, hF, h⟩,
    fun ⟨B, F, hB, hF, h⟩ => ⟨B, hB, F, hF, h⟩⟩

section
variable (hKP : M.Models KP)

set_predicate Pn_agree_native_d / pn_agree_m (X Y π N Z σ ρ φ) in M using hKP, hKP.1 satisfies pn_agree_read_l :=
  ⟪Formula.satisfies_isTransitive_iff(X) ∧ Formula.satisfies_isTransitive_iff(Y) ∧ Formula.satisfies_isTransitive_iff(N) ∧ Formula.satisfies_isTransitive_iff(Z) ∧
    Formula.satisfies_isLimitOrdinal_iff(ρ) ∧ Formula.satisfies_isLimitOrdinal_iff(φ) ∧
    (∃ W ∈ X, W ∈ N ∧ pn_rank_sat_l(X, ρ, W) ∧ pn_rank_sat_l(N, ρ, W) ∧
    (∀ x ∈ W, ∀ y, esp_entry(x, y, π) ↔ esp_entry(x, y, σ))) ∧
    (∃ V ∈ Y, V ∈ Z ∧ pn_rank_sat_l(Y, φ, V) ∧ pn_rank_sat_l(Z, φ, V)) ∧
    esp_entry(ρ, φ, π) ∧ esp_entry(ρ, φ, σ)⟫

end

theorem pn_agree_sat_l (hKP : M.Models KP) {d} (η : Env M d) (X Y π N Z σ ρ φ : Term d) :
    Formula.satisfies η (pn_agree_m X Y π N Z σ ρ φ) ↔
      Pn_agree_d (X.eval η) (Y.eval η) (π.eval η) (N.eval η) (Z.eval η) (σ.eval η) (ρ.eval η) (φ.eval η) := by
  simp (disch := first | assumption | exact hKP.1) only [pn_agree_read_l, Pn_agree_native_d]
  constructor
  · rintro ⟨a, b, c, d, l, m, ⟨W, wx, wn, w, w', p⟩, q, r, s⟩
    exact_pack ⟨a, b, c, d, l, m, ⟨W, wx, wn, w, w', fun x y hx => p x hx y⟩, q, r, s⟩
  · intro h
    obtain_dep ⟨W, wx, wn, w, w', p⟩ := h.source_rank
    exact_pack ⟨h.source_left, h.target_left, h.source_right, h.target_right, h.source_limit, h.target_limit,
      ⟨W, wx, wn, w, w', fun x hx y => p x y hx⟩, h.target_rank, h.left_end, h.right_end⟩

set_predicate Pn_row_d / pn_row_m (ω a X P π ι) in M using I, hZF, hZF.1 :=
  ⟪Formula.satisfies_isTransitive_iff(X) ∧ (∃ R S c μ K, Smem_d(a, X, R) ∧
    Smem_d(c, P, S) ∧ pn_model_sat_l(ω, μ, K, P, S) ∧
    π ∈ P ∧ ι ∈ P ∧ smap_sat_l(ω, a, c, X, P, π) ∧
    Formula.satisfies_isInjectionFromTo_iff(ι, π, ω))⟫

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 下降递归的初始行

可数传递定义域先由实际遗传大小界进入正规秩层。函数值的秩由正则性统一
控制，所以给定初等图及其可数编号都在同一初始模型内。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem pn_initial_row_l {ω β P a X R b S π η : M.Domain}
    (hω : M.IsOmega ω) (above : M.mem ω β) (regular : M.IsRegularCardinal I β)
    (rank : V_d I β P) (hX : M.TransitiveSet X) (hm : Smem_d I a X R) (hn : Smem_d I b P S)
    (embed : Smap_d I ω a b X P π) (countable : M.IsSetInjectionFromTo I η X ω) :
    ∃ ι, Pn_row_d hZF ω a X P π ι := by
  obtain_dep ⟨K, S', model⟩ := pn_regular_model_l hZFC hω above regular rank
  obtain_dep ⟨b', code⟩ := model.source.code
  obtain ⟨rfl, rfl⟩ := smem_unique_l I hZF.1 code hn
  obtain_dep ⟨T, μ, tc, hμ, size⟩ := ZF.hmem_of_subset_l I hZF regular.isLimitOrdinal hX
    (fun _ h => h) above ⟨η, countable⟩
  have hXP := ZF.rk_transitive_bound_l I hZF tc.1 regular.isCardinal hμ size rank X tc.2.1
  obtain_dep ⟨C, hC, fn, hπ⟩ := ZF.v_small_function_l hZF regular above ⟨η, countable⟩ hXP rank embed.1.1
  obtain_dep ⟨U, hU, xu, wu⟩ := v_joint_bound_l I rank hXP model.source.omega_mem
  have hη : M.mem η P := v_relation_mem_l I rank regular.isLimitOrdinal hU (fun p hp => by
    obtain_dep ⟨x, hx, i, hi, pair⟩ := (fn0_of_function_l (ZF.modelsKP hZF) countable.1).1 p hp
    exact ⟨x, xu x hx, i, wu i hi, pair⟩)
  obtain_dep ⟨ι, hι, index⟩ := sc_graph_numbering_l hZF hω model.source.transitive code model.source.theory
    model.source.omega_mem hXP hC hη hπ countable (fn0_of_function_l (ZF.modelsKP hZF) fn)
  exact_pack ⟨ι, hX, R, S', b', ω, K, hm, code, model, hπ, hι, embed, index⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 可数壳的根秩段自动给出下降递归的初始行

大根秩段是真实正则 Vβ。外层嵌入在小秩段上的限制和实际可数编号，
直接满足原初始行构造的全部前提。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem pn_initial_pull_l {ω B R b K U S u J π a d β V P : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω ω K B R) (target : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω ω J U S)
    (mb : Smem_d I b B R) (mu : Smem_d I u U S) (hj : Smap_d I ω b u B U π)
    (count : M.CardinalLessOrEqual I B ω) (had : Rd_entry_d a d π) (md : Smem_d I d V P)
    (above : M.mem ω β) (regular : M.IsRegularCardinal I β) (rank : V_d I β V) :
    ∃ X Q p ι, Smem_d I a X Q ∧ Rd_entry_d X V π ∧ M.IsRestrictionOf I p π X ∧ Pn_row_d hZF ω a X V p ι := by
  obtain_dep ⟨L, seq⟩ := ZF.fseq_space_exists_l I hZF source.omega ω
  obtain_dep ⟨P', child⟩ := ep_regular_source_l hZFC source.omega above regular rank above (fun _ h => h) seq
  obtain_dep ⟨d', md'⟩ := child.code
  obtain ⟨rfl, rfl⟩ := smem_unique_l I hZF.1 md' md
  obtain_dep ⟨X, Q, _, p, mx, sx, hXV, restriction, hp⟩ := ep_set_source_pull_l hZF source target mb mu hj had md child
  obtain ⟨η, inj⟩ := count
  obtain ⟨η', res⟩ := ZF.exists_restriction hZF I η X
  have index : M.IsSetInjectionFromTo I η' X ω :=
    ⟨res.isSetFunctionFromTo inj.1 (source.transitive X (hj.1.1.input_mem_of_pairMember hXV)),
      fun x y n hx hy => inj.2 x y n ((res.2 x n).mp hx).2 ((res.2 y n).mp hy).2⟩
  obtain ⟨ι, row⟩ := pn_initial_row_l hZFC source.omega above regular rank sx.transitive mx md hp index
  exact_pack ⟨X, Q, p, ι, mx, hXV, restriction, row⟩

end YesMetaZFC.SetTheory.LargeCardinal
