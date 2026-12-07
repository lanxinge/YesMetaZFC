import YesMetaZFC.SetTheory.LargeCardinal.Iteration.KeepTransfer
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WeakAnswer
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.WeakBranch

/-! # 原树枝、带标号系统与规范极限的纯公式

应答选择保留实际商图以及从同一商图读取的全部腿，不以良基性断言代替极限。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate It_branch_native_d / it_branch_m (α T B) in M satisfies it_branch_read_l :=
  ⟪B ⊆ α ∧ (∀ i j, i ∈ B → j ∈ B → esp_entry(i, j, T) ∨ esp_entry(j, i, T)) ∧
    (∀ i j, esp_entry(i, j, T) → j ∈ B → i ∈ B) ∧
    (∀ i ∈ α, ∃ j ∈ B, esp_eq(i, j) ∨ i ∈ j)⟫

theorem it_branch_sat_l (hE : Extensional M) {d} (η : Env M d) (α T B : Term d) :
    Formula.satisfies η (it_branch_m α T B) ↔ It_branch_d (α.eval η) (T.eval η) (B.eval η) := by
  simp (disch := assumption) only [it_branch_read_l, It_branch_native_d]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun h => ⟨h.subset, h.chain, h.down, h.cofinal⟩⟩

set_predicate It_tag_native_d / it_tag_m (B Q A p R) in M satisfies it_tag_read_l :=
  ⟪(∀ u, u ∈ A ↔ ∃ i x, i ∈ B ∧ eb_pair(u, i, x) ∧ Ep_at_d(Q, i, x)) ∧
    Fn0_d(A, B, p) ∧
    (∀ u i x, eb_pair(u, i, x) → (esp_entry(u, i, p) ↔ u ∈ A)) ∧
    (∀ u v, esp_entry(u, v, R) ↔ u ∈ A ∧ v ∈ A ∧
    (∃ i x y, eb_pair(u, i, x) ∧ eb_pair(v, i, y) ∧ Ep_rel_d(Q, i, x, y)))⟫

theorem it_tag_sat_l (hE : Extensional M) {d} (η : Env M d) (B Q A p R : Term d) :
    Formula.satisfies η (it_tag_m B Q A p R) ↔ It_tag_d (B.eval η) (Q.eval η) (A.eval η) (p.eval η) (R.eval η) := by
  simp (disch := assumption) only [it_tag_read_l, It_tag_native_d]
  exact ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun h => ⟨h.nodes, h.projection, h.index, h.relations⟩⟩

set_predicate It_system_native_d / it_system_m (B L Q G A p H R) in M satisfies it_system_read_l :=
  ⟪it_tag_sat_l(B, Q, A, p, R) ∧ di_system_sat_l(B, L, A, p, H, R) ∧
    (∀ u v i j x y, eb_pair(u, i, x) → eb_pair(v, j, y) →
    (esp_entry(u, v, H) ↔ u ∈ A ∧ v ∈ A ∧ It_arrow_d(G, i, j, x, y)))⟫

theorem it_system_sat_l (hE : Extensional M) {d} (η : Env M d) (B L Q G A p H R : Term d) :
    Formula.satisfies η (it_system_m B L Q G A p H R) ↔
      It_system_d (B.eval η) (L.eval η) (Q.eval η) (G.eval η) (A.eval η) (p.eval η) (H.eval η) (R.eval η) := by
  simp (disch := assumption) only [it_system_read_l, It_system_native_d]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun h => ⟨h.tags, h.system, h.arrows⟩⟩

variable (K : M.Models KP) in
set_predicate It_embedding_native_d / it_embedding_m (ω B Q G a N W P) in M using (kp_pair_l K), K.1 satisfies it_embedding_read_l :=
  ⟪smdl_sat_l(a, N, W) ∧ esp_function(P) ∧ esp_domain(B, P) ∧
    (∀ i f c X R, esp_entry(i, f, P) → esp_entry(i, c, Q) → smdl_sat_l(c, X, R) → smap_sat_l(ω, c, a, X, N, f)) ∧
    ∀ i j f u v, It_map_d(G, i, j, f) → esp_entry(i, u, P) → esp_entry(j, v, P) →
      ∀ x y z, esp_entry(x, y, f) → esp_entry(y, z, v) → esp_entry(x, z, u)⟫

theorem it_embedding_kp_sat_l (K : M.Models KP) {d} (η : Env M d) (ω B Q G a N W P : Term d) :
    Formula.satisfies η (it_embedding_m ω B Q G a N W P) ↔
      It_embedding_d (kp_pair_l K) (ω.eval η) (B.eval η) (Q.eval η) (G.eval η) (a.eval η) (N.eval η) (W.eval η) (P.eval η) := by
  rw [it_embedding_read_l K]
  exact ⟨fun ⟨a,b,c,d,e⟩ => ⟨a,b,c,d,e⟩,fun h => ⟨h.model,h.function,h.domain,h.elementary,h.commute⟩⟩

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem it_embedding_sat_l {d} (η : Env M d) (ω B Q G a N W P : Term d) :
    Formula.satisfies η (it_embedding_m ω B Q G a N W P) ↔
      It_embedding_d I (ω.eval η) (B.eval η) (Q.eval η) (G.eval η) (a.eval η) (N.eval η) (W.eval η) (P.eval η) :=
  it_embedding_kp_sat_l (ZF.modelsKP hZF) η ω B Q G a N W P

variable (K : M.Models KP) in
set_predicate It_cone_native_d / it_cone_m (ω B Q G a N W P) in M using K, K.1 satisfies it_cone_read_l :=
  ⟪it_embedding_kp_sat_l(ω, B, Q, G, a, N, W, P) ∧
    (∀ y ∈ N, ∃ i f x, esp_entry(i, f, P) ∧ esp_entry(x, y, f))⟫

theorem it_cone_kp_sat_l (K : M.Models KP) {d} (η : Env M d) (ω B Q G a N W P : Term d) :
    Formula.satisfies η (it_cone_m ω B Q G a N W P) ↔
      It_cone_d (kp_pair_l K) (ω.eval η) (B.eval η) (Q.eval η) (G.eval η) (a.eval η) (N.eval η) (W.eval η) (P.eval η) := by
  simp only [it_cone_read_l K, It_cone_native_d]
  exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun h => ⟨h.toIt_embedding_d, h.cover⟩⟩

theorem it_cone_sat_l {d} (η : Env M d) (ω B Q G a N W P : Term d) :
    Formula.satisfies η (it_cone_m ω B Q G a N W P) ↔
      It_cone_d (kp_pair_l (ZF.modelsKP hZF)) (ω.eval η) (B.eval η) (Q.eval η) (G.eval η) (a.eval η) (N.eval η) (W.eval η) (P.eval η) :=
  it_cone_kp_sat_l (ZF.modelsKP hZF) η ω B Q G a N W P

set_predicate Wi_limit_native_d / wi_limit_m (ω B Q G c N W P) in M using hZF, hZF.1, (ZF.modelsKP hZF), I satisfies wi_limit_read_l :=
  ⟪∃ L A p H R r, it_system_sat_l(B, L, Q, G, A, p, H, R) ∧
    di_limit_sat_l(A, p, H, R, r, N, W) ∧ Smem_d(c, N, W) ∧
    it_cone_sat_l(ω, B, Q, G, c, N, W, P) ∧
    (∀ i f, esp_entry(i, f, P) ↔ i ∈ B ∧ It_project_d(r, i, f))⟫

theorem wi_limit_sat_l {d} (η : Env M d) (ω B Q G c N W P : Term d) :
    Formula.satisfies η (wi_limit_m ω B Q G c N W P) ↔
      Wi_limit_d hZF (ω.eval η) (B.eval η) (Q.eval η) (G.eval η) (c.eval η) (N.eval η) (W.eval η) (P.eval η) := by
  simp only [wi_limit_read_l hZF, Wi_limit_native_d, Wi_limit_d]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 强返回极限证书的公式层

该层只编码 `Wi_limit_tree_d` 的直接字段。树枝的 `It_wf_branch_d`
仍由外部强接口消费，避免在公式层伪造其初等性见证。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

 noncomputable def wi_limit_tree_m {d} (ω B T Q G c N W P : Term d) : Formula 1 d := set[d] ⟪
  ∃ L A p H R r, ⌜it_system_m⌝ₚ(⌜B⌝ₛ, L, ⌜Q⌝ₛ, ⌜G⌝ₛ, A, p, H, R) ∧
    (∀ i j, ⌜rd_entry0_m⌝ₚ(i, j, L) ↔ i ∈ ⌜B⌝ₛ ∧ j ∈ ⌜B⌝ₛ ∧
      ⌜rd_entry0_m⌝ₚ(i, j, ⌜T⌝ₛ)) ∧
    ⌜di_limit_m⌝ₚ(A, p, H, R, r, ⌜N⌝ₛ, ⌜W⌝ₛ) ∧
    ⌜smem_m (𝒞 := kpair_convention_l)⌝ₚ(⌜c⌝ₛ, ⌜N⌝ₛ, ⌜W⌝ₛ) ∧
    ⌜it_cone_m⌝ₚ(⌜ω⌝ₛ, ⌜B⌝ₛ, ⌜Q⌝ₛ, ⌜G⌝ₛ, ⌜c⌝ₛ, ⌜N⌝ₛ, ⌜W⌝ₛ, ⌜P⌝ₛ) ∧
    (∀ i f, ⌜rd_entry0_m⌝ₚ(i, f, ⌜P⌝ₛ) ↔ i ∈ ⌜B⌝ₛ ∧
      ⌜it_project_m⌝ₚ(r, i, f)) ∧
    ⌜wf_rel_m⌝ₚ(⌜N⌝ₛ, ⌜W⌝ₛ)⟫
derive_free_closed wi_limit_tree_m

theorem wi_limit_tree_sat_l {d} (η : Env M d) (ω B T Q G c N W P : Term d) :
    Formula.satisfies η (wi_limit_tree_m ω B T Q G c N W P) ↔
      Wi_limit_tree_d hZF (ω.eval η) (B.eval η) (T.eval η) (Q.eval η) (G.eval η)
        (c.eval η) (N.eval η) (W.eval η) (P.eval η) := by
  simp only [wi_limit_tree_m, Wi_limit_tree_d, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_mem_iff,
    it_system_sat_l hZF.1, di_limit_sat_l hZF.1, smem_sat_l I,
    it_cone_sat_l hZF, rd_entry0_sat_l hZF.1,
    it_project_sat_l hZF.1, wf_rel_sat_l hZF.1,
    Definitional.Term.eval_weaken]
  rfl

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 定向系统初等性的公式层

将 `Di_elementary_d` 的全分量量化直接编码为一阶公式，供强树枝证书复用。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable (I : kpair_convention_l.Interpretation M)

 noncomputable def di_elementary_m {d} (ω L A p T R : Term d) : Formula 1 d := set[d] ⟪
  ∀ i j c X S d Y V,
    ⌜di_stage_m⌝ₚ(⌜A⌝ₛ,⌜p⌝ₛ,⌜R⌝ₛ,i,c,X,S) →
    ⌜di_stage_m⌝ₚ(⌜A⌝ₛ,⌜p⌝ₛ,⌜R⌝ₛ,j,d,Y,V) →
    ⌜rd_entry0_m⌝ₚ(i,j,⌜L⌝ₛ) →
    ∃ e, ⌜smap_m (𝒞 := kpair_convention_l)⌝ₚ(⌜ω⌝ₛ,c,d,X,Y,e) ∧
      (∀ x y, ⌜rd_entry0_m⌝ₚ(x,y,e) ↔ x ∈ X ∧ y ∈ Y ∧
        ⌜rd_entry0_m⌝ₚ(x,y,⌜T⌝ₛ))⟫
derive_free_closed di_elementary_m

theorem di_elementary_sat_l {d} (hE : Extensional M) (η : Env M d)
    (ω L A p T R : Term d) :
    Formula.satisfies η (di_elementary_m ω L A p T R) ↔
      Di_elementary_d I (ω.eval η) (L.eval η) (A.eval η) (p.eval η)
        (T.eval η) (R.eval η) := by
  simp only [di_elementary_m, Di_elementary_d, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_iff_iff,
    di_stage_sat_l I hE, smap_sat_l I hE, Formula.satisfies_mem_iff,
    rd_entry0_sat_l hE, Definitional.Term.eval_weaken]
  rfl

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 线性状态、历史与全前驱保持的一阶编码 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate Wi_state_native_d / wi_state_m (ω α T Q G a A S P) in M using I, hZF, hZF.1, (ZF.modelsKP hZF) satisfies wi_state_read_l :=
  ⟪it_diagram_sat_l(ω, α, T, Q, G) ∧
    (∀ i j, j ∈ α → i ∈ j → esp_entry(i, j, T)) ∧
    (∀ i c, esp_entry(i, c, Q) → ∃ X R K,
    Smem_d(c, X, R) ∧ ep_source_sat_l(ω, ω, K, X, R)) ∧
    (∀ i c X R, esp_entry(i, c, Q) → eb_pair(c, X, R) →
    shd_le(X, ω)) ∧
    it_embedding_sat_l(ω, α, Q, G, a, A, S, P)⟫

theorem wi_state_sat_l {d} (η : Env M d) (ω α T Q G a A S P : Term d) :
    Formula.satisfies η (wi_state_m ω α T Q G a A S P) ↔
      Wi_state_d (kp_pair_l (ZF.modelsKP hZF)) (ω.eval η) (α.eval η) (T.eval η) (Q.eval η) (G.eval η) (a.eval η) (A.eval η) (S.eval η) (P.eval η) := by
  simp only [wi_state_read_l hZF, Wi_state_native_d]
  exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c, d⟩, e⟩, fun h => ⟨h.diagram, h.linear, h.sources, h.count, h.returns⟩⟩

set_predicate Wi_keep_native_d / wi_keep_m (Q G P Q' G' P') in M satisfies wi_keep_read_l :=
  ⟪(∀ i c, esp_entry(i, c, Q) → esp_entry(i, c, Q')) ∧
    (∀ i j f, It_map_d(G, i, j, f) → It_map_d(G', i, j, f)) ∧
    (∀ i f, esp_entry(i, f, P) → esp_entry(i, f, P'))⟫

theorem wi_keep_sat_l (hE : Extensional M) {d} (η : Env M d) (Q G P Q' G' P' : Term d) :
    Formula.satisfies η (wi_keep_m Q G P Q' G' P') ↔
      Wi_keep_d (Q.eval η) (G.eval η) (P.eval η) (Q'.eval η) (G'.eval η) (P'.eval η) := by
  simp (disch := assumption) only [wi_keep_read_l, Wi_keep_native_d, Wi_keep_d]

set_predicate Wi_at_native_d / wi_at_m (H i T Q G P) in M satisfies wi_at_read_l :=
  ⟪∃ s, esp_entry(i, s, H) ∧ Rd_quad_d(s, T, Q, G, P)⟫

theorem wi_at_sat_l (hE : Extensional M) {d} (η : Env M d) (H i T Q G P : Term d) :
    Formula.satisfies η (wi_at_m H i T Q G P) ↔ Wi_at_d (H.eval η) (i.eval η) (T.eval η) (Q.eval η) (G.eval η) (P.eval η) := by
  simp (disch := assumption) only [wi_at_read_l, Wi_at_native_d, Wi_at_d]

set_predicate Wi_past_native_d / wi_past_m (H Q G P) in M satisfies wi_past_read_l :=
  ⟪∀ i U Q' G' P', wi_at_sat_l(H, i, U, Q', G', P') → wi_keep_sat_l(Q', G', P', Q, G, P)⟫

theorem wi_past_sat_l (hE : Extensional M) {d} (η : Env M d) (H Q G P : Term d) :
    Formula.satisfies η (wi_past_m H Q G P) ↔ Wi_past_d (H.eval η) (Q.eval η) (G.eval η) (P.eval η) := by
  simp (disch := assumption) only [wi_past_read_l, Wi_past_native_d, Wi_past_d]

set_predicate Wi_history_native_d / wi_history_m (ω a A S α D H) in M using hZF, hZF.1 satisfies wi_history_read_l :=
  ⟪Fn0_d(α, D, H) ∧
    (∀ i s, esp_entry(i, s, H) → ∃ β T Q G P, KP.succ0_sat_l(β, i) ∧
    Rd_quad_d(s, T, Q, G, P) ∧ wi_state_sat_l(ω, β, T, Q, G, a, A, S, P)) ∧
    (∀ i j T Q G P U Q' G' P', i ∈ j → wi_at_sat_l(H, i, T, Q, G, P) →
    wi_at_sat_l(H, j, U, Q', G', P') → wi_keep_sat_l(Q, G, P, Q', G', P'))⟫

theorem wi_history_sat_l {d} (η : Env M d) (ω a A S α D H : Term d) :
    Formula.satisfies η (wi_history_m ω a A S α D H) ↔
      Wi_history_d hZF (ω.eval η) (a.eval η) (A.eval η) (S.eval η) (α.eval η) (D.eval η) (H.eval η) := by
  simp only [wi_history_read_l hZF, Wi_history_native_d]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a, b, c⟩, fun h => ⟨h.function, h.rows, h.past⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 相邻保持给出整列历史相容性

对实际一阶公式作内部自然数归纳。证明覆盖内部全部自然数，
不把外部标准有限链或外部任意谓词归纳代替内部 ω 运行。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

theorem wi_chain_past_l {ω D H : M.Domain} (hw : M.IsOmega ω) (fn : Fn0_d ω D H)
    (rows : ∀ i s, Rd_entry_d i s H → ∃ T Q G P, Rd_quad_d s T Q G P)
    (step : ∀ i j T Q G P U Q' G' P', M.SuccessorOf j i →
      Wi_at_d H i T Q G P → Wi_at_d H j U Q' G' P' → Wi_keep_d Q G P Q' G' P') :
    ∀ i j T Q G P U Q' G' P', M.mem i j →
      Wi_at_d H i T Q G P → Wi_at_d H j U Q' G' P' → Wi_keep_d Q G P Q' G' P' := by
  let φ : UnarySchema 1 := { code := closedₛ set[2] ⟪∀ i T Q G P U Q' G' P', i ∈ ⌜(.bound 0 : Term 2)⌝ₛ →
    ⌜wi_at_m⌝ₚ(⌜(.bound 1 : Term 2)⌝ₛ,i,T,Q,G,P) →
    ⌜wi_at_m⌝ₚ(⌜(.bound 1 : Term 2)⌝ₛ,⌜(.bound 0 : Term 2)⌝ₛ,U,Q',G',P') →
    ⌜wi_keep_m⌝ₚ(Q,G,P,Q',G',P')⟫ }
  let ρ : Env M 1 := ⟨fun _ => H,fun _ => H⟩
  have read j : φ.denote ρ j ↔ ∀ i T Q G P U Q' G' P', M.mem i j →
      Wi_at_d H i T Q G P → Wi_at_d H j U Q' G' P' → Wi_keep_d Q G P Q' G' P' := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      Formula.satisfies_mem_iff,wi_at_sat_l hZF.1,wi_keep_sat_l hZF.1,Definitional.Term.eval_weaken]
    rfl
  have all := hw.induction (fun j => φ.denote ρ j) (ZF.separation_exists_d hZF φ ρ ω)
    (fun z empty => (read z).mpr (fun i _ _ _ _ _ _ _ _ hi => (empty i hi).elim)) (by
      intro k hk ih j succ
      apply (read j).mpr
      intro i T Q G P U Q' G' P' hij first last
      obtain_dep ⟨s,_,ks⟩ := (fn0_function_l (ZF.modelsKP hZF) fn).2.2 k hk
      obtain_dep ⟨V,Q₀,G₀,P₀,quad⟩ := rows k s ks
      have mid : Wi_at_d H k V Q₀ G₀ P₀ := ⟨s,ks,quad⟩
      have tail := step k j V Q₀ G₀ P₀ U Q' G' P' succ mid last
      rcases (succ i).mp hij with lt | eq
      · exact ((read k).mp ih i T Q G P V Q₀ G₀ P₀ lt first mid).trans_l tail
      · have eq := hZF.1.eq_of_same_members i k eq
        subst i
        obtain_dep ⟨s',ks',quad'⟩ := first
        have eq := (fn0_function_l (ZF.modelsKP hZF) fn).1.2 k s' s ks' ks
        subst s'
        obtain_dep ⟨rfl,rfl,rfl,rfl⟩ := quad'.unique_l quad
        exact tail)
  intro i j T Q G P U Q' G' P' hij first last
  obtain_dep ⟨s,js,quad⟩ := last
  exact (read j).mp (all j (fn.bound_l js).1) i T Q G P U Q' G' P' hij first ⟨s,js,quad⟩

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 实际良基树枝证书的公式层
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

set_predicate It_wf_branch_native_d / it_wf_branch_m (ω α T Q G B) in M using hZF, hZF.1, I satisfies it_wf_branch_read_l :=
  ⟪it_branch_sat_l(α, T, B) ∧
    (∃ L A p H R q c C V,
    (∀ i j, esp_entry(i, j, L) ↔ i ∈ B ∧ j ∈ B ∧
    esp_entry(i, j, T)) ∧
    it_system_sat_l(B, L, Q, G, A, p, H, R) ∧
    di_elementary_sat_l(ω, L, A, p, H, R) ∧
    di_limit_sat_l(A, p, H, R, q, C, V) ∧
    Smdl_d(c, C, V) ∧
    Wf_rel_d(C, V))⟫

theorem it_wf_branch_sat_l {d} (η : Env M d) (ω α T Q G B : Term d) :
    Formula.satisfies η (it_wf_branch_m ω α T Q G B) ↔
      It_wf_branch_d hZF (ω.eval η) (α.eval η) (T.eval η) (Q.eval η) (G.eval η) (B.eval η) := by
  simp only [it_wf_branch_read_l hZF, It_wf_branch_native_d, It_wf_branch_d]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 原弱迭代应答的精确公式

公式只陈述所选枝、实际极限及历史保持；不把应答存在性加入合法性定义。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)

set_predicate Wi_tree_native_d / wi_tree_m (t T Q G E L) in M satisfies wi_tree_read_l :=
  ⟪∃ p, eb_pair(p, E, L) ∧ Rd_quad_d(t, T, Q, G, p)⟫

theorem wi_tree_sat_l (hE : Extensional M) {d} (η : Env M d) (t T Q G E L : Term d) :
    Formula.satisfies η (wi_tree_m t T Q G E L) ↔
      Wi_tree_d (t.eval η) (T.eval η) (Q.eval η) (G.eval η) (E.eval η) (L.eval η) := by
  simp (disch := assumption) only [wi_tree_read_l, Wi_tree_native_d, Wi_tree_d]

set_predicate Wi_success_native_d / wi_success_m (ω α t B Q G) in M using hZF, hZF.1 satisfies wi_success_read_l :=
  ⟪∃ ξ T₀ Q₀ G₀ E₀ L₀ c N W F j, KP.succ0_sat_l(α, ξ) ∧ wi_tree_sat_l(t, T₀, Q₀, G₀, E₀, L₀) ∧
    esp_entry(α, c, Q) ∧ it_branch_sat_l(ω, T₀, B) ∧
    wi_limit_sat_l(ω, B, Q₀, G₀, c, N, W, F) ∧ It_map_d(G, ξ, α, j) ∧
    (∀ o, Formula.satisfies_isEmpty_iff(o) → esp_entry(o, j, F))⟫

theorem wi_success_sat_l {d} (η : Env M d) (ω α t B Q G : Term d) :
    Formula.satisfies η (wi_success_m ω α t B Q G) ↔
      Wi_success_d hZF (ω.eval η) (α.eval η) (t.eval η) (B.eval η) (Q.eval η) (G.eval η) := by
  simp only [wi_success_read_l hZF, Wi_success_native_d, Wi_success_d]

set_predicate Wi_continuous_native_d / wi_continuous_m (ω a A S α H Q' G') in M using hZF, hZF.1 satisfies wi_continuous_read_l :=
  ⟪∃ T Q G P c N W F, wi_state_sat_l(ω, α, T, Q, G, a, A, S, P) ∧
    wi_past_sat_l(H, Q, G, P) ∧ esp_entry(α, c, Q') ∧
    wi_limit_sat_l(ω, α, Q, G, c, N, W, F) ∧
    (∀ i j, i ∈ α → (It_map_d(G', i, α, j) ↔ esp_entry(i, j, F)))⟫

theorem wi_continuous_sat_l {d} (η : Env M d) (ω a A S α H Q' G' : Term d) :
    Formula.satisfies η (wi_continuous_m ω a A S α H Q' G') ↔
      Wi_continuous_d hZF (ω.eval η) (a.eval η) (A.eval η) (S.eval η) (α.eval η) (H.eval η) (Q'.eval η) (G'.eval η) := by
  simp only [wi_continuous_read_l hZF, Wi_continuous_native_d, Wi_continuous_d]

/-! 强连续应答的公式层，保留返回树、规范极限及目标枝良基证书。 -/
set_predicate Wi_continuous_tree_native_d / wi_continuous_tree_m (ω a A S α H Q' G') in M using hZF, hZF.1 satisfies wi_continuous_tree_read_l :=
  ⟪∃ T Q G P c N W F,
    wi_state_sat_l(ω, α, T, Q, G, a, A, S, P) ∧
    wi_past_sat_l(H, Q, G, P) ∧
    esp_entry(α, c, Q') ∧
    wi_limit_sat_l(ω, α, Q, G, c, N, W, F) ∧
    wi_limit_tree_sat_l(ω, α, T, Q, G, c, N, W, F) ∧
    it_wf_branch_sat_l(ω, α, T, Q, G, α) ∧
    (∀ i j, i ∈ α →
    (It_map_d(G', i, α, j) ↔ esp_entry(i, j, F)))⟫

theorem wi_continuous_tree_sat_l {d} (η : Env M d) (ω a A S α H Q' G' : Term d) :
    Formula.satisfies η (wi_continuous_tree_m ω a A S α H Q' G') ↔
      Wi_continuous_tree_d hZF (ω.eval η) (a.eval η) (A.eval η) (S.eval η)
        (α.eval η) (H.eval η) (Q'.eval η) (G'.eval η) := by
  simp only [wi_continuous_tree_read_l hZF, Wi_continuous_tree_native_d, Wi_continuous_tree_d]

set_predicate Wi_answer_native_d / wi_answer_m (ω a A S o s₀ α H t B s) in M using hZF, hZF.1 satisfies wi_answer_read_l :=
  ⟪∃ β T Q G P, KP.succ0_sat_l(β, α) ∧ Rd_quad_d(s, T, Q, G, P) ∧
    wi_state_sat_l(ω, β, T, Q, G, a, A, S, P) ∧ wi_past_sat_l(H, Q, G, P) ∧
    ((esp_eq(α, o) ∧ esp_eq(B, o) ∧ esp_eq(s, s₀)) ∨ wi_success_sat_l(ω, α, t, B, Q, G) ∨
    (Formula.satisfies_isLimitOrdinal_iff(α) ∧ esp_eq(B, o) ∧ wi_continuous_sat_l(ω, a, A, S, α, H, Q, G)))⟫

theorem wi_answer_sat_l {d} (η : Env M d) (ω a A S o s₀ α H t B s : Term d) :
    Formula.satisfies η (wi_answer_m ω a A S o s₀ α H t B s) ↔ Wi_answer_d hZF
      (ω.eval η) (a.eval η) (A.eval η) (S.eval η) (o.eval η) (s₀.eval η) (α.eval η) (H.eval η) (t.eval η) (B.eval η) (s.eval η) := by
  simp only [wi_answer_read_l hZF, Wi_answer_native_d, Wi_answer_d]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 强成功回答的公式层
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable (hZF : M.Models ZF)

 noncomputable def wi_success_tree_m {d} (ω α t B Q G : Term d) : Formula 1 d := set[d] ⟪
  ∃ ξ T₀ Q₀ G₀ E₀ L₀ c N W F j,
    ⌜KP.succ0_m⌝ₚ(⌜α⌝ₛ,ξ) ∧
    ⌜wi_tree_m⌝ₚ(⌜t⌝ₛ,T₀,Q₀,G₀,E₀,L₀) ∧
    ⌜rd_entry0_m⌝ₚ(⌜α⌝ₛ,c,⌜Q⌝ₛ) ∧
    ⌜it_branch_m⌝ₚ(⌜ω⌝ₛ,T₀,⌜B⌝ₛ) ∧
    ⌜it_wf_branch_m⌝ₚ(⌜ω⌝ₛ,⌜ω⌝ₛ,T₀,Q₀,G₀,⌜B⌝ₛ) ∧
    ⌜wi_limit_m⌝ₚ(⌜ω⌝ₛ,⌜B⌝ₛ,Q₀,G₀,c,N,W,F) ∧
    ⌜wi_limit_tree_m⌝ₚ(⌜ω⌝ₛ,⌜B⌝ₛ,T₀,Q₀,G₀,c,N,W,F) ∧
    ⌜it_map_m⌝ₚ(⌜G⌝ₛ,ξ,⌜α⌝ₛ,j) ∧
    (∀ o, ⌜Formula.isEmpty⌝ₚ(o) → ⌜rd_entry0_m⌝ₚ(o,j,F))⟫
derive_free_closed wi_success_tree_m

theorem wi_success_tree_sat_l {d} (η : Env M d) (ω α t B Q G : Term d) :
    Formula.satisfies η (wi_success_tree_m ω α t B Q G) ↔
      Wi_success_tree_d hZF (ω.eval η) (α.eval η) (t.eval η) (B.eval η)
        (Q.eval η) (G.eval η) := by
  simp only [wi_success_tree_m, Wi_success_tree_d, Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_imp_iff, Formula.satisfies_isEmpty_iff,
    KP.succ0_sat_l hZF.1, wi_tree_sat_l hZF.1, rd_entry0_sat_l hZF.1,
    it_branch_sat_l hZF.1, it_wf_branch_sat_l hZF, wi_limit_sat_l hZF, wi_limit_tree_sat_l hZF,
    it_map_sat_l hZF.1, Definitional.Term.eval_weaken,
    Definitional.Term.eval_newest]

end YesMetaZFC.SetTheory.LargeCardinal

/-! ## 强迭代应答的总公式

把后继成功枝与连续极限枝统一到同一强证书关系中，供强请求及选择器直接调用。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal

open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable (hZF : M.Models ZF)

set_predicate Wi_answer_tree_native_d / wi_answer_tree_m (ω a A S o s₀ α H t B s) in M using hZF, hZF.1 satisfies wi_answer_tree_read_l :=
  ⟪∃ β T Q G P,
    KP.succ0_sat_l(β, α) ∧
    Rd_quad_d(s, T, Q, G, P) ∧
    wi_state_sat_l(ω, β, T, Q, G, a, A, S, P) ∧
    wi_past_sat_l(H, Q, G, P) ∧
    ((esp_eq(α, o) ∧ esp_eq(B, o) ∧ esp_eq(s, s₀)) ∨
    wi_success_tree_sat_l(ω, α, t, B, Q, G) ∨
    (Formula.satisfies_isLimitOrdinal_iff(α) ∧ esp_eq(B, o) ∧
    wi_continuous_tree_sat_l(ω, a, A, S, α, H, Q, G)))⟫

theorem wi_answer_tree_sat_l {d} (η : Env M d) (ω a A S o s₀ α H t B s : Term d) :
    Formula.satisfies η (wi_answer_tree_m ω a A S o s₀ α H t B s) ↔
      Wi_answer_tree_d hZF
        (ω.eval η) (a.eval η) (A.eval η) (S.eval η) (o.eval η) (s₀.eval η)
        (α.eval η) (H.eval η) (t.eval η) (B.eval η) (s.eval η) := by
  simp only [wi_answer_tree_read_l hZF, Wi_answer_tree_native_d, Wi_answer_tree_d]

end YesMetaZFC.SetTheory.LargeCardinal
