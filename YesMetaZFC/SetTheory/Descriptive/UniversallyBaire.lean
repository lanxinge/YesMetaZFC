import YesMetaZFC.SetTheory.Topology.Basic
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
open scoped YesMetaZFC.Tactic.Slim

/-! # 模型内部的泛 Baire 集

源空间没有分离性、紧性或可数基的限制。第一纲的覆盖列由模型自己的 ω 编号。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Topology
universe u
variable {M : Structure.{u}}

set_predicate Tp_nwd_d / tp_nwd_m (X τ N) in M :=
  ⟪N ⊆ X ∧ ∀ U ∈ τ, (∃ x ∈ U, ¬ ⊥) →
    ∃ V ∈ τ, (∃ y ∈ V, ¬ ⊥) ∧ V ⊆ U ∧ ∀ y ∈ V, y ∉ N⟫

theoremₛ tp_nwd_delta_l {d} (X τ N : Term d) : (tp_nwd_m X τ N).IsDelta0 :=
  .conj (.atom _ _ _) (.forallMem _ (.imp (.existsMem _ (.neg .falsum))
    (.existsMem _ (.conj (.existsMem _ (.neg .falsum))
      (.conj (.atom _ _ _) (.forallMem _ (.neg (.mem _ _))))))))

set_predicate Tp_meager_d / tp_meager_m (ω X τ S) in M :=
  ⟪S ⊆ X ∧ ∃ D F, fn0_sat_l(ω, D, F) ∧ (∀ N ∈ D, Tp_nwd_d(X, τ, N)) ∧
    ∀ x ∈ S, ∃ m ∈ ω, ∃ N ∈ D, rd_entry0_sat_l(m, N, F) ∧ x ∈ N⟫

set_predicate Tp_bp_d / tp_bp_m (ω X τ E) in M :=
  ⟪E ⊆ X ∧ ∃ O ∈ τ, ∃ S, (∀ x, ((x ∈ E ∧ x ∉ O) ∨ (x ∈ O ∧ x ∉ E)) → x ∈ S) ∧
    Tp_meager_d(ω, X, τ, S)⟫

variable (I : kpair_convention_l.Interpretation M) in
/-- 指定的是内部 Baire 空间的柱拓扑。 -/
set_predicate Ds_baire_top_d / ds_baire_top_m (ω B τ) in M using I :=
  ⟪∃ S, Fseq_space_d(ω, ω, S) ∧ ∀ U, U ∈ τ ↔ Open_d(S, B, U)⟫

structure Ub_top_d (hZF : M.Models ZF) (ω B τ A : M.Domain) : Prop where
  baire : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B
  top_baire : Top_d B τ
  sub : M.MemberSubset A B
  pullback : ∀ X σ f E, Top_d X σ →
    Tp_cont_d (kp_pair_l (ZF.modelsKP hZF)) X B σ τ f →
    (∀ x, M.mem x E ↔ M.mem x X ∧ ∃ y, M.mem y A ∧ Rd_entry_d x y f) →
    Tp_bp_d ω X σ E

/-- 任意开集都是泛 Baire 的。连续原像本身就是所需开集，例外集取空。 -/
theoremₛ ub_open_top_l (hZF : M.Models ZF) {ω B τ A}
    (space : Baire_d (kp_pair_l (ZF.modelsKP hZF)) ω B) (top : Top_d B τ)
    (ha : M.mem A τ) : Ub_top_d hZF ω B τ A := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  refine ⟨space,top,top.1 A ha,?_⟩
  intro X σ f E source cont pre
  obtain ⟨U,hu,eq⟩ := cont.2 A ha
  have same : E = U := hZF.1.eq_of_same_members E U fun x =>
    (pre x).trans ⟨fun h => (eq x).mpr h.2,fun h => ⟨source.1 U hu x h,(eq x).mp h⟩⟩
  subst U
  obtain ⟨o,ho,_⟩ := source.2.2.1
  letₛ D := ⟪{o}⟫
  have od := (hD o).mpr rfl
  obtainₛ F,fn,_ := ⟪ω ↦ o⟫ using I via od
  refine ⟨source.1 E hu,E,hu,o,?_,fun y h => (ho y h).elim,
    D,F,fn0_of_function_l (ZF.modelsKP hZF) fn,?_,fun y h => (ho y h).elim⟩
  · rintro x (⟨h,n⟩ | ⟨h,n⟩) <;> exact (n h).elim
  · intro N hn
    have e := (hD N).mp hn
    subst N
    exact ⟨fun x hx => (ho x hx).elim,fun V hv ne => ⟨V,hv,ne,fun _ h => h,fun x _ => ho x⟩⟩

theoremₛ ub_empty_l (hZF : M.Models ZF) {ω A} (hw : M.IsOmega ω) (empty : ∀ x, ¬ M.mem x A) :
    let I := kp_pair_l (ZF.modelsKP hZF)
    ∃ B τ, Ds_baire_top_d I ω B τ ∧ Ub_top_d hZF ω B τ A := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtain ⟨B,space⟩ := baire_exists_l I hZF hw
  obtain ⟨S,seq⟩ := ZF.fseq_space_exists_l I hZF hw ω
  obtain ⟨τ,top,opens⟩ := ds_topology_l I hZF hw space.2 seq
  obtain ⟨o,ho,openO⟩ := top.2.2.1
  have eq := hZF.1.eq_of_empty_l empty ho
  exact ⟨B,τ,⟨S,seq,opens⟩,ub_open_top_l hZF space top (eq.symm ▸ openO)⟩

/-! ## 纯隶属语言中的泛 Baire 谓词 -/
variable (J : kpair_convention_l.Interpretation M) in
set_predicate Ub_top_fields_d / ub_top_m (ω B τ A) in M using J satisfies ub_top_read_l :=
  ⟪Baire_d(ω, B) ∧ top_sat_l(B, τ) ∧ A ⊆ B ∧ ∀ X σ f E,
    top_sat_l(X, σ) → Tp_cont_d(X, B, σ, τ, f) →
    (∀ x, x ∈ E ↔ x ∈ X ∧ ∃ y ∈ A, Rd_entry_d(x, y, f)) → Tp_bp_d(ω, X, σ, E)⟫

theoremₛ ub_top_sat_l (hZF : M.Models ZF) {d} (ρ : Env M d) (ω B τ A : Term d) :
    Formula.satisfies ρ (ub_top_m ω B τ A) ↔ Ub_top_d hZF (ω.eval ρ) (B.eval ρ) (τ.eval ρ) (A.eval ρ) := by
  rw [ub_top_read_l (kp_pair_l (ZF.modelsKP hZF)) hZF.1]
  exact ⟨fun ⟨base,top,sub,pre⟩ => ⟨base,top,sub,pre⟩,fun h => ⟨h.baire,h.top_baire,h.sub,h.pullback⟩⟩

variable (hZF : M.Models ZF) in
/-- Γ∞ 中的成员资格。实数族和柱拓扑由对象语言中的量词绑定。 -/
set_predicate Gamma_infty_d / gamma_infty_m (A) in M using (kp_pair_l (ZF.modelsKP hZF)), hZF.1, hZF :=
  ⟪∃ ω B τ, Ds_baire_top_d(ω, B, τ) ∧ ub_top_sat_l(ω, B, τ, A)⟫

end YesMetaZFC.SetTheory.Descriptive
