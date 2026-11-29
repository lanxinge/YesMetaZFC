import YesMetaZFC.SetTheory.LargeCardinal.Extender.SetCode
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Truncation
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModel

/-! # 正规性在子集一致的源之间传递

正规性只测试施加源中的 κ 值代表。有限列图编码证明这些代表属于原来
的所属模型，因此跨模型施加保留实际正规性，而不额外假设正规性操作。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate En_source_d / en_source_m (ω κ L X F) in M :=
  ⟪∀ n a U D f i α A, n ∈ ω → Fn0_d(n, L, a) → esp_entry(a, U, F) →
    Ep_space_d(κ, n, D) → f ∈ X → Fn0_d(D, κ, f) →
    esp_entry(i, α, a) → A ∈ U →
    (∀ s ∈ A, ∀ x y, esp_entry(s, x, f) → esp_entry(i, y, s) → x ∈ y) →
    ∃ m b V β B, m ∈ ω ∧ Formula.satisfies_isSuccessor_iff(m, n) ∧ Fn0_d(m, L, b) ∧ a ⊆ b ∧
    esp_entry(n, β, b) ∧ β ∈ α ∧ esp_entry(b, V, F) ∧ B ∈ V ∧
    (∀ s ∈ B, En_graph_d(n, κ, A, f, s))⟫

theorem En_normal_d.source_l {ω κ L F : M.Domain} (h : En_normal_d ω κ L F) (X : M.Domain) :
    En_source_d ω κ L X F := fun n a U D f i α A hn ha hu hd _ => h n a U D f i α A hn ha hu hd

theorem En_source_d.transfer_l (hZF : M.Models ZF) {ω κ K N R K' X S L F : M.Domain}
    (h : En_source_d ω κ L N F) (owner : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K N R)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP hZF)) ω κ K' X S) (subsets : Ea_subset_d ω κ X N) : En_source_d ω κ L X F := by
  intro n a U D f i α A hn ha hu hd hf hfn
  exact h n a U D f i α A hn ha hu hd
    (subsets.function_l hZF source owner hn hd hf hfn) hfn

end YesMetaZFC.SetTheory.LargeCardinal
