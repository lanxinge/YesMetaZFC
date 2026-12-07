import YesMetaZFC.Model.Arithmetic.RCA0.IdealModel
import YesMetaZFC.Model.Arithmetic.RCA0.ScottCoding
import YesMetaZFC.Model.Arithmetic.ACA0.OmegaTree
import YesMetaZFC.Model.Arithmetic.RCA0.ComputableComprehension

section _merged_0_ScottModel
/-! # 图灵理想的 ω 模型与 Scott 路径条件

比较两种真实树码。由堆码转向 Scott 树时核对整段前缀，
由 Scott 树转向堆码时直接查询同一串方向位的规范码。两次转换均相对于原树可计算。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.Recursive.Oracle Logic.Arithmetic.BinaryWord
open Logic.Arithmetic.ACA0.Tree PA.Scott ACA0.Tree ScottCoding
set_option autoImplicit false
variable {S : (Nat → Bool) → Prop} (hI : Ideal_d S)
local_alias "𝒩" => ideal_l hI

theorem scott_wkl_iff_m : Scott_d S ↔ Theory.Models 𝒩 Logic.Arithmetic.WKL0.theory_m := by
  constructor
  · intro hS
    apply Theory.models_insert.mpr
    refine ⟨wkl_iff_m.mpr ?_, ideal_models_m hI⟩
    intro T inf
    obtain_dep ⟨X, hx, ex⟩ := T.property
    have htree := hI.down_m X (checked_l X) hx (checked_rec_m X)
    have levels := (omega_inf_m (C := Family_d S) (hC := hI.nonempty_m) T).mp inf
    obtain_dep ⟨r, hr, path⟩ := hS.path_m _ htree (checked_prefix_m X) (by
      intro n
      obtain_dep ⟨f, hf⟩ := levels n
      exact ⟨path_l f n, path_length f n, (checked_path_m X f n).mpr (fun k hk => (ex _).mp (hf k hk))⟩)
    let B : Z2.set_l 𝒩 := ⟨fun i => r i = true, r, hr, fun _ => Iff.rfl⟩
    refine ⟨B, (omega_path_m (C := Family_d S) (hC := hI.nonempty_m) T B r (fun _ => Iff.rfl)).mpr ?_⟩
    intro n
    exact (ex _).mpr ((checked_path_m X r n).mp (path n) n (Nat.le_refl _))
  · intro hW
    refine ⟨hI, ?_⟩
    intro X hx pref inf
    let Y (a : Nat) := X (packed_l a)
    have hy : S Y := hI.down_m X Y hx (query_m X packed_rec_m)
    let T : Z2.set_l 𝒩 := ⟨fun i => Y i = true, Y, hy, fun _ => Iff.rfl⟩
    have ht : Inf_d T (root_l 𝒩) := by
      apply (omega_inf_m (C := Family_d S) (hC := hI.nonempty_m) T).mpr
      intro n
      obtain ⟨l, rfl, hl⟩ := inf n
      obtain_dep ⟨f, ef⟩ := list_path_m l
      refine ⟨f, fun k hk => ?_⟩
      change X (packed_l (word_l f k)) = true
      rw [packed_word_m, ← path_take f hk, ← ef]
      exact pref l hl k
    have hw := wkl_iff_m.mp (hW wkl_m (.inl rfl))
    obtain_dep ⟨B, hB⟩ := hw T ht
    obtain_dep ⟨r, hr, er⟩ := B.property
    have h := (omega_path_m (C := Family_d S) (hC := hI.nonempty_m) T B r er).mp hB
    refine ⟨r, hr, fun n => ?_⟩
    simpa only [T, Y, packed_word_m] using h n

end YesMetaZFC.Model.Arithmetic.RCA0
end _merged_0_ScottModel

section _merged_1_OmegaClassification
/-! # RCA₀ 与 WKL₀ 的 ω 模型分类

任取非空布尔实数族。偶奇分支用有界公式取有限并，正反计算证书用 Δ⁰₁ 理解取
图灵归约的结果。因此图灵理想闭包恰好刻画 RCA₀，加入 Scott 路径条件恰好刻画 WKL₀。
-/
namespace YesMetaZFC.Model.Arithmetic.RCA0
open Logic FirstOrder Logic.Arithmetic.RCA0 Logic.Arithmetic.Recursive.Oracle
set_option autoImplicit false
local_alias "τ" => Logic.Arithmetic.Z2.signature_m
local_alias "N" => Logic.Arithmetic.Z2.sort_m.num
local_alias "S" => Logic.Arithmetic.Z2.sort_m.set
variable {C : (Nat → Prop) → Prop} {hC : Nonempty {P // C P}}
local_alias "𝒩" => Z2.set_structure_l standard_m C hC

private noncomputable def join_form_m : OpenFormula τ [N,S,S] :=
  let n : Term τ [] [N,S,S] N := .fvar .here
  let k : Term τ [N] [N,S,S] N := .bvar .here
  let d := Logic.Arithmetic.Z2.add_m k k
  ex_lt_m (Logic.Arithmetic.Z2.succ_m n) (.disj
    (.conj (.equal d (n.weakenBound N)) (Logic.Arithmetic.Z2.mem_m k (.fvar (.there .here))))
    (.conj (.equal (Logic.Arithmetic.Z2.succ_m d) (n.weakenBound N)) (Logic.Arithmetic.Z2.mem_m k (.fvar (.there (.there .here))))))

private theorem join_bound_m : Bounded_m join_form_m :=
  .ex _ (.disj (.conj (.eq _ _) (.mem _ _)) (.conj (.eq _ _) (.mem _ _)))

theorem join_set_m (hR : Theory.Models 𝒩 theory_m) {X Y : Nat → Bool} (A B : Z2.set_l 𝒩)
    (hA : ∀ i, A.val i ↔ X i = true) (hB : ∀ i, B.val i ↔ Y i = true) : C (fun i => join_l X Y i = true) := by
  let η := ((Env.empty (M := 𝒩)).pushFree B).pushFree A
  have e (n : Nat) : join_form_m.satisfies (η.pushFree (show Z2.num_l 𝒩 from n)) ↔ join_l X Y n = true := by
    simp only [join_form_m, ex_lt_sat_m, Formula.satisfies]
    change (∃ k : Nat, k < n+1 ∧ ((k+k=n ∧ A.val k) ∨ (k+k+1=n ∧ B.val k))) ↔ _
    constructor
    · rintro ⟨k, _, ⟨hk, h⟩ | ⟨hk, h⟩⟩
      · rw [join_l, ite_eq_left (show n%2=0 by omega), show n/2=k by omega]
        exact (hA _).mp h
      · rw [join_l, ite_eq_right (show n%2≠0 by omega), show n/2=k by omega]
        exact (hB _).mp h
    · intro h
      refine ⟨n/2, by omega, ?_⟩
      by_cases hz : n%2=0
      · exact Or.inl ⟨by omega, (hA _).mpr (by simpa only [join_l, ite_eq_left hz] using h)⟩
      · exact Or.inr ⟨by omega, (hB _).mpr (by simpa only [join_l, ite_eq_right hz] using h)⟩
  exact delta_set_m hR η (.bounded join_bound_m) (.bounded join_bound_m) e e

variable {F : (Nat → Bool) → Prop}

/-- 无需预设可计算闭包或可数性，RCA₀ 的 ω 模型恰为图灵理想。 -/
theorem omega_rca_iff_m (hF : ∃ X, F X) : Theory.Models (omega_l hF) theory_m ↔ Ideal_d F := by
  refine ⟨fun hR => ?_, ideal_models_m⟩
  let asSet := real_set_l hF
  refine ⟨hF, fun X Y hx hy => (family_real_m _).mp ?_, fun X Y hx h => (family_real_m _).mp ?_⟩
  · exact join_set_m hR (asSet X hx) (asSet Y hy) (fun _ => Iff.rfl) (fun _ => Iff.rfl)
  · exact reduction_set_m hR (asSet X hx) (fun _ => Iff.rfl) h

/-- 同一非空实数族满足 WKL₀，当且仅当它是 Scott 集。 -/
theorem omega_wkl_iff_m (hF : ∃ X, F X) :
    Theory.Models (omega_l hF) Logic.Arithmetic.WKL0.theory_m ↔ PA.Scott.Scott_d F := by
  constructor
  · intro hW
    have hI := (omega_rca_iff_m hF).mp (fun φ hφ => hW φ (.inr hφ))
    exact (scott_wkl_iff_m hI).mpr hW
  · intro hS
    exact (scott_wkl_iff_m hS.toIdeal_d).mp hS

end YesMetaZFC.Model.Arithmetic.RCA0
end _merged_1_OmegaClassification
