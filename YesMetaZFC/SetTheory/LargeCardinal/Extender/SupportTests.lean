import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportFilter
import YesMetaZFC.SetTheory.CountableChoice

/-! # 由外部可数支撑条件选出测试列
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}
variable {ω X e S d P i a b A n t F B L Q U ρ σ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

set_predicate Ew_test_d / ew_test_m (d L F Q i a P) in M using (Extensional M) :=
  ⟪∃ n U, Fn0_d(n,L,a) ∧ rd_entry0_sat_l(a,U,F) ∧ P ∈ U ∧
    ∀ e, Fn0_d(L,d,e) → ∀ t, Cp0_d(n,L,d,a,e,t) → t ∈ P → rd_entry0_sat_l(i,e,Q)⟫

include Z in
/-- 只用对象模型的 DC，逐项选出足以保证 Q 的支撑和正测试。
A、B 是外部可数列，单项测试属于作用段 X。 -/
theoremₛ Ew_source_d.tests_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (base : Ew_source_d k ω d L X F) (seq : Fseq_space_d I ω L S)
    (big : ∀ i, M.mem i ω → Ew_big_d ω d L F (fun e => Rd_entry_d i e Q)) :
    ∃ A B, Fn0_d ω S A ∧ Fn0_d ω X B ∧
      ∀ i a P, Rd_entry_d i a A → Rd_entry_d i P B → Ew_test_d d L F Q i a P := by
  let φ : BinarySchema 4 := {code := closedₛ set! (a i d L F Q)
    ⟪∃ P, ⌜ew_test_m⌝ₚ(d,L,F,Q,i,a,P)⟫}
  let ρ := envₛ[d,L,F,Q]
  have first i a : φ.denote ρ i a ↔ ∃ P, Ew_test_d d L F Q i a P := by
    simp only [φ,schema_read,Formula.satisfies_exists_iff,ew_test_sat_l Z.1]
    rfl
  haveₛ⟨A,fa,pick⟩ := dc_uniformize_formula_l Z φ ρ hw dc (X := S) (by
    intro i iw
    haveₛ⟨n,a,U,P,nw,inj,au,pu,hit⟩ := big i iw
    exact ⟨a,(seq a).mpr ⟨n,nw,fn0_function_l k inj.1⟩,
      (first i a).mpr ⟨P,n,U,inj.1,au,pu,hit⟩⟩)
  let ψ : BinarySchema 5 := {code := closedₛ set! (P i d L F Q A)
    ⟪∃ a, ⌜rd_entry0_m⌝ₚ(i,a,A) ∧ ⌜ew_test_m⌝ₚ(d,L,F,Q,i,a,P)⟫}
  let σ := envₛ[d,L,F,Q,A]
  have second i P : ψ.denote σ i P ↔ ∃ a, Rd_entry_d i a A ∧ Ew_test_d d L F Q i a P := by
    simp only [ψ,schema_read,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l Z.1,ew_test_sat_l Z.1]
    rfl
  haveₛ⟨B,fb,choice⟩ := dc_uniformize_formula_l Z ψ σ hw dc (X := X) (by
    intro i iw
    haveₛ⟨a,_,ia⟩ := fa.2.1 i iw
    haveₛ⟨P,hp⟩ := (first i a).mp (pick i a ia)
    haveₛ⟨_,_,_,au,pu,_⟩ := id hp
    exact ⟨P,base.inside au pu,(second i P).mpr ⟨a,ia,hp⟩⟩)
  refine ⟨A,B,fa,fb,fun i a P ia ip => ?_⟩
  haveₛ⟨b,ib,test⟩ := (second i P).mp (choice i P ip)
  exact (fn0_function_l k fa).1.2 i b a ib ia ▸ test

end YesMetaZFC.SetTheory.LargeCardinal
