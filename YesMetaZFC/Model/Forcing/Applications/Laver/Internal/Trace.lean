import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.ApproxFormula

/-! # 有限交解码在实际泛型商中的应用 -/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}}
local infix:50 " ⊑ " => M.MemberSubset

open InnerModel
variable (I : kpair_convention_l.Interpretation M) in
/-- 在使用本谓词的模型中计算有限性。 -/
set_predicate Lt_finite_d / lt_finite_m (ω r y) in M using I :=
  ⟪∃ A, (∀ k, k ∈ A ↔ k ∈ r ∧ k ∈ y) ∧ Finite_d(ω, A)⟫

variable {B R b κ X C p : M.Domain} {U : M.Domain → Prop}
variable {z : M.Models ZF} {e : M.Domain → Name_quot_l M B R B U}
local_alias "E" => extension_l M z B R B U
local_alias "K" => kpair_interpretation_l M z.1 (KP.exists_pair (ZF.modelsKP z))

variable {ω J F P A : M.Domain} {I : kpair_convention_l.Interpretation M}

namespace World
variable (W : World z B R U b e)
local_alias "K'" => InnerModel.kp_pair_l (ZF.modelsKP W.zf)
include W

/-- 对任意新的扩张子集，在地面正则不可数的定义域上，已经有一段
真前缀的成员读数不可能由任意一个地面集合给出。 -/
theoremₛ new_segment_l (L : View I ω J F B) (reg : M.IsRegularCardinal I κ) (wk : M.mem ω κ)
    {S : (E).Domain} (sub : (E).MemberSubset S (e κ)) (new : ¬∃ g, e g = S) :
    ∃ a, M.mem a κ ∧ ¬∃ g, ∀ i, M.mem i a → (M.mem i g ↔ e i ∈ S) := by
  apply Classical.byContradiction
  intro miss
  apply new
  apply W.subset_approx_l L sub
  intro d h c
  obtain ⟨b, hb, u⟩ := (ZF.small_subset_bounded_l I z reg h wk c).2.2
  obtain ⟨a, ha, l⟩ := reg.isLimitOrdinal.2.2 b hb
  have v : d ⊑ a := by
    intro i m
    rcases u i m with eq | lt
    · exact eq.symm ▸ l
    · exact (reg.isLimitOrdinal.1.mem ha).transitive b l i lt
  have found : ∃ g, ∀ i, M.mem i a → (M.mem i g ↔ e i ∈ S) :=
    Classical.byContradiction fun n => miss ⟨a, ha, n⟩
  obtain ⟨g, t⟩ := found
  exact ⟨g, fun i m => t i (v i m)⟩

/-- 原问题中的解码 S = {i | r ∩ Aᵢ 有限}。r 可为扩张中新出现的任意实数；
有限性以扩张的 ω 衡量，没有把 r 当作旧幂集的成员。 -/
theoremₛ trace_l (L : View I ω J F B) (reg : M.IsRegularCardinal I κ) (wk : M.mem ω κ)
    (fam : M.IsSetFunctionFromTo K A κ P) (pow : M.IsPowerSetOf P ω)
    (r : (E).Domain) :
    (E).IsOmega (e ω) ∧ ∃ S : (E).Domain, (E).MemberSubset S (e κ) ∧
      (∀ i y, Entry_d M i y A → (E).MemberSubset (e y) (e ω) ∧
        (e i ∈ S ↔ Lt_finite_d (K') (e ω) r (e y))) ∧
      ((¬∃ g, e g = S) → ∃ a, M.mem a κ ∧ ¬∃ g, ∀ i, M.mem i a → (M.mem i g ↔ e i ∈ S)) := by
  have z' := W.zf
  have hw := W.omega_l L.nat_l
  letₛ S := ⟪i ∈ (e κ) | ∃ y, entry_sat_l(i, y, ⌜e A⌝ₛ) ∧
    Lt_finite_d(⌜e ω⌝ₛ, r, y)⟫ using K' via z'
  have sub : (E).MemberSubset S (e κ) := fun i h => ((hS i).mp h).1
  refine ⟨hw, S, sub, ?_, W.new_segment_l L reg wk sub⟩
  intro i y g
  have hy := (pow y).mp (fam.output_mem_of_pairMember g)
  have fn : (E).IsSetFunctionFromTo (K') (e A) (e κ) (e P) :=
    image_function_l (N := E) e W.inj W.full fam
  refine ⟨?_, ?_⟩
  · intro x h
    obtain ⟨j, hj, rfl⟩ := (W.full _ _).mp h
    exact (W.member_l _ _).mp (hy j hj)
  · have edge := (W.entry_l i y A).mp g
    constructor
    · intro h
      obtain ⟨_, t, m, f⟩ := (hS _).mp h
      exact fn.1.2 (e i) t (e y) m edge ▸ f
    · exact fun h => (hS _).mpr ⟨fn.input_mem_of_pairMember edge, e y, edge, h⟩

end World

end YesMetaZFC.Model.Forcing.Internal.Laver
