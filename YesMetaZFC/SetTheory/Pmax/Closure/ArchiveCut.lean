import YesMetaZFC.SetTheory.Pmax.Condition.OrderHistoryCheck

/-! # 严格前段的四张限制表及共同量词界 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 新量词界只收集早期模型码、成员模型载体及其成员、关系、旧腿与滤子。 -/
set_predicate Cl_restrict_bound0_d / cl_restrict_bound0_m (β B T N G H x) in M using (Extensional M) :=
  ⟪(∃ i ∈ β, ∃ c ∈ B, ∃ A ∈ B, ∃ R ∈ B, rd_entry0_sat_l(i,c,N) ∧ Co_member0_d(c,A,R) ∧
      (Formula.satisfies_extensionalEq_iff_eq(x,c) ∨ Formula.satisfies_extensionalEq_iff_eq(x,A) ∨
        Formula.satisfies_extensionalEq_iff_eq(x,R) ∨ x ∈ A)) ∨
    (∃ p ∈ T, rd_entry0_sat_l(p,x,G)) ∨ (∃ i ∈ β, rd_entry0_sat_l(i,x,H))⟫

theorem cl_restrict_bound0_delta_l {n} (β B T N G H x : Term n) :
    (cl_restrict_bound0_m β B T N G H x).IsDelta0 := by
  refine .disj ?_ (.disj (.existsMem _ (rd_entry0_delta_l ..)) (.existsMem _ (rd_entry0_delta_l ..)))
  iterate 4 apply Formula.IsDelta0.existsMem
  exact .conj (rd_entry0_delta_l ..) (.conj (co_member0_delta_l ..)
    (.disj (.atom ..) (.disj (.atom ..) (.disj (.atom ..) (.mem ..)))))

/-- 原实际四张表的限制和较小的共同量词界。 -/
structure Cl_archive_cut_d (β B T N G H b t n g h : M.Domain) : Prop where
  order : Res0_d t T β β
  model : Res0_d n N β B
  arrows : Res0_d g G t B
  filters : Res0_d h H β B
  bound : ∀ x, M.mem x b ↔ M.mem x B ∧ Cl_restrict_bound0_d β B t N G H x
  model_read : ∀ i c, Rd_entry_d i c n ↔ M.mem i β ∧ Rd_entry_d i c N
  arrow_read : ∀ i j f, It_map0_d g i j f ↔ M.mem j β ∧ It_map0_d G i j f
  filter_read : ∀ i U, Rd_entry_d i U h ↔ M.mem i β ∧ Rd_entry_d i U H

/-- 限制操作保留原图的实际取值。 -/
theorem cl_restrict_entry_l {F A B r i x : M.Domain} (cut : Res0_d r F A B) :
    Rd_entry_d i x r ↔ M.mem i A ∧ M.mem x B ∧ Rd_entry_d i x F := by
  constructor
  · rintro ⟨p,tag,pr⟩
    obtain ⟨a,ha,b,hb,ab⟩ := cut.2.1 p pr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag ab
    exact ⟨ha,hb,p,tag,cut.1 p pr⟩
  · rintro ⟨ha,hb,ix⟩
    exact (cut.2.2 i ha x hb).mpr ix

end YesMetaZFC.SetTheory.Pmax
