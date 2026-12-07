import YesMetaZFC.Model.Forcing.Proper.Master.Syntax
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # 将局部稠密要求扩充为全局稠密集

在 p 以下保留原稠密集，并加入所有与 p 不相容的正条件。
包含 p 的滤子命中这个全局稠密集时，只能命中原要求。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
private set_predicate Gd_refine_d / gd_refine_m (B R z p D q) in M :=
  ⟪¬ Formula.satisfies_extensionalEq_iff_eq(q,z) ∧
    (¬ (∃ r ∈ B, ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) ∧ rd_entry0_sat_l(r,q,R) ∧ rd_entry0_sat_l(r,p,R)) ∨
      (rd_entry0_sat_l(q,p,R) ∧ q ∈ D))⟫

theorem dense_globalize_kp_l (kp : M.Models KP) {B R z p D : M.Domain} (O : Cond_order_d M B R z)
    (hp : M.mem p B) (dense : Dense_d M B R z (fun q => M.mem q D) p) :
    ∃ E, Dense_set_d M B R z E ∧ ∀ q, M.mem q E ↔ M.mem q B ∧ q ≠ z ∧
      (¬ Cmp_d M B R z q p ∨ Entry_d M q p R ∧ M.mem q D) := by
  let ρ : Env M 5 := ⟨fun i => [B,R,z,p,D].get i,fun _ => B⟩
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ gd_refine_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ .conj (.neg (.atom _ _ _)) (.disj (.neg (.existsMem _ (.conj (.neg (.atom _ _ _))
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))) (.conj (rd_entry0_delta_l ..) (.mem _ _))) }
  have sat q : φ.toUnarySchema.denote ρ q ↔ q ≠ z ∧ (¬ Cmp_d M B R z q p ∨ Entry_d M q p R ∧ M.mem q D) := by
    have same : (∃ r, M.mem r B ∧ r ≠ z ∧ Entry_d M r q R ∧ Entry_d M r p R) ↔ Cmp_d M B R z q p :=
      ⟨fun ⟨r,hr,nz,rq,rp⟩ => ⟨r,⟨hr,nz,rq⟩,rp⟩,fun ⟨r,rq,rp⟩ => ⟨r,rq.1,rq.2.1,rq.2.2,rp⟩⟩
    have read : φ.toUnarySchema.denote ρ q ↔ Gd_refine_d B R z p D q :=
      readₛ gd_refine_sat_l kp.1 (ρ.push q) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    exact read.trans (and_congr Iff.rfl (or_congr (not_congr same) Iff.rfl))
  obtain ⟨E,sep⟩ := KP.separation_exists_d kp φ ρ B
  have members q := (sep q).trans (and_congr_right fun _ => sat q)
  refine ⟨E,⟨fun q hq => ⟨((members q).mp hq).1,((members q).mp hq).2.1⟩,?_⟩,members⟩
  intro q hq nz
  rcases Classical.em (Cmp_d M B R z q p) with ⟨r,rq,rp⟩ | no
  · obtain_dep ⟨s,sr,sD⟩ := dense r ⟨rq.1,rq.2.1,rp⟩
    exact ⟨s,below_trans_l O hq sr rq,(members s).mpr ⟨sr.1,sr.2.1,
      Or.inr ⟨O.trans s r p sr.1 rq.1 hp sr.2.2 rp,sD⟩⟩⟩
  · exact ⟨q,below_refl_l O hq nz,(members q).mpr ⟨hq,nz,Or.inl no⟩⟩

include hZF

theorem dense_globalize_l {B R z p D : M.Domain} (O : Cond_order_d M B R z)
    (hp : M.mem p B) (dense : Dense_d M B R z (fun q => M.mem q D) p) :
    ∃ E, Dense_set_d M B R z E ∧ ∀ q, M.mem q E ↔ M.mem q B ∧ q ≠ z ∧
      (¬ Cmp_d M B R z q p ∨ Entry_d M q p R ∧ M.mem q D) :=
  dense_globalize_kp_l (ZF.modelsKP hZF) O hp dense

/-- 命中局部稠密集时同时留在指定泛型条件以下；不要求稠密集向下闭合。 -/
theorem Generic_d.meets_below_l {B R z p D : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M B R z) (generic : Generic_d M B R z G) (hp : G p)
    (dense : Dense_d M B R z (fun q => M.mem q D) p) :
    ∃ q, G q ∧ M.mem q D ∧ Entry_d M q p R := by
  obtain_dep ⟨E,global,read⟩ := dense_globalize_l hZF O (generic.proper p hp).1 dense
  obtain_dep ⟨q,hq,qE⟩ := generic.meets p hp E
    (fun r hr => global.2 r hr.1 hr.2.1)
  rcases ((read q).mp qE).2.2 with no | hit
  · obtain_dep ⟨r,hr,rq,rp⟩ := generic.directed q p hq hp
    exact (no ⟨r,⟨(generic.proper r hr).1,(generic.proper r hr).2,rq⟩,rp⟩).elim
  · exact ⟨q,hq,hit.2,hit.1⟩

/-- 地条件属于原泛型，当且仅当它与原泛型的每个条件相容。 -/
theorem Generic_d.mem_iff_compatible_l {B R z p : M.Domain} {G : M.Domain → Prop}
    (O : Cond_order_d M B R z) (generic : Generic_d M B R z G) (hp : M.mem p B) :
    G p ↔ ∀ q, G q → Cmp_d M B R z q p := by
  constructor
  · intro gp q gq
    obtain_dep ⟨r,gr,rq,rp⟩ := generic.directed q p gq gp
    exact ⟨r,⟨(generic.proper r gr).1,(generic.proper r gr).2,rq⟩,rp⟩
  · intro compatible
    obtain_dep ⟨D,dense,read⟩ := dense_globalize_l hZF O hp
      (fun q hq => ⟨q,below_refl_l O hq.1 hq.2.1,hq.1⟩)
    obtain ⟨a,ga⟩ := generic.inhabited
    obtain_dep ⟨q,gq,hq⟩ := generic.meets a ga D (fun r hr => dense.2 r hr.1 hr.2.1)
    rcases ((read q).mp hq).2.2 with no | below
    · exact (no (compatible q gq)).elim
    · exact generic.upward q p gq hp below.1

end YesMetaZFC.Model.Forcing.Internal
