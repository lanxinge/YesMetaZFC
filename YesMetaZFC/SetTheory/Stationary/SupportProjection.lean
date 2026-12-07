import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Separation
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 全塔支撑的实际投影图

所有集合及图都在同一地模型中构造。投影 z↦z∩X、投影复合、条件拉回及
限制到条件后的函数图只用集合运算，不涉及平稳性、测度或扩张中的全部子集。
-/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

set_predicate_rule st_entry := rd_entry_sat_l
set_predicate_rule st_fn0 := fn0_sat_l

set_predicate Sp_inter_d / sp_inter_m (X z t) in M :=
  ⟪∀ x, x ∈ t ↔ x ∈ z ∧ x ∈ X⟫

theorem sp_inter_exists_l (hKP : M.Models KP) (X z : M.Domain) : ∃ t, Sp_inter_d X z t :=
  KP.intersection_exists_d hKP z X

theorem Sp_inter_d.unique_l (hE : Extensional M) {X z t s : M.Domain}
    (h : Sp_inter_d X z t) (g : Sp_inter_d X z s) : t = s :=
  hE.eq_of_same_members t s (fun x => (h x).trans (g x).symm)

theorem Sp_inter_d.comp_l {X Y z s t} (sub : M.MemberSubset X Y)
    (h : Sp_inter_d Y z s) (g : Sp_inter_d X s t) : Sp_inter_d X z t := by
  intro x
  rw [g x, h x]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub x h.2⟩, h.2⟩⟩

theorem Sp_inter_d.restrict_l {X Y z s t} (sub : M.MemberSubset X Y)
    (h : Sp_inter_d Y z s) (g : Sp_inter_d X z t) : Sp_inter_d X s t := by
  intro x
  rw [g x, h x]
  exact ⟨fun h => ⟨⟨h.1, sub x h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Q 上的投影及精确图方程；构造时 P=P(X)、Q=P(Y)。 -/
structure Sp_projection_d (X P Q f : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I f Q P
  graph : ∀ z t, M.PairMember I z t f ↔ M.mem z Q ∧ Sp_inter_d X z t

theorem sp_projection_exists_l (hZF : M.Models ZF) {X P : M.Domain}
    (hP : M.IsPowerSetOf P X) (Q : M.Domain) : ∃ f, Sp_projection_d I X P Q f := by
  let φ : BinarySchema 1 := { code := closedₛ sp_inter_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  have read z t : φ.denote ρ z t ↔ Sp_inter_d X z t := by
    simp only [schema_eval, φ]
    exact sp_inter_sat_l ..
  obtain_dep ⟨f, hf, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := Q) (target := P)
    (fun z _ => (sp_inter_exists_l (ZF.modelsKP hZF) X z).imp fun t ht => (read z t).mpr ht)
    (fun z _ s t hs ht => ((read z s).mp hs).unique_l hZF.1 ((read z t).mp ht))
    (fun z t _ ht => (hP t).mpr (fun x hx => (((read z t).mp ht x).mp hx).2))
  exact ⟨f, hf, fun z t => (graph z t).trans (and_congr_right fun _ => read z t)⟩

/-- 任意两个地面支撑都有实际幂集及投影，不给调用者留下存在性参数。 -/
theorem sp_projection_space_l (hZF : M.Models ZF) (X Y : M.Domain) :
    ∃ P Q f, M.IsPowerSetOf P X ∧ M.IsPowerSetOf Q Y ∧ Sp_projection_d I X P Q f := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF X
  obtain_dep ⟨Q, hQ⟩ := ZF.exists_powerSet hZF Y
  obtain_dep ⟨f, hf⟩ := sp_projection_exists_l I hZF hP Q
  exact_pack ⟨P, Q, f, hP, hQ, hf⟩

theorem Sp_projection_d.unique_l (hE : Extensional M) {X P Q f g}
    (h : Sp_projection_d I X P Q f) (k : Sp_projection_d I X P Q g) : f = g :=
  h.function.1.1.eq_of_pairMember_iff hE k.function.1.1 (fun z t => (h.graph z t).trans (k.graph z t).symm)

theorem Sp_projection_d.identity_l (hE : Extensional M) {X P f}
    (hP : M.IsPowerSetOf P X) (h : Sp_projection_d I X P P f) :
    ∀ z t, M.PairMember I z t f ↔ M.mem z P ∧ z = t := by
  intro z t
  rw [h.graph z t]
  apply and_congr_right
  intro hz
  have cap : Sp_inter_d X z z := fun x => ⟨fun hx => ⟨hx, (hP z).mp hz x hx⟩, And.left⟩
  exact ⟨fun ht => cap.unique_l hE ht, fun he => he ▸ cap⟩

/-- 向包含较小支撑的较大支撑投影时，每个小支撑子集都由自身取到。 -/
theorem Sp_projection_d.onto_l {X Y P Q f} (hP : M.IsPowerSetOf P X) (hQ : M.IsPowerSetOf Q Y)
    (sub : M.MemberSubset X Y) (h : Sp_projection_d I X P Q f) :
    ∀ t, M.mem t P → ∃ z, M.mem z Q ∧ M.PairMember I z t f := by
  intro t ht
  have htx := (hP t).mp ht
  have htQ := (hQ t).mpr (fun x hx => sub x (htx x hx))
  exact ⟨t, htQ, (h.graph t t).mpr ⟨htQ, fun x => ⟨fun hx => ⟨hx, htx x hx⟩, And.left⟩⟩⟩

/-- 三个实际投影满足精确复合方程；只需 X⊆Y。 -/
theorem Sp_projection_d.comp_l (hE : Extensional M) {X Y P Q V f g h}
    (sub : M.MemberSubset X Y) (hf : Sp_projection_d I X P Q f)
    (hg : Sp_projection_d I Y Q V g) (hh : Sp_projection_d I X P V h) :
    ∀ z t, M.PairMember I z t h ↔ ∃ s, M.PairMember I z s g ∧ M.PairMember I s t f := by
  intro z t
  constructor
  · intro hzt
    obtain_dep ⟨s, hs, hzs⟩ := hg.function.2.2 z (hh.function.input_mem_of_pairMember hzt)
    obtain_dep ⟨v, _, hsv⟩ := hf.function.2.2 s hs
    have cap := Sp_inter_d.comp_l sub ((hg.graph z s).mp hzs).2 ((hf.graph s v).mp hsv).2
    have eq := cap.unique_l hE ((hh.graph z t).mp hzt).2
    exact ⟨s, hzs, eq ▸ hsv⟩
  · rintro ⟨s, hzs, hst⟩
    obtain_dep ⟨hz, hs⟩ := (hg.graph z s).mp hzs
    exact (hh.graph z t).mpr ⟨hz, hs.comp_l sub ((hf.graph s t).mp hst).2⟩

/-- 条件 A 沿投影的实际逆像，以交集方程直接表述。 -/
set_predicate Sp_lift_d / sp_lift_m (X Q A B) in M :=
  ⟪∀ z, z ∈ B ↔ z ∈ Q ∧ ∃ t, t ∈ A ∧ Sp_inter_d(X, z, t)⟫

theorem sp_lift_exists_l (hZF : M.Models ZF) (X Q A : M.Domain) : ∃ B, Sp_lift_d X Q A B := by
  let φ : UnarySchema 2 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 3)) (sp_inter_m (.bound 2) (.bound 1) .newest)) }
  obtain_dep ⟨B, hB⟩ := ZF.separation_exists_d hZF φ ⟨Fin.cases X (fun _ => A), fun _ => X⟩ Q
  refine ⟨B, fun z => (hB z).trans (and_congr_right fun _ => ?_)⟩
  simp only [schema_read, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, sp_inter_sat_l]
  rfl

theorem Sp_lift_d.unique_l (hE : Extensional M) {X Q A B C}
    (h : Sp_lift_d (M := M) X Q A B) (g : Sp_lift_d X Q A C) : B = C :=
  hE.eq_of_same_members B C (fun z => (h z).trans (g z).symm)

theorem Sp_lift_d.value_l (hE : Extensional M) {X Q A B z t}
    (h : Sp_lift_d (M := M) X Q A B) (hz : M.mem z Q) (ht : Sp_inter_d X z t) :
    M.mem z B ↔ M.mem t A := by
  refine ⟨?_, fun ha => (h z).mpr ⟨hz, t, ha, ht⟩⟩
  intro hzB
  obtain_dep ⟨_, s, hs, cap⟩ := (h z).mp hzB
  exact cap.unique_l hE ht ▸ hs

/-- 拉回一次或沿中间支撑分两次拉回给出同一个集合。 -/
theorem Sp_lift_d.comp_l (hKP : M.Models KP) {X Y Q V A B C}
    (hQ : M.IsPowerSetOf Q Y) (sub : M.MemberSubset X Y)
    (h : Sp_lift_d (M := M) X Q A B) (g : Sp_lift_d Y V B C) : Sp_lift_d X V A C := by
  intro z
  rw [g z]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨s, hs, cap⟩
    obtain_dep ⟨_, t, ht, cut⟩ := (h s).mp hs
    exact ⟨t, ht, cap.comp_l sub cut⟩
  · rintro ⟨t, ht, cap⟩
    obtain_dep ⟨s, hs⟩ := sp_inter_exists_l hKP Y z
    have hsQ := (hQ s).mpr (fun x hx => ((hs x).mp hx).2)
    exact ⟨s, (h s).mpr ⟨hsQ, t, ht, hs.restrict_l sub cap⟩, hs⟩

/-- 把完整幂集投影限制到实际拉回条件，得到该条件到原条件的函数图。 -/
theorem Sp_projection_d.restrict_l (hZF : M.Models ZF) {X P Q f A B}
    (h : Sp_projection_d I X P Q f) (lift : Sp_lift_d X Q A B) :
    ∃ g, M.IsSetFunctionFromTo I g B A ∧
      ∀ z t, M.PairMember I z t g ↔ M.mem z B ∧ Sp_inter_d X z t := by
  obtain_dep ⟨g, hg⟩ := ZF.exists_restriction hZF I f B
  have sub : M.MemberSubset B Q := fun z hz => ((lift z).mp hz).1
  have fn := hg.isSetFunctionFromTo h.function sub
  have spec z t : M.PairMember I z t g ↔ M.mem z B ∧ Sp_inter_d X z t :=
    (hg.2 z t).trans ⟨fun hzt => ⟨hzt.1, ((h.graph z t).mp hzt.2).2⟩,
      fun hzt => ⟨hzt.1, (h.graph z t).mpr ⟨sub z hzt.1, hzt.2⟩⟩⟩
  refine ⟨g, ⟨fn.1, fn.2.1, ?_⟩, spec⟩
  intro z hz
  obtain_dep ⟨t, _, hzt⟩ := fn.2.2 z hz
  exact ⟨t, (lift.value_l hZF.1 (sub z hz) ((spec z t).mp hzt).2).mp hz, hzt⟩

/-- 任意加强条件上的交迹已有取值时，唯一交集直接收集成实际函数图。 -/
theorem sp_condition_projection_l (hZF : M.Models ZF) (X A B : M.Domain)
    (total : ∀ z, M.mem z B → ∃ t, M.mem t A ∧ Sp_inter_d X z t) :
    ∃ g, M.IsSetFunctionFromTo I g B A ∧
      ∀ z t, M.PairMember I z t g ↔ M.mem z B ∧ Sp_inter_d X z t := by
  let φ : BinarySchema 1 := { code := closedₛ sp_inter_m (.bound 2) (.bound 1) .newest }
  let ρ : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  have read z t : φ.denote ρ z t ↔ Sp_inter_d X z t := by
    simp only [schema_eval, φ]
    exact sp_inter_sat_l ..
  obtain_dep ⟨g, hg, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (fun z hz => (total z hz).imp fun t ht => (read z t).mpr ht.2)
    (fun z _ s t hs ht => ((read z s).mp hs).unique_l hZF.1 ((read z t).mp ht))
    (fun z t hz ht => by
      obtain_dep ⟨s, hs, cap⟩ := total z hz
      exact cap.unique_l hZF.1 ((read z t).mp ht) ▸ hs)
  exact ⟨g, hg, fun z t => (graph z t).trans (and_congr_right fun _ => read z t)⟩

end YesMetaZFC.SetTheory.Stationary
