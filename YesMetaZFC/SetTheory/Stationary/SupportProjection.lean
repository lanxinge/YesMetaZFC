import YesMetaZFC.SetTheory.FunctionConstruction
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Separation
import YesMetaZFC.Tactic.Witness.Standard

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

theoremₛ sp_inter_exists_l (hKP : M.Models KP) (X z : M.Domain) : ∃ t, Sp_inter_d X z t :=
  KP.intersection_exists_d hKP z X

theoremₛ Sp_inter_d.unique_l (hE : Extensional M) {X z t s : M.Domain}
    (h : Sp_inter_d X z t) (g : Sp_inter_d X z s) : t = s :=
  hE.eq_of_same_members t s (fun x => (h x).trans (g x).symm)

theoremₛ Sp_inter_d.comp_l {X Y z s t} (sub : M.MemberSubset X Y)
    (h : Sp_inter_d Y z s) (g : Sp_inter_d X s t) : Sp_inter_d X z t := by
  intro x
  rw [g x, h x]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, sub x h.2⟩, h.2⟩⟩

theoremₛ Sp_inter_d.restrict_l {X Y z s t} (sub)
    (h : Sp_inter_d Y z s) (g : Sp_inter_d X z t) : Sp_inter_d X s t := by
  intro x
  rw [g x, h x]
  exact ⟨fun h => ⟨⟨h.1, sub x h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- Q 上的投影及精确图方程；构造时 P=P(X)、Q=P(Y)。 -/
structure Sp_projection_d (X P Q f : M.Domain) : Prop where
  function : M.IsSetFunctionFromTo I f Q P
  graph : ∀ z t, M.PairMember I z t f ↔ M.mem z Q ∧ Sp_inter_d X z t

theoremₛ sp_projection_exists_l (hZF : M.Models ZF) {X P}
    (hP : M.IsPowerSetOf P X) (Q : M.Domain) : ∃ f, Sp_projection_d I X P Q f := by
  obtainₛ f, hf, graph := ⟪z ∈ Q ↦ t ∈ P | Sp_inter_d(X, z, t)⟫
  case total => exact fun z _ => sp_inter_exists_l (ZF.modelsKP hZF) X z
  case unique => exact fun _ _ _ _ h k => h.unique_l hZF.1 k
  case bound => exact fun _ t _ h => (hP t).mpr fun x hx => ((h x).mp hx).2
  exact ⟨f, hf, graph⟩

/-- 任意两个地面支撑都有实际幂集及投影，不给调用者留下存在性参数。 -/
theoremₛ sp_projection_space_l (hZF) (X Y : M.Domain) :
    ∃ P Q f, M.IsPowerSetOf P X ∧ M.IsPowerSetOf Q Y ∧ Sp_projection_d I X P Q f := by
  obtainₛ P, hP := ⟪𝒫(X)⟫
  obtainₛ Q, hQ := ⟪𝒫(Y)⟫
  obtain_dep ⟨f, hf⟩ := sp_projection_exists_l I hZF hP Q
  exact_pack ⟨P, Q, f, hP, hQ, hf⟩

theoremₛ Sp_projection_d.unique_l (hE) {X P Q f g}
    (h : Sp_projection_d I X P Q f) (k : Sp_projection_d I X P Q g) : f = g :=
  h.function.1.1.eq_of_pairMember_iff hE k.function.1.1 (fun z t => (h.graph z t).trans (k.graph z t).symm)

theoremₛ Sp_projection_d.identity_l (hE) {X P f}
    (hP) (h : Sp_projection_d I X P P f) :
    ∀ z t, M.PairMember I z t f ↔ M.mem z P ∧ z = t := by
  intro z t
  rw [h.graph z t]
  apply and_congr_right
  intro hz
  have cap : Sp_inter_d X z z := fun x => ⟨fun hx => ⟨hx, (hP z).mp hz x hx⟩, And.left⟩
  exact ⟨fun ht => cap.unique_l hE ht, fun he => he ▸ cap⟩

/-- 向包含较小支撑的较大支撑投影时，每个小支撑子集都由自身取到。 -/
theoremₛ Sp_projection_d.onto_l {X Y P Q f} (hP) (hQ : M.IsPowerSetOf Q Y)
    (sub) (h : Sp_projection_d I X P Q f) :
    ∀ t, M.mem t P → ∃ z, M.mem z Q ∧ M.PairMember I z t f := by
  intro t ht
  have htx := (hP t).mp ht
  have htQ := (hQ t).mpr (fun x hx => sub x (htx x hx))
  exact ⟨t, htQ, (h.graph t t).mpr ⟨htQ, fun x => ⟨fun hx => ⟨hx, htx x hx⟩, And.left⟩⟩⟩

/-- 三个实际投影满足精确复合方程；只需 X⊆Y。 -/
theoremₛ Sp_projection_d.comp_l (hE) {X Y P Q V f g h}
    (sub) (hf : Sp_projection_d I X P Q f)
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

theoremₛ sp_lift_exists_l (hZF) (X Q A : M.Domain) : ∃ B, Sp_lift_d X Q A B := by
  obtainₛ B, hB := ⟪z ∈ Q | ∃ y ∈ A, Sp_inter_d(X, z, y)⟫
  exact ⟨B, hB⟩

theoremₛ Sp_lift_d.unique_l (hE) {X Q A B C}
    (h : Sp_lift_d (M := M) X Q A B) (g : Sp_lift_d X Q A C) : B = C :=
  hE.eq_of_same_members B C (fun z => (h z).trans (g z).symm)

theoremₛ Sp_lift_d.value_l (hE) {X Q A B z t}
    (h : Sp_lift_d (M := M) X Q A B) (hz : M.mem z Q) (ht : Sp_inter_d X z t) :
    M.mem z B ↔ M.mem t A := by
  refine ⟨?_, fun ha => (h z).mpr ⟨hz, t, ha, ht⟩⟩
  intro hzB
  obtain_dep ⟨_, s, hs, cap⟩ := (h z).mp hzB
  exact cap.unique_l hE ht ▸ hs

/-- 拉回一次或沿中间支撑分两次拉回给出同一个集合。 -/
theoremₛ Sp_lift_d.comp_l (hKP) {X Y Q V A B C}
    (hQ sub h) (g : Sp_lift_d Y V B C) : Sp_lift_d X V A C := by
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
theoremₛ Sp_projection_d.restrict_l (hZF) {X P Q f A B}
    (h : Sp_projection_d I X P Q f) (lift : Sp_lift_d X Q A B) :
    ∃ g, M.IsSetFunctionFromTo I g B A ∧
      ∀ z t, M.PairMember I z t g ↔ M.mem z B ∧ Sp_inter_d X z t := by
  obtainₛ g, hg := ⟪f ↾ B⟫ using I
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
theoremₛ sp_condition_projection_l (hZF) (X A B : M.Domain)
    (total : ∀ z, M.mem z B → ∃ t, M.mem t A ∧ Sp_inter_d X z t) :
    ∃ g, M.IsSetFunctionFromTo I g B A ∧
      ∀ z t, M.PairMember I z t g ↔ M.mem z B ∧ Sp_inter_d X z t := by
  obtainₛ g, hg, graph := ⟪z ∈ B ↦ t ∈ A | Sp_inter_d(X, z, t)⟫ using I
  case unique => exact fun z _ s t hs ht => hs.unique_l hZF.1 ht
  case bound =>
    intro z t hz ht
    obtain_dep ⟨s, hs, cap⟩ := total z hz
    exact cap.unique_l hZF.1 ht ▸ hs
  exact ⟨g, hg, graph⟩

end YesMetaZFC.SetTheory.Stationary
