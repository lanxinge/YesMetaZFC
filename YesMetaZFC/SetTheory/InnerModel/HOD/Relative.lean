import YesMetaZFC.SetTheory.InnerModel.OD.RelativeClosure
import YesMetaZFC.SetTheory.InnerModel.HOD.Definition
import YesMetaZFC.Model.SetTheory.ProjectBounded
import YesMetaZFC.SetTheory.KP.Ordinal
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # HOD[A] 与 HOD(A) 的实际传递类

两者都以全部成员属于相应参数可定义类的传递容器为见证。遗传闭性和秩切片
由分离构造，后者将提供全收集所需的内部见证集合。
-/
namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Ha_d (k : Bool) (A x : M.Domain) : Prop :=
  ∃ T, M.TransitiveSet T ∧ M.mem x T ∧ ∀ y, M.mem y T → Oa_d k A y
noncomputable abbrev Hb_d (A x : M.Domain) := Ha_d false A x
noncomputable abbrev Hp_d (A x : M.Domain) := Ha_d true A x

variable (hE : Extensional M) (k : Bool) in
set_predicate existing Ha_d / ha_m (A x) in M using hE satisfies ha_read_l :=
  ⟪∃ T, Formula.satisfies_isTransitive_iff(T) ∧ x ∈ T ∧ (∀ y ∈ T, Oa_d[k] (A, y))⟫
@[simp] theoremₛ ha_closed_l {d} (k : Bool) (A x : Term d) (hA : A.freeSupport = []) (hx : x.freeSupport = []) :
    (ha_m k A x).FreeClosed := by simp -implicitDefEqProofs [ha_m, Definitional.Formula.FreeClosed, hA, hx]

theoremₛ ha_sat_l (hE : Extensional M) .. (ρ : Env M d) (k A x) :
    Formula.satisfies ρ (ha_m k A x) ↔ Ha_d k (A.eval ρ) (x.eval ρ) :=
  ha_read_l hE k ρ A x

theoremₛ ha_oa_l {k A x} (h : Ha_d (M := M) k A x) : Oa_d k A x := h.elim fun _ h => h.2.2 x h.2.1
theoremₛ ha_trans_l {k A x y} (h) (hy : M.mem y x) : Ha_d k A y := by
  obtain_dep ⟨T, ht, hx, ho⟩ := h
  exact ⟨T, ht, ht x hx y hy, ho⟩

theoremₛ hb_of_hod_l (hZF : M.Models ZF) (A : M.Domain) {x} (h : Hod_d x) : Hb_d A x := by
  obtain_dep ⟨T, ht, hx, ho⟩ := h
  exact ⟨T, ht, hx, fun y hy => oa_bracket_l.mpr (ob_of_od_l hZF A (ho y hy))⟩

/-- 序数参数不改变遗传序数可定义类。 -/
theoremₛ hb_ordinal_parameter_l (hZF) {A x} (hA : M.IsOrdinal A) :
    Hb_d A x ↔ Hod_d x := by
  refine ⟨?_, hb_of_hod_l hZF A⟩
  rintro ⟨T, ht, hx, ho⟩
  exact ⟨T, ht, hx, fun y hy => (ob_ordinal_parameter_l hZF hA).mp (oa_bracket_l.mp (ho y hy))⟩

theoremₛ ha_ordinal_l (hZF k A) {x} (hx : M.IsOrdinal x) : Ha_d k A x := by
  obtain_dep ⟨s, hs, hxs⟩ := KP.ordinal_successor_l (ZF.modelsKP hZF) hx
  exact ⟨s, hs.transitive, hxs.predecessor_mem, fun y hy => oa_ordinal_l hZF k A (hs.mem hy)⟩

/-- 可定义集合的成员已遗传可定义时，分离出一个遗传容器即可。 -/
theoremₛ ha_of_members_l (hZF) {k A x} (hx : Oa_d (M := M) k A x)
    (hm : ∀ y, M.mem y x → Ha_d k A y) : Ha_d k A x := by
  obtain_dep ⟨a, V, hv, hxm⟩ := ZF.v_cover_l (kp_pair_l (ZF.modelsKP hZF)) hZF x
  have ht := v_transitive_l (kp_pair_l (ZF.modelsKP hZF)) hv
  obtainₛ T, hT := ⟪y ∈ V | (y = x ∨ ha_sat_l[k] (A, y))⟫
  refine ⟨T, ?_, (hT x).mpr ⟨hxm, Or.inl rfl⟩, fun y hy =>
    ((hT y).mp hy).2.elim (fun he => he.symm ▸ hx) ha_oa_l⟩
  intro y hy z hz
  obtain ⟨hyV, hy⟩ := (hT y).mp hy
  exact (hT z).mpr ⟨ht y hyV z hz, Or.inr (hy.elim (fun he => hm z (he ▸ hz)) (fun h => ha_trans_l h hz))⟩

noncomputable def ha_cut_s (k : Bool) : UnarySchema 2 := {
  code := closedₛ .existsE (.conj (v_m kpair_convention_l (.bound 2) .newest) (.forallE (.iff (.mem .newest (.bound 2))
    (.conj (.mem .newest (.bound 1)) (ha_m k (.bound 4) .newest))))) }

theoremₛ ha_cut_l (hZF k A) {a V}
    (hV : V_d (kp_pair_l (ZF.modelsKP hZF)) a V) :
    ∃ S, Ha_d k A S ∧ ∀ y, M.mem y S ↔ M.mem y V ∧ Ha_d k A y := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  obtainₛ S, hS := ⟪y ∈ V | ha_sat_l[k] (A, y)⟫
  let ρ : Env M 2 := ⟨Fin.cases a (fun _ => A), fun _ => A⟩
  have sat Y : (ha_cut_s k).denote ρ Y ↔ ∃ W, V_d I a W ∧ ∀ y, M.mem y Y ↔ M.mem y W ∧ Ha_d k A y := by
    simp only [ha_cut_s, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      v_sat_l I hZF.1, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, ha_sat_l hZF.1]
    rfl
  have hs : Oa_d k A S := by
    apply oa_unique_l hZF k A (ha_cut_s k) ρ
      (Fin.cases (oa_ordinal_l hZF k A (v_ordinal_l I hV)) (fun _ => oa_parameter_l hZF k A))
    intro Y
    refine (sat Y).trans ⟨?_, fun he => he.symm ▸ ⟨V, hV, hS⟩⟩
    rintro ⟨W, hw, hy⟩
    have eq := ZF.v_unique_l I hZF hw hV; subst W
    exact hZF.1.eq_of_same_members Y S (fun y => (hy y).trans (hS y).symm)
  exact ⟨S, ha_of_members_l hZF hs (fun y hy => ((hS y).mp hy).2), hS⟩

noncomputable def ha_model_l (hZF : M.Models ZF) (k : Bool) (A : M.Domain) : Structure.{u} where
  Domain := {x : M.Domain // Ha_d k A x}
  nonempty := by
    obtainₛ e, he := ⟪∅[M]⟫
    exact ⟨⟨e, ha_ordinal_l hZF k A (Structure.IsOrdinal.of_no_members he)⟩⟩
  mem x y := M.mem x.val y.val

theoremₛ ha_model_ext_l (hZF k A) : Extensional (ha_model_l hZF k A) := by
  refine ⟨fun x y h => Subtype.ext (hZF.1.eq_of_same_members x.val y.val (fun z => ?_))⟩
  exact ⟨fun hz => (h ⟨z, ha_trans_l x.property hz⟩).mp hz, fun hz => (h ⟨z, ha_trans_l y.property hz⟩).mpr hz⟩

theoremₛ ha_model_delta_l (hZF k A) {n}
    {φ} (hφ : φ.IsDelta0) (ρ : Env (ha_model_l hZF k A) n) :
    Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l Subtype.val ρ) φ :=
  delta0_image_l (M := ha_model_l hZF k A) (N := M) Subtype.val (fun _ _ h => Subtype.ext h)
    (fun x y => ⟨fun h => ⟨⟨y, ha_trans_l x.property h⟩, h, rfl⟩, fun ⟨_, h, he⟩ => he ▸ h⟩) hφ ρ

end YesMetaZFC.SetTheory.InnerModel
