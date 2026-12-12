import YesMetaZFC.SetTheory.InnerModel.Jensen.Hierarchy
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateClosure
import YesMetaZFC.Model.SetTheory.Sigma1Image

/-! # 内部 Jensen 层级 J[A]

沿用普通 J 的宏观索引。后继从 X∪{X} 取 Rudₐ 闭包，极限取前层的并。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v
variable {M : Structure.{u}}

private noncomputable def ja_unary_s (k : Rd_sym) : S1_binary 1 := S1_binary.of_delta0 {
  code := closedₛ rd_graph_m k (.bound 1) (.bound 1) (.bound 1) .newest
  delta0 := deltaₛ rd_graph_delta_l .. }

private theorem ja_unary_sat_l (h : M.Models KP) (k : Rd_sym) (ρ : Env M 1) (x y : M.Domain) :
    (ja_unary_s k).schema.denote ρ x y ↔ Rd_fun_d k x x x y := by
  rw [ja_unary_s, S1_binary.of_delta0_sat_l]
  exact readₛ rd_graph_sat_l h _ k _ _ _ _

def Ja_step_d (A X Y : M.Domain) : Prop := ∃ S, M.SuccessorOf S X ∧ Ra_closure_d A S Y

private noncomputable def ja_step_s : S1_binary 1 :=
  (S1_binary.of_delta0 {
    code := closedₛ KP.succ0_m .newest (.bound 1)
    delta0 := deltaₛ KP.succ0_delta_l .. }).comp ra_closure_s

private theorem ja_step_schema_l (h : M.Models KP) (ρ : Env M 1) (X Y : M.Domain) :
    ja_step_s.schema.denote ρ X Y ↔ Ja_step_d (ρ.bound 0) X Y := by
  rw [ja_step_s, S1_binary.comp_sat_l h]
  apply exists_congr; intro S
  rw [ra_closure_sat_l h.1, S1_binary.of_delta0_sat_l]
  exact and_congr (readₛ KP.succ0_sat_l h.1 _ _ _) Iff.rfl

noncomputable def ja_step_m {n} (A X Y : Term n) : Formula 1 n :=
  binary_pred_m ja_step_s.schema (fun _ => A) X Y

@[simp] theorem ja_step_m_freeClosed {n} (A X Y : Term n) (hA : A.freeSupport = [])
    (hX : X.freeSupport = []) (hY : Y.freeSupport = []) : (ja_step_m A X Y).FreeClosed := by
  balance [binary_pred_closed_l]

theorem ja_step_sat_l (h : M.Models KP) {n} (ρ : Env M n) (A X Y : Term n) :
    Formula.satisfies ρ (ja_step_m A X Y) ↔ Ja_step_d (A.eval ρ) (X.eval ρ) (Y.eval ρ) :=
  (binary_pred_sat_l ..).trans (ja_step_schema_l h _ _ _)

theorem ja_step_exists_l (K : M.Models KPi) (A X : M.Domain) : ∃ Y, Ja_step_d A X Y := by
  let h := (KPi.models_iff_l.mp K).1
  obtain ⟨S, hs⟩ := KP.exists_insert h X X
  obtain ⟨Y, hy⟩ := ra_closure_exists_l K A S
  exact ⟨Y, S, fun t => (hs t).trans (or_congr_right
    ⟨fun he => he ▸ (fun _ => Iff.rfl), h.1.eq_of_same_members _ _⟩), hy⟩

theorem ja_step_unique_l (K : M.Models KPi) {A X Y Z : M.Domain}
    (hy : Ja_step_d A X Y) (hz : Ja_step_d A X Z) : Y = Z := by
  obtain_dep ⟨S, hs, hy⟩ := hy
  obtain_dep ⟨T, ht, hz⟩ := hz
  have e := Structure.SuccessorOf.eq (KPi.models_iff_l.mp K).1.1 hs ht; subst T
  exact ra_closure_unique_l K hy hz

theorem ja_step_spec_l (K : M.Models KPi) {A X Y : M.Domain} (hy : Ja_step_d A X Y) :
    Ra_closed_d A Y ∧ M.MemberSubset X Y ∧ M.mem X Y := by
  obtain_dep ⟨S, hs, hy⟩ := hy
  have hy := ra_closure_spec_l K hy
  exact ⟨hy.1, fun t ht => hy.2.1 t ((hs t).mpr (Or.inl ht)), hy.2.1 X hs.predecessor_mem⟩

theorem ja_step_trans_l (K : M.Models KPi) {A X Y : M.Domain}
    (hx : M.TransitiveSet X) (hy : Ja_step_d A X Y) : M.TransitiveSet Y := by
  obtain_dep ⟨S, hs, hy⟩ := hy
  apply ra_closure_trans_l K ?_ hy
  intro a ha b hb
  apply (hs b).mpr; apply Or.inl
  exact ((hs a).mp ha).elim (fun ha => hx a ha b hb)
    (fun he => (KPi.models_iff_l.mp K).1.1.eq_of_same_members a X he ▸ hb)

theorem ja_step_le_l (K : M.Models KPi) {A X Y V : M.Domain}
    (hxy : M.MemberSubset X Y) (hx : M.mem X Y) (hc : Ra_closed_d A Y)
    (hv : Ja_step_d A X V) : M.MemberSubset V Y := by
  obtain_dep ⟨S, hs, hv⟩ := hv
  apply (ra_closure_spec_l K hv).2.2 Y hc
  intro t ht
  exact ((hs t).mp ht).elim (hxy t)
    (fun he => (KPi.models_iff_l.mp K).1.1.eq_of_same_members t X he ▸ hx)

private def ja_env_l (A : M.Domain) : Env M 1 := ⟨fun _ => A, fun _ => A⟩

private noncomputable def ja_op_s : S1_binary 1 :=
  (ja_unary_s .range).comp (ja_step_s.image.comp (ja_unary_s .union))

private theorem ja_op_sat_l (K : M.Models KPi) (A F Y : M.Domain) :
    ja_op_s.schema.denote (ja_env_l A) F Y ↔ ∃ R P, Rd_fun_d .range F F F R ∧
      (∀ v, M.mem v P ↔ ∃ x, M.mem x R ∧ Ja_step_d A x v) ∧ Rd_fun_d .union P P P Y := by
  let h := (KPi.models_iff_l.mp K).1
  have im R P := S1_binary.image_sat_l h ja_step_s (ja_env_l A) R P
    (fun x _ => (ja_step_exists_l K A x).imp (fun y => (ja_step_schema_l h _ x y).mpr))
    (fun _ _ _ _ hy hz => ja_step_unique_l K ((ja_step_schema_l h ..).mp hy) ((ja_step_schema_l h ..).mp hz))
  simp only [ja_op_s, S1_binary.comp_sat_l h, ja_unary_sat_l h, im, ja_step_schema_l h]
  exact ⟨fun ⟨R, hr, P, hp, hy⟩ => ⟨R, P, hr, hp, hy⟩, fun ⟨R, P, hr, hp, hy⟩ => ⟨R, hr, P, hp, hy⟩⟩

private theorem ja_op_total_l (K : M.Models KPi) (A F : M.Domain) :
    ∃ Y, ja_op_s.schema.denote (ja_env_l A) F Y := by
  let h := (KPi.models_iff_l.mp K).1
  obtain ⟨R, hr⟩ := rd_fun_exists_l h .range F F F
  obtain ⟨P, hp⟩ := KP.s1_image_l h ja_step_s (ja_env_l A) R
    (fun x _ => (ja_step_exists_l K A x).imp (fun y => (ja_step_schema_l h _ x y).mpr))
    (fun _ _ _ _ hy hz => ja_step_unique_l K ((ja_step_schema_l h ..).mp hy) ((ja_step_schema_l h ..).mp hz))
  obtain ⟨Y, hy⟩ := rd_fun_exists_l h .union P P P
  exact ⟨Y, (ja_op_sat_l K A F Y).mpr ⟨R, P, hr, by simpa only [ja_step_schema_l h, ja_env_l] using hp, hy⟩⟩

private theorem ja_op_det_l (K : M.Models KPi) (A F Y Z : M.Domain)
    (hy : ja_op_s.schema.denote (ja_env_l A) F Y) (hz : ja_op_s.schema.denote (ja_env_l A) F Z) : Y = Z := by
  let h := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨R, P, hr, hp, hy⟩ := (ja_op_sat_l K A F Y).mp hy
  obtain_dep ⟨R', P', hr', hp', hz⟩ := (ja_op_sat_l K A F Z).mp hz
  have e := rd_fun_unique_l h.1 hr hr'; subst R'
  have e := h.1.eq_of_same_members P P' (fun t => (hp t).trans (hp' t).symm); subst P'
  exact rd_fun_unique_l h.1 hy hz

set_predicate Ja_value_d / ja_value_m (A a Y) in M :=
  ⟪binary_pred_anchor_l[(rc_value_s ja_op_s).schema] (constₛ(1,A), a, Y, A)⟫

theorem Ja_value_d.image_l {N : Structure.{v}} (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {A a Y : M.Domain} (h : Ja_value_d A a Y) : Ja_value_d (e A) (e a) (e Y) :=
  (rc_value_s ja_op_s).denote_image_l e inj full (ja_env_l A) h

theorem ja_value_exists_l (K : M.Models KPi) (A a : M.Domain) : ∃ Y, Ja_value_d A a Y := by
  obtain ⟨Y, hy⟩ := rc_value_exists_l K ja_op_s (ja_env_l A) (ja_op_total_l K A) (ja_op_det_l K A) a
  exact ⟨Y, (rc_value_sat_l (KPi.models_iff_l.mp K).1.1 ..).mpr hy⟩

theorem ja_value_unique_l (K : M.Models KPi) {A a X Y : M.Domain}
    (hx : Ja_value_d A a X) (hy : Ja_value_d A a Y) : X = Y :=
  rc_value_unique_l K ja_op_s (ja_env_l A) (ja_op_det_l K A)
    ((rc_value_sat_l (KPi.models_iff_l.mp K).1.1 ..).mp hx)
    ((rc_value_sat_l (KPi.models_iff_l.mp K).1.1 ..).mp hy)

theorem ja_value_equation_l (K : M.Models KPi) {A a Y : M.Domain} (hy : Ja_value_d A a Y) (t : M.Domain) :
    M.mem t Y ↔ ∃ b, M.mem b a ∧ ∃ X, Ja_value_d A b X ∧ ∃ Z, Ja_step_d A X Z ∧ M.mem t Z := by
  let h := (KPi.models_iff_l.mp K).1
  have val b X : (rc_value_s ja_op_s).schema.denote (ja_env_l A) b X ↔ Rc_value_d ja_op_s (ja_env_l A) b X :=
    rc_value_sat_l h.1 ja_op_s (ja_env_l A) b X
  obtain_dep ⟨F, _, hf, he⟩ := rc_value_equation_l K ja_op_s (ja_env_l A) (ja_op_det_l K A) ((val a Y).mp hy)
  obtain_dep ⟨R, P, hr, hp, hY⟩ := (ja_op_sat_l K A F Y).mp hf
  rw [hY t]
  change (∃ Z, M.mem Z P ∧ M.mem t Z) ↔ _
  constructor
  · rintro ⟨Z, hz, ht⟩
    obtain_dep ⟨X, hx, hs⟩ := (hp Z).mp hz
    obtain ⟨b, hb⟩ := (hr X).mp hx
    obtain ⟨hba, hX⟩ := (he b X).mp hb
    exact ⟨b, hba, X, (val b X).mpr hX, Z, hs, ht⟩
  · rintro ⟨b, hb, X, hx, Z, hs, ht⟩
    exact ⟨Z, (hp Z).mpr ⟨X, (hr X).mpr ⟨b, (he b X).mpr ⟨hb, (val b X).mp hx⟩⟩, hs⟩, ht⟩

theorem ja_value_mono_l (K : M.Models KPi) {A a b X Y : M.Domain} (hab : M.MemberSubset a b)
    (hx : Ja_value_d A a X) (hy : Ja_value_d A b Y) : M.MemberSubset X Y := by
  intro t ht
  obtain_dep ⟨c, hc, V, hv, Z, hz, ht⟩ := (ja_value_equation_l K hx t).mp ht
  exact (ja_value_equation_l K hy t).mpr ⟨c, hab c hc, V, hv, Z, hz, ht⟩

theorem ja_value_mem_l (K : M.Models KPi) {A a b X Y : M.Domain} (hab : M.mem a b)
    (hx : Ja_value_d A a X) (hy : Ja_value_d A b Y) : M.mem X Y := by
  obtain ⟨Z, hz⟩ := ja_step_exists_l K A X
  exact (ja_value_equation_l K hy X).mpr ⟨a, hab, X, hx, Z, hz, (ja_step_spec_l K hz).2.2⟩

theorem ja_value_closed_l (K : M.Models KPi) {A a Y : M.Domain} (oa : M.IsOrdinal a)
    (hy : Ja_value_d A a Y) : Ra_closed_d A Y := by
  have part (t : M.Domain) : M.mem t Y ↔ ∃ b, M.mem b a ∧ ∃ Z X, Ja_value_d A b X ∧
      Ja_step_d A X Z ∧ M.mem t Z := by
    exact (ja_value_equation_l K hy t).trans ⟨fun ⟨b, hb, X, hx, Z, hz, ht⟩ => ⟨b, hb, Z, X, hx, hz, ht⟩,
      fun ⟨b, hb, Z, X, hx, hz, ht⟩ => ⟨b, hb, X, hx, Z, hz, ht⟩⟩
  have merge {b c X Y' V W : M.Domain} (hb : M.mem b a) (hc : M.mem c a)
      (hx : Ja_value_d A b X) (hy' : Ja_value_d A c Y') (hv : Ja_step_d A X V) (hw : Ja_step_d A Y' W) :
      ∃ d, M.mem d a ∧ ∃ Z U, Ja_value_d A d U ∧ Ja_step_d A U Z ∧ M.MemberSubset V Z ∧ M.MemberSubset W Z := by
    let h := (KPi.models_iff_l.mp K).1
    rcases KP.ordinal_trichotomy_l h (oa.mem hb) (oa.mem hc) with rfl | hbc | hcb
    · have e := ja_value_unique_l K hy' hx; subst Y'
      exact ⟨b, hb, V, X, hx, hv, fun _ ht => ht, ja_step_unique_l K hw hv ▸ (fun _ ht => ht)⟩
    · have hX := ja_value_mem_l K hbc hx hy'
      have hXY := ja_value_mono_l K ((oa.mem hc).transitive _ hbc) hx hy'
      have s := ja_step_spec_l K hw
      exact ⟨c, hc, W, Y', hy', hw, ja_step_le_l K (fun t ht => s.2.1 t (hXY t ht)) (s.2.1 _ hX) s.1 hv,
        fun _ ht => ht⟩
    · have hY := ja_value_mem_l K hcb hy' hx
      have hYX := ja_value_mono_l K ((oa.mem hb).transitive _ hcb) hy' hx
      have s := ja_step_spec_l K hv
      exact ⟨b, hb, V, X, hx, hv, fun _ ht => ht,
        ja_step_le_l K (fun t ht => s.2.1 t (hYX t ht)) (s.2.1 _ hY) s.1 hw⟩
  constructor
  · intro k x y z hx hy' hz t ht
    obtain_dep ⟨b, hb, V, X, hX, hV, hx⟩ := (part x).mp hx
    obtain_dep ⟨c, hc, W, Y', hY, hW, hy'⟩ := (part y).mp hy'
    obtain_dep ⟨d, hd, P, Z, hZ, hP, hz⟩ := (part z).mp hz
    obtain_dep ⟨i, hi, Q, L, hL, hQ, hVQ, hWQ⟩ := merge hb hc hX hY hV hW
    obtain_dep ⟨j, hj, R, U, hU, hR, hQR, hPR⟩ := merge hi hd hL hZ hQ hP
    exact (part t).mpr ⟨j, hj, R, U, hU, hR, (ja_step_spec_l K hR).1.1 k x y z
      (hQR x (hVQ x hx)) (hQR y (hWQ y hy')) (hPR z hz) t ht⟩
  · intro x hx y hxy
    obtain_dep ⟨b, hb, Z, X, hX, hZ, hx⟩ := (part x).mp hx
    exact (part y).mpr ⟨b, hb, Z, X, hX, hZ, (ja_step_spec_l K hZ).1.2 x hx y hxy⟩

theorem ja_value_trans_l (K : M.Models KPi) {A a Y : M.Domain} (hy : Ja_value_d A a Y) : M.TransitiveSet Y := by
  obtain_dep ⟨h, hi⟩ := KPi.models_iff_l.mp K
  let φ : UnarySchema 1 := { code := closedₛ .forallE (.imp
    (ja_value_m (.bound 2) (.bound 1) .newest) (Formula.isTransitive .newest)) }
  have hφ b : φ.denote (ja_env_l A) b ↔ ∀ V, Ja_value_d A b V → M.TransitiveSet V := by
    simp only [schema_eval, φ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
      ja_value_sat_l, Formula.satisfies_isTransitive_iff]; rfl
  apply (hφ a).mp (hi φ (ja_env_l A) ?_ a) Y hy
  intro b ih
  apply (hφ b).mpr
  intro V hv t ht z hz
  obtain_dep ⟨c, hc, X, hx, Z, hs, ht⟩ := (ja_value_equation_l K hv t).mp ht
  exact (ja_value_equation_l K hv z).mpr
    ⟨c, hc, X, hx, Z, hs, ja_step_trans_l K ((hφ c).mp (ih c hc) X hx) hs t ht z hz⟩

theorem ja_zero_l (K : M.Models KPi) {A a Y : M.Domain}
    (ha : ∀ b, ¬ M.mem b a) (hy : Ja_value_d A a Y) : ∀ t, ¬ M.mem t Y := by
  intro t ht
  obtain_dep ⟨b, hb, _⟩ := (ja_value_equation_l K hy t).mp ht
  exact ha b hb

theorem ja_successor_l (K : M.Models KPi) {A a s X Y : M.Domain} (ha : M.IsOrdinal a)
    (hs : M.SuccessorOf s a) (hx : Ja_value_d A a X) (hy : Ja_value_d A s Y) : Ja_step_d A X Y := by
  let h := (KPi.models_iff_l.mp K).1
  obtain ⟨V, hv⟩ := ja_step_exists_l K A X
  have sv := ja_step_spec_l K hv
  have e : Y = V := by
    apply h.1.eq_of_same_members; intro t
    constructor
    · intro ht
      obtain_dep ⟨b, hb, W, hw, Z, hz, ht⟩ := (ja_value_equation_l K hy t).mp ht
      rcases (hs b).mp hb with hb | he
      · exact ja_step_le_l K (fun t ht => sv.2.1 t (ja_value_mono_l K (ha.transitive b hb) hw hx t ht))
          (sv.2.1 _ (ja_value_mem_l K hb hw hx)) sv.1 hz t ht
      · have e := h.1.eq_of_same_members b a he; subst b
        have e := ja_value_unique_l K hw hx; subst W
        exact ja_step_unique_l K hz hv ▸ ht
    · intro ht
      exact (ja_value_equation_l K hy t).mpr ⟨a, hs.predecessor_mem, X, hx, V, hv, ht⟩
  exact e.symm ▸ hv

theorem ja_limit_l (K : M.Models KPi) {A a Y : M.Domain} (ha : M.IsLimitOrdinal a)
    (hy : Ja_value_d A a Y) (t : M.Domain) : M.mem t Y ↔ ∃ b, M.mem b a ∧ ∃ X, Ja_value_d A b X ∧ M.mem t X := by
  constructor
  · intro ht
    obtain_dep ⟨b, hb, X, hx, Z, hz, ht⟩ := (ja_value_equation_l K hy t).mp ht
    obtain_dep ⟨c, hc, hbc⟩ := ha.2.2 b hb
    obtain ⟨V, hv⟩ := ja_value_exists_l K A c
    exact ⟨c, hc, V, hv, (ja_value_equation_l K hv t).mpr ⟨b, hbc, X, hx, Z, hz, ht⟩⟩
  · rintro ⟨b, hb, X, hx, ht⟩
    exact ja_value_mono_l K (ha.1.transitive b hb) hx hy t ht

end YesMetaZFC.SetTheory.InnerModel
