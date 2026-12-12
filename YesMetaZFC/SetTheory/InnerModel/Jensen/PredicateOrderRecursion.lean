import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderSyntax
import YesMetaZFC.SetTheory.InnerModel.Order.Join
import YesMetaZFC.Model.SetTheory.Sigma1Image
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 带谓词的有序微层递归

对全部前层状态作微后继，再分别并合载体和关系。这里使用背景模型自己的
成员递归，序数索引和递归图都是该模型的实际集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u v
variable {M : Structure.{u}}

noncomputable def ra_order_lift_s (φ : S1_binary 0) : S1_binary 1 where
  matrix := {
    code := closedₛ φ.matrix_m Fin.elim0 (.bound 2) (.bound 1) .newest
    delta0 := deltaₛ φ.matrix.delta0.bind_l _ }

theorem ra_order_lift_matrix_l (φ : S1_binary 0) (ρ : Env M 1) (η : Env M 0) (x y w : M.Domain) :
    (ra_order_lift_s φ).matrix.toUnarySchema.denote ((ρ.push x).push y) w ↔
      φ.matrix.toUnarySchema.denote ((η.push x).push y) w := by
  simp only [schema_read, ra_order_lift_s, S1_binary.matrix_sat_l]
  exact Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) φ.matrix.code)
    (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))))

private theorem ra_order_lift_sat_l (φ : S1_binary 0) (ρ : Env M 1) (x y : M.Domain) :
    (ra_order_lift_s φ).schema.denote ρ x y ↔ φ.schema.denote ⟨Fin.elim0, ρ.free⟩ x y := by
  rw [S1_binary.sat_l, S1_binary.sat_l]
  balance [exists_congr, ra_order_lift_matrix_l]

noncomputable def ra_order_op_s : S1_binary 1 :=
  (ra_order_lift_s (rd_unary_s .range)).comp (ra_order_state_s.image.comp (ra_order_lift_s rw_join_s))

theorem ra_order_op_sat_l (K : M.Models KP) (ρ : Env M 1) (F p : M.Domain) :
    ra_order_op_s.schema.denote ρ F p ↔ ∃ X Y, Rd_fun_d .range F F F X ∧
      (∀ q, M.mem q Y ↔ ∃ r, M.mem r X ∧ Ra_order_state_d (ρ.bound 0) r q) ∧ Rw_join_d Y p := by
  have image X Y := ra_order_state_s.image_sat_l K ρ X Y
    (fun r _ => (ra_order_state_total_l K (ρ.bound 0) r).imp fun q h => (ra_order_state_sat_l K ρ r q).mpr h)
    (fun _ _ _ _ h g => ra_order_state_unique_l K ((ra_order_state_sat_l K ..).mp h) ((ra_order_state_sat_l K ..).mp g))
  simp only [ra_order_op_s, S1_binary.comp_sat_l K, ra_order_lift_sat_l, rd_unary_sat_l K,
    image, ra_order_state_sat_l K, rw_join_sat_l K]
  exact ⟨fun ⟨X, hx, Y, hy, hp⟩ => ⟨X, Y, hx, hy, hp⟩, fun ⟨X, Y, hx, hy, hp⟩ => ⟨X, hx, Y, hy, hp⟩⟩

private theorem ra_order_op_total_l (K : M.Models KP) (ρ : Env M 1) (F : M.Domain) :
    ∃ p, ra_order_op_s.schema.denote ρ F p := by
  obtain_dep ⟨X, hx⟩ := rd_fun_exists_l K .range F F F
  obtain_dep ⟨Y, hy⟩ := KP.s1_image_l K ra_order_state_s ρ X
    (fun r _ => (ra_order_state_total_l K (ρ.bound 0) r).imp fun q h => (ra_order_state_sat_l K ρ r q).mpr h)
    (fun _ _ _ _ h g => ra_order_state_unique_l K ((ra_order_state_sat_l K ..).mp h) ((ra_order_state_sat_l K ..).mp g))
  obtain_dep ⟨p, hp⟩ := rw_join_exists_l K Y
  exact ⟨p, (ra_order_op_sat_l K ρ F p).mpr ⟨X, Y, hx, by simpa only [ra_order_state_sat_l K] using hy, hp⟩⟩

theorem ra_order_op_unique_l (K : M.Models KP) (ρ : Env M 1) (F p q : M.Domain)
    (h : ra_order_op_s.schema.denote ρ F p) (g : ra_order_op_s.schema.denote ρ F q) : p = q := by
  obtain_dep ⟨X, Y, hx, hy, hp⟩ := (ra_order_op_sat_l K ρ F p).mp h
  obtain_dep ⟨X', Y', hx', hy', hq⟩ := (ra_order_op_sat_l K ρ F q).mp g
  have e := rd_fun_unique_l K.1 hx hx'
  subst X'
  have e := K.1.eq_of_same_members Y Y' (fun r => (hy r).trans (hy' r).symm)
  subst Y'
  exact rw_join_unique_l K.1 hp hq

set_predicate Ra_order_rec_d / ra_order_rec_m (A a p) in M :=
  ⟪binary_pred_anchor_l[(rc_value_s ra_order_op_s).schema] (constₛ(1,A), a, p, A)⟫

def ra_order_env_l (A : M.Domain) : Env M 1 := ⟨fun _ => A, fun _ => A⟩

theorem ra_order_rec_read_l (k : M.Models KP) (ρ : Env M 1) (a p : M.Domain) :
    Rc_value_d ra_order_op_s ρ a p ↔ Ra_order_rec_d (ρ.bound 0) a p := by
  refine (rc_value_sat_l k.1 ..).symm.trans ?_
  exact Iff.of_eq (congrArg (Definitional.ClosedFormula.denote (M := M) (rc_value_s ra_order_op_s).schema.code)
    (funext (Fin.cases rfl (Fin.cases rfl (fun i => Fin.cases rfl (fun j => j.elim0) i)))))

theorem ra_order_rec_exists_l (K : M.Models KPi) (A a : M.Domain) : ∃ p, Ra_order_rec_d A a p := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨p, hp⟩ := rc_value_exists_l K ra_order_op_s (ra_order_env_l A)
    (ra_order_op_total_l k _) (ra_order_op_unique_l k _) a
  exact ⟨p, (rc_value_sat_l k.1 ..).mpr hp⟩

theorem ra_order_rec_unique_l (K : M.Models KPi) {A a p q : M.Domain}
    (hp : Ra_order_rec_d A a p) (hq : Ra_order_rec_d A a q) : p = q := by
  let k := (KPi.models_iff_l.mp K).1
  exact rc_value_unique_l K ra_order_op_s (ra_order_env_l A) (ra_order_op_unique_l k _)
    ((rc_value_sat_l k.1 ..).mp hp) ((rc_value_sat_l k.1 ..).mp hq)

theorem ra_order_rec_equation_l (K : M.Models KPi) {A a p : M.Domain} (hp : Ra_order_rec_d A a p) :
    ∃ Y, Rw_join_d Y p ∧ ∀ q, M.mem q Y ↔ ∃ b, M.mem b a ∧ ∃ r, Ra_order_rec_d A b r ∧ Ra_order_state_d A r q := by
  let k := (KPi.models_iff_l.mp K).1
  let ρ := ra_order_env_l A
  have state b r : Rc_value_d ra_order_op_s ρ b r ↔ Ra_order_rec_d A b r := (rc_value_sat_l k.1 ..).symm
  obtain_dep ⟨F, _, hf, he⟩ := rc_value_equation_l K ra_order_op_s ρ (ra_order_op_unique_l k _) ((state a p).mpr hp)
  obtain_dep ⟨X, Y, hx, hy, hj⟩ := (ra_order_op_sat_l k ρ F p).mp hf
  refine ⟨Y, hj, fun q => (hy q).trans ?_⟩
  constructor
  · rintro ⟨r, hr, hq⟩
    obtain_dep ⟨b, hb⟩ := (hx r).mp hr
    obtain_dep ⟨hba, hbr⟩ := (he b r).mp hb
    exact ⟨b, hba, r, (state b r).mp hbr, hq⟩
  · rintro ⟨b, hb, r, hr, hq⟩
    exact ⟨r, (hx r).mpr ⟨b, (he b r).mpr ⟨hb, (state b r).mpr hr⟩⟩, hq⟩

set_predicate Ra_order_value_d / ra_order_value_m (A a U R) in M :=
  ⟪∃ p, ra_order_rec_sat_l(A, a, p) ∧ kpair0_sat_l(p, U, R)⟫

theorem Ra_order_value_d.image_l {N : Structure.{v}} (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {A a U R : M.Domain} (h : Ra_order_value_d A a U R) : Ra_order_value_d (e A) (e a) (e U) (e R) := by
  obtain_dep ⟨p, hp, pair⟩ := h
  exact ⟨e p, (rc_value_s ra_order_op_s).denote_image_l e inj full (ra_order_env_l A) hp,
    Model.Forcing.Internal.image_kpair_l e full pair⟩

theorem ra_order_rec_pair_l (K : M.Models KPi) {A a p : M.Domain} (hp : Ra_order_rec_d A a p) :
    ∃ U R, KPair_d M p U R := by
  obtain_dep ⟨_, ⟨U, R, _, _, h⟩, _⟩ := ra_order_rec_equation_l K hp
  exact ⟨U, R, h⟩

theorem ra_order_value_exists_l (K : M.Models KPi) (A a : M.Domain) : ∃ U R, Ra_order_value_d A a U R := by
  obtain_dep ⟨p, hp⟩ := ra_order_rec_exists_l K A a
  obtain_dep ⟨U, R, h⟩ := ra_order_rec_pair_l K hp
  exact ⟨U, R, p, hp, h⟩

theorem ra_order_value_unique_l (K : M.Models KPi) {A a U R V S : M.Domain}
    (h : Ra_order_value_d A a U R) (g : Ra_order_value_d A a V S) : U = V ∧ R = S := by
  obtain_dep ⟨p, hp, h⟩ := h
  obtain_dep ⟨q, hq, g⟩ := g
  have e := ra_order_rec_unique_l K hp hq
  subst q
  exact kpair_injective_l M h g

theorem ra_order_value_equation_l (K : M.Models KPi) {A a U R : M.Domain} (h : Ra_order_value_d A a U R) :
    ∃ Y, Rp_union_d false Y U ∧ Rp_union_d true Y R ∧ ∀ W T,
      Rd_entry_d W T Y ↔ ∃ b, M.mem b a ∧ ∃ V S, Ra_order_value_d A b V S ∧ Ra_order_step_d A V S W T := by
  let k := (KPi.models_iff_l.mp K).1
  obtain_dep ⟨p, hp, h⟩ := h
  obtain_dep ⟨Y, join, read⟩ := ra_order_rec_equation_l K hp
  refine ⟨Y, (join.coordinates_l h).1, (join.coordinates_l h).2, fun W T => ?_⟩
  constructor
  · rintro ⟨q, hq, hqY⟩
    obtain_dep ⟨b, hb, r, hr, step⟩ := (read q).mp hqY
    obtain_dep ⟨V, S, tag⟩ := ra_order_rec_pair_l K hr
    exact ⟨b, hb, V, S, ⟨r, hr, tag⟩, (ra_order_state_pair_l k tag hq).mp step⟩
  · rintro ⟨b, hb, V, S, ⟨r, hr, tag⟩, step⟩
    obtain_dep ⟨q, hq⟩ := (kp_pair_l k).total W T
    exact ⟨q, hq, (read q).mpr ⟨b, hb, r, hr, (ra_order_state_pair_l k tag hq).mpr step⟩⟩

end YesMetaZFC.SetTheory.InnerModel
