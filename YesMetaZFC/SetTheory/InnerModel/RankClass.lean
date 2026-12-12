import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateRankCut
import YesMetaZFC.Model.SetTheory.LevyReflection.Relativization
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! # 有实际秩切片的可定义传递类

任意有限族的见证查询可带上类参数放回背景。取背景反射层与类的交，
即可在类中同时反射这些查询。收集只需一次背景秩界。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

structure Rc_def_d (Z : M.Models ZF) (e : N.Domain → M.Domain) (A : M.Domain) (χ : UnarySchema 1) : Prop where
  inj : Function.Injective e
  full : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y
  member : ∀ x, χ.denote ⟨fun _ => A, fun _ => A⟩ x ↔ ∃ y, e y = x
  cut : ∀ r V, V_d (kp_pair_l (ZF.modelsKP Z)) r V →
    ∃ U, ∀ x, N.mem x U ↔ M.mem (e x) V

def rc_model_l (Z : M.Models ZF) (P : M.Domain → Prop)
    (ord : ∀ a, M.IsOrdinal a → P a) : Structure.{u} where
  Domain := {x : M.Domain // P x}
  nonempty := by
    obtain_dep ⟨o, empty⟩ := KP.exists_empty (ZF.modelsKP Z)
    exact ⟨⟨o, ord o (Structure.IsOrdinal.of_no_members empty)⟩⟩
  mem x y := M.mem x.val y.val

def ja_model_l (Z : M.Models ZF) (F : M.Domain) : Structure.{u} :=
  rc_model_l Z (Ja_member_d F) (fun _ => ja_member_ordinal_l Z F)

theorem ja_rank_class_l (Z : M.Models ZF) (F : M.Domain) :
    ∃ χ, Rc_def_d (N := ja_model_l Z F) Z Subtype.val F χ := by
  let χ : UnarySchema 1 := ⟨closedₛ ja_member_m (.bound 1) .newest⟩
  refine ⟨χ, fun _ _ eq => Subtype.ext eq, ?_, ?_, ?_⟩
  · exact fun x y => ⟨fun h => ⟨⟨y, x.property.transitive_l Z h⟩, h, rfl⟩, fun ⟨_, h, eq⟩ => eq ▸ h⟩
  · intro x
    have read : χ.denote ⟨fun _ => F, fun _ => F⟩ x ↔ Ja_member_d F x :=
      readₛ ja_member_sat_l (ZF.modelsKP Z) ..
    exact read.trans ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨y, eq⟩ => eq ▸ y.property⟩
  · intro r V rank
    obtain_dep ⟨D, hd, cut⟩ := ja_member_rank_cut_l Z F rank
    exact ⟨⟨D, hd⟩, fun x => (cut x.val).trans (and_iff_left x.property)⟩

namespace Rc_def_d
variable {Z : M.Models ZF} {e : N.Domain → M.Domain} {A : M.Domain} {χ : UnarySchema 1}
  (h : Rc_def_d Z e A χ)
include h

private theorem guard_l {d} (ρ : Env M d) (a : Term d) (ha : a.eval ρ = A) (x : M.Domain) :
    Formula.satisfies (ρ.push x) (pred_m χ (fun _ => a.weaken) .newest) ↔ ∃ y, e y = x := by
  rw [pred_anchor_l χ _ _ _ a.weaken]
  simp only [Definitional.Term.eval_weaken, Definitional.Term.eval_newest, ha]
  exact h.member x

private theorem atomic_l {n d} (p : Formula 1 n) (cp : p.FreeClosed) (dp : p.IsDelta0)
    (w : Fin n → Term d) (cw : ∀ i, (w i).freeSupport = []) :
    ∃ q : Formula 1 d, q.FreeClosed ∧ ∀ (ρ : Env M d) (η : Env N n),
      (∀ i, (w i).eval ρ = e (η.bound i)) → (Formula.satisfies ρ q ↔ Formula.satisfies η p) := by
  refine ⟨p.bind w, (Definitional.Formula.freeClosed_bind_iff_of_closed w cw p).mpr cp, ?_⟩
  intro ρ η he
  rw [Formula.satisfies_bind]
  exact (lr_env_congr_l p cp _ (image_env_l e η) he).trans (delta0_image_l e h.inj h.full dp η).symm

/-- 对每个原公式构造带类参数的背景公式，量词只搜索像中的对象。 -/
theorem relative_l {n d} (p : Formula 1 n) (cp : p.FreeClosed) (a : Term d)
    (w : Fin n → Term d) (ca : a.freeSupport = []) (cw : ∀ i, (w i).freeSupport = []) :
    ∃ q : Formula 1 d, q.FreeClosed ∧ ∀ (ρ : Env M d) (η : Env N n), a.eval ρ = A →
      (∀ i, (w i).eval ρ = e (η.bound i)) → (Formula.satisfies ρ q ↔ Formula.satisfies η p) := by
  induction p generalizing d with
  | falsum => exact ⟨.falsum, trivial, fun _ _ _ _ => Iff.rfl⟩
  | truth => exact ⟨.truth, trivial, fun _ _ _ _ => Iff.rfl⟩
  | mem s t =>
    obtain ⟨q, cq, read⟩ := h.atomic_l _ cp (.mem ..) w cw
    exact ⟨q, cq, fun ρ η _ => read ρ η⟩
  | atom r hr t =>
    obtain ⟨q, cq, read⟩ := h.atomic_l _ cp (.atom ..) w cw
    exact ⟨q, cq, fun ρ η _ => read ρ η⟩
  | neg p ih =>
    obtain ⟨q, cq, read⟩ := ih cp a w ca cw
    exact ⟨.neg q, cq, fun ρ η ha he => not_congr (read ρ η ha he)⟩
  | conj p r ih jh | disj p r ih jh | imp p r ih jh | iff p r ih jh =>
    obtain ⟨q, cq, read⟩ := ih cp.1 a w ca cw
    obtain ⟨s, cs, read'⟩ := jh cp.2 a w ca cw
    first
    | exact ⟨.conj q s, ⟨cq, cs⟩, fun ρ η ha he => and_congr (read ρ η ha he) (read' ρ η ha he)⟩
    | exact ⟨.disj q s, ⟨cq, cs⟩, fun ρ η ha he => or_congr (read ρ η ha he) (read' ρ η ha he)⟩
    | exact ⟨.imp q s, ⟨cq, cs⟩, fun ρ η ha he => imp_congr (read ρ η ha he) (read' ρ η ha he)⟩
    | exact ⟨.iff q s, ⟨cq, cs⟩, fun ρ η ha he => iff_congr (read ρ η ha he) (read' ρ η ha he)⟩
  | existsE p ih | forallE p ih =>
    obtain ⟨q, cq, read⟩ := ih cp a.weaken (Fin.cases .newest (fun i => (w i).weaken))
      (by simpa using ca) (Fin.cases rfl (fun i => by simpa using cw i))
    let g := pred_m χ (fun _ => a.weaken) .newest
    have cg : g.FreeClosed := pred_m_freeClosed _ _ _ (fun _ => by simpa using ca) rfl
    have step (ρ : Env M d) (η : Env N _) (ha : a.eval ρ = A)
        (he : ∀ i, (w i).eval ρ = e (η.bound i)) (x : N.Domain) :=
      read (ρ.push (e x)) (η.push x) (by simpa using ha)
        (Fin.cases rfl (fun i => (Definitional.Term.eval_weaken ρ (e x) (w i)).trans (he i)))
    first
    | refine ⟨.existsE (.conj g q), ⟨cg, cq⟩, fun ρ η ha he => ?_⟩
      simp only [Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, g, h.guard_l ρ a ha]
      exact ⟨fun ⟨_, ⟨x, rfl⟩, hx⟩ => ⟨x, (step ρ η ha he x).mp hx⟩,
        fun ⟨x, hx⟩ => ⟨e x, ⟨x, rfl⟩, (step ρ η ha he x).mpr hx⟩⟩
    | refine ⟨.forallE (.imp g q), ⟨cg, cq⟩, fun ρ η ha he => ?_⟩
      simp only [Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, g, h.guard_l ρ a ha]
      exact ⟨fun all x => (step ρ η ha he x).mp (all _ ⟨x, rfl⟩),
        fun all y hy => hy.elim fun x eq => eq ▸ (step ρ η ha he x).mpr (all x)⟩

private theorem queries_l (Φ : Lr_family) :
    ∃ Ψ : Lr_family, ∀ (V : M.Domain) (U : N.Domain), M.mem A V →
      (∀ x, N.mem x U ↔ M.mem (e x) V) → Lr_step_d Ψ V V → Lr_step_d Φ U U := by
  induction Φ with
  | nil => exact ⟨[], fun _ _ _ _ _ q hq => (List.not_mem_nil hq).elim⟩
  | cons head tail ih =>
    obtain ⟨n, φ⟩ := head
    obtain ⟨Ψ, lift⟩ := ih
    let w : Fin (n+1) → Term (n+2) := Fin.cases .newest (fun i => .bound ⟨i.val+2, by omega⟩)
    obtain ⟨q, cq, read⟩ := h.relative_l φ.code.erase φ.code.closed (.bound 1) w rfl
      (Fin.cases rfl (fun _ => rfl))
    let g := pred_m χ (fun _ => (.newest : Term (n+1)).weaken) .newest
    have cg : g.FreeClosed := pred_m_freeClosed _ _ _ (fun _ => rfl) rfl
    let ψ : UnarySchema (n+1) := ⟨closedₛ[⟨cg,cq⟩] .conj g q⟩
    refine ⟨⟨n+1, ψ⟩ :: Ψ, fun V U av cut close p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · intro ρ inside ex
      let η := (image_env_l e ρ).push A
      have sat y : ψ.denote η y ↔ (∃ x, e x = y) ∧ Formula.satisfies (η.push y) q := by
        simp only [ψ, schema_eval, Formula.satisfies_conj_iff]
        exact and_congr (h.guard_l η .newest rfl y) Iff.rfl
      have val x : Formula.satisfies (η.push (e x)) q ↔ φ.denote ρ x :=
        (read _ (ρ.push x) rfl (Fin.cases rfl (fun _ => rfl))).trans (UnarySchema.denote_iff φ ρ x).symm
      obtain ⟨x, hx⟩ := ex
      obtain_dep ⟨y, yv, hy⟩ := close ⟨n+1, ψ⟩ (List.mem_cons_self ..) η
        (Fin.cases av (fun i => (cut _).mp (inside i))) ⟨e x, (sat _).mpr ⟨⟨x, rfl⟩, (val x).mpr hx⟩⟩
      obtain ⟨⟨t, rfl⟩, test⟩ := (sat y).mp hy
      exact ⟨t, (cut t).mpr yv, (val t).mp test⟩
    · exact lift V U av cut (fun q hq => close q (List.mem_cons_of_mem _ hq)) p hp

/-- 含给定参数的实际传递集合，满足指定的全部有限见证查询。 -/
theorem reflection_l (Φ : Lr_family) {n} (v : Fin n → N.Domain) :
    ∃ U, N.TransitiveSet U ∧ (∀ i, N.mem (v i) U) ∧ Lr_step_d Φ U U := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨ω, hw⟩ := ZF.exists_omega Z
  obtain ⟨Ψ, lift⟩ := h.queries_l Φ
  obtain_dep ⟨P, all⟩ := kp_finite_cover_l k (A :: List.ofFn (fun i => e (v i)))
  obtain_dep ⟨r, V, rank, _, pv, close⟩ := ZF.lr_closed_layer_l I Z hw Ψ P
  have tr := v_transitive_l I rank
  have av := tr P pv A (all A (List.mem_cons_self ..)).2
  obtain_dep ⟨U, cut⟩ := h.cut r V rank
  refine ⟨U, fun x xu y yx => (cut y).mpr (tr _ ((cut x).mp xu) _ ((h.full x _).mpr ⟨y, yx, rfl⟩)),
    fun i => (cut _).mpr (tr P pv _ (all _ ?_).2), lift V U av cut close⟩
  exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

theorem collection_l {n} (φ : BinarySchema n) (ρ : Env N n) (X : N.Domain)
    (total : ∀ x, N.mem x X → ∃ y, φ.denote ρ x y) :
    ∃ Y, ∀ x, N.mem x X → ∃ y, N.mem y Y ∧ φ.denote ρ x y := by
  let η := (image_env_l e ρ).push A
  let w : Fin (n+2) → Term (n+3) :=
    Fin.cases .newest (Fin.cases (.bound 1) (fun i => .bound ⟨i.val+3, by omega⟩))
  obtain ⟨q, cq, read⟩ := h.relative_l φ.code.erase φ.code.closed (.bound 2) w rfl
    (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  let g := pred_m χ (fun _ => (.bound 1 : Term (n+2)).weaken) .newest
  have cg : g.FreeClosed := pred_m_freeClosed _ _ _ (fun _ => rfl) rfl
  let ψ : BinarySchema (n+1) := ⟨closedₛ[⟨cg,cq⟩] .conj g q⟩
  have sat x y : ψ.denote η x y ↔ (∃ b, e b = y) ∧ Formula.satisfies ((η.push x).push y) q := by
    simp only [ψ, schema_eval, Formula.satisfies_conj_iff]
    exact and_congr (h.guard_l (η.push x) (.bound 1) rfl y) Iff.rfl
  have val x y : Formula.satisfies ((η.push (e x)).push (e y)) q ↔ φ.denote ρ x y :=
    (read _ ((ρ.push x).push y) rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))).trans
      (BinarySchema.denote_iff φ ρ x y).symm
  obtain_dep ⟨B, pool⟩ := ZF.collection_exists_d Z ψ η (e X) (by
    intro a ha
    obtain_dep ⟨x, hx, rfl⟩ := (h.full X a).mp ha
    obtain_dep ⟨y, hy⟩ := total x hx
    exact ⟨e y, (sat _ _).mpr ⟨⟨y, rfl⟩, (val x y).mpr hy⟩⟩)
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨r, V, rank, bv⟩ := ZF.v_cover_l I Z B
  obtain_dep ⟨Y, cut⟩ := h.cut r V rank
  refine ⟨Y, fun x hx => ?_⟩
  obtain_dep ⟨b, bb, test⟩ := pool (e x) ((h.full X _).mpr ⟨x, hx, rfl⟩)
  obtain ⟨⟨y, rfl⟩, ok⟩ := (sat _ _).mp test
  exact ⟨y, (cut y).mpr (v_transitive_l I rank B bv _ bb), (val x y).mp ok⟩

end Rc_def_d
end YesMetaZFC.SetTheory.InnerModel
