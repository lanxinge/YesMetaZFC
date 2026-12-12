import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistory
import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # 实际阶段图上的有限公式检查

把给定公式相对化到两个载体，在对象语言中检查箭头对所有有限赋值的保持与反射。
把有限份检查合成一个模式，便可在对象模型内分离最早失效的阶段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

private def Pr_truth_d (I : kpair_convention_l.Interpretation M) (X R : M.Domain) {n}
    (p : Formula 1 n) (v : Fin n → M.Domain) : Prop :=
  ∃ x, ∃ hx : M.mem x X, ∃ hv : ∀ i, M.mem (v i) X,
    Formula.satisfies (⟨fun i => ⟨v i, hv i⟩, fun _ => ⟨x, hx⟩⟩ :
      Env (smdl_structure_l I (R := R) ⟨x, hx⟩) n) p

private noncomputable def pr_truth_m {d n} (p : Formula 1 n) (X R : Term d) (v : Fin n → Term d) :
    Formula 1 d :=
  .conj (.existsE (.mem .newest X.weaken))
    (.conj (rr_params_m v X) (rr_rel_m kpair_convention_l p X R v))

@[simp] private theorem pr_truth_m_freeClosed {d n} (p : Formula 1 n) (cp : p.FreeClosed)
    (X R : Term d) (v : Fin n → Term d) (cx : X.freeSupport = []) (cr : R.freeSupport = [])
    (cv : ∀ i, (v i).freeSupport = []) : (pr_truth_m p X R v).FreeClosed :=
  ⟨⟨rfl, (Definitional.Term.freeSupport_weaken X).trans cx⟩,
    rr_params_closed_l v X cv cx, rr_rel_closed_l kpair_convention_l p cp X R v cx cr cv⟩

private theorem pr_truth_sat_l (I : kpair_convention_l.Interpretation M) {n} (p : Formula 1 n)
    (cp : p.FreeClosed) {d} (ρ : Env M d) (X R : Term d) (v : Fin n → Term d) :
    Formula.satisfies ρ (pr_truth_m p X R v) ↔ Pr_truth_d I (X.eval ρ) (R.eval ρ) p (fun i => (v i).eval ρ) := by
  rw [pr_truth_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, rr_params_sat_l, Formula.satisfies_exists_iff]
  simp only [Formula.satisfies_mem_iff, Definitional.Term.eval_newest, Definitional.Term.eval_weaken]
  have read x (hx : M.mem x (X.eval ρ)) (hv : ∀ i, M.mem ((v i).eval ρ) (X.eval ρ)) :=
    rr_rel_sat_l I ⟨x, hx⟩ p cp ⟨fun i => ⟨(v i).eval ρ, hv i⟩, fun _ => ⟨x, hx⟩⟩
      ρ X R v rfl rfl (fun _ => rfl)
  constructor
  · rintro ⟨⟨x, hx⟩, hv, h⟩
    exact ⟨x, hx, hv, (read x hx hv).mp h⟩
  · rintro ⟨x, hx, hv, h⟩
    exact ⟨⟨x, hx⟩, hv, (read x hx hv).mpr h⟩

private theorem pr_truth_env_l (I : kpair_convention_l.Interpretation M) {X R : M.Domain}
    (nx : ∃ x, M.mem x X) {n} (p : Formula 1 n) (cp : p.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := R) nx) n) :
    Pr_truth_d I X R p (fun i => (ρ.bound i).val) ↔ Formula.satisfies ρ p := by
  constructor
  · rintro ⟨x, hx, hv, h⟩
    exact (Formula.closed_env_l p cp (funext fun i => Subtype.ext rfl)).mp h
  · intro h
    obtain_dep ⟨x, hx⟩ := nx
    exact ⟨x, hx, fun i => (ρ.bound i).property,
      (Formula.closed_env_l p cp (funext fun i => Subtype.ext rfl)).mpr h⟩

variable {n : Nat} (p : Formula 1 n) (cp : p.FreeClosed) (k : M.Models KP) in
private set_predicate Dj_pmap_d / dj_pmap_m[p] (X R Y S f) in M using (kp_pair_l k), cp, k.1 :=
  ⟪∀ v : n, ∀ w : n, (⋀ᶠ i : n, rd_entry0_sat_l(v[i] , w[i] , f)) →
      (pr_truth_sat_l(X, R, v) ↔ pr_truth_sat_l(Y, S, w))⟫

private theorem dj_pmap_iff_l (k : M.Models KP) {n} (p : Formula 1 n) (cp : p.FreeClosed)
    {c X R d Y S f : M.Domain} (sx : Smdl_d (kp_pair_l k) c X R) (sy : Smdl_d (kp_pair_l k) d Y S)
    (fn : M.IsSetFunctionFromTo (kp_pair_l k) f X Y) :
    Dj_pmap_d p k X R Y S f ↔ Pr_map_d (kp_pair_l k) sx sy f p := by
  let I := kp_pair_l k
  constructor
  · intro h ρ η rep
    exact (pr_truth_env_l I sx.2.1 p cp ρ).symm.trans
      ((h _ _ rep).trans (pr_truth_env_l I sy.2.1 p cp η))
  · intro h v w rep
    obtain_dep ⟨x, hx⟩ := sx.2.1
    obtain_dep ⟨y, hy⟩ := sy.2.1
    let ρ : Env (smdl_structure_l I (R := R) sx.2.1) n :=
      ⟨fun i => ⟨v i, fn.input_mem_of_pairMember (rep i)⟩, fun _ => ⟨x, hx⟩⟩
    let η : Env (smdl_structure_l I (R := S) sy.2.1) n :=
      ⟨fun i => ⟨w i, fn.output_mem_of_pairMember (rep i)⟩, fun _ => ⟨y, hy⟩⟩
    exact (pr_truth_env_l I sx.2.1 p cp ρ).trans
      ((h ρ η rep).trans (pr_truth_env_l I sy.2.1 p cp η).symm)

variable {n : Nat} (p : Formula 1 n) (cp : p.FreeClosed) (k : M.Models KP) in
private set_predicate Dj_row_map0_d / dj_row_map_m[p] (j Q G) in M using k, cp, k.1, (kp_pair_l k) :=
  ⟪∀ i f c X R d Y S, It_map_d(G, i, j, f) →
    rd_entry0_sat_l(i, c, Q) → rd_entry0_sat_l(j, d, Q) → Smdl0_d(c, X, R) → Smdl0_d(d, Y, S) →
    dj_pmap_sat_l(X, R, Y, S, f)⟫

/-- 固定一个公式，检查终点为给定阶段的所有箭头。 -/
def Dj_row_map_d (k : M.Models KP) {n} (p : Formula 1 n) (j Q G : M.Domain) : Prop :=
  ∀ i f c X R d Y S, It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j d Q →
    ∀ (sx : Smdl_d (kp_pair_l k) c X R) (sy : Smdl_d (kp_pair_l k) d Y S),
      Pr_map_d (kp_pair_l k) sx sy f p

private theorem dj_row_map0_iff_l (k : M.Models KP) {α L Q G j : M.Domain}
    (D : It_rel_diagram_d (kp_pair_l k) α L Q G) {n} (p : Formula 1 n) (cp : p.FreeClosed) :
    Dj_row_map0_d p k j Q G ↔ Dj_row_map_d k p j Q G := by
  constructor
  · intro h i f c X R d Y S ij ic jd sx sy
    have fn := (D.relation i j f c X R d Y S ij ic jd sx sy).1.1
    exact (dj_pmap_iff_l k p cp sx sy fn).mp
      (h i f c X R d Y S ij ic jd ((smdl0_iff_l k).mpr sx) ((smdl0_iff_l k).mpr sy))
  · intro h i f c X R d Y S ij ic jd sx sy
    have s := (smdl0_iff_l k).mp sx
    have t := (smdl0_iff_l k).mp sy
    have fn := (D.relation i j f c X R d Y S ij ic jd s t).1.1
    exact (dj_pmap_iff_l k p cp s t fn).mpr (h i f c X R d Y S ij ic jd s t)

private noncomputable def dj_row_fragment_m {d} (A : List (Σ n, Formula 1 n)) (j Q G : Term d) :
    Formula 1 d :=
  A.foldr (fun a r => .conj (dj_row_map_m a.2 j Q G) r) .truth

private theorem dj_row_fragment_closed_l {d} (A : List (Σ n, Formula 1 n)) (j Q G : Term d)
    (cp : ∀ p ∈ A, p.2.FreeClosed) (cj : j.freeSupport = []) (cq : Q.freeSupport = []) (cg : G.freeSupport = []) :
    (dj_row_fragment_m A j Q G).FreeClosed := by
  induction A with
  | nil => exact trivial
  | cons p A ih =>
    exact ⟨dj_row_map_m_freeClosed p.2 j Q G (cp p (List.mem_cons_self ..)) cj cq cg,
      ih fun q hq => cp q (List.mem_cons_of_mem _ hq)⟩

theorem dj_row_fragment_schema_l (k : M.Models KP) {α L Q G : M.Domain}
    (D : It_rel_diagram_d (kp_pair_l k) α L Q G) (A : List (Σ n, Formula 1 n))
    (cp : ∀ p ∈ A, p.2.FreeClosed) :
    ∃ φ : UnarySchema 2, ∀ j, φ.denote ⟨fun i => [Q, G].get i, fun _ => α⟩ j ↔
      ∀ p ∈ A, Dj_row_map_d k p.2 j Q G := by
  let φ : UnarySchema 2 := ⟨Definitional.ClosedFormula.of_open (dj_row_fragment_m A .newest (.bound 1) (.bound 2))
    (dj_row_fragment_closed_l A _ _ _ cp rfl rfl rfl)⟩
  refine ⟨φ, fun j => ?_⟩
  simp only [φ, schema_eval]
  induction A with
  | nil =>
    simp only [dj_row_fragment_m, List.foldr_nil, Formula.satisfies_truth_iff]
    exact ⟨fun _ _ h => (List.not_mem_nil h).elim, fun _ => trivial⟩
  | cons p A ih =>
    dsimp only [φ, dj_row_fragment_m, List.foldr_cons, Definitional.ClosedFormula.erase_of_open] at ih ⊢
    rw [Formula.satisfies_conj_iff, List.forall_mem_cons, ih (fun q hq => cp q (List.mem_cons_of_mem _ hq))]
    exact and_congr_left' ((dj_row_map_sat_l p.2 (cp p (List.mem_cons_self ..)) k _ _ _ _).trans
      (dj_row_map0_iff_l k D p.2 (cp p (List.mem_cons_self ..))))

end YesMetaZFC.SetTheory.InnerModel
