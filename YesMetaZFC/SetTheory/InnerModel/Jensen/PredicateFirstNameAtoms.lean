import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolem

/-! # 规范名字的原子查询

在同一个存在前缀中取得两个名字的规范值和各自的最小记录，再在有界矩阵中
核验相等、隶属或谓词。整个查询仍为 Σ₁。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

inductive Pr_name_atom
  | eq | mem | mark

def Pr_name_atom.read_d (o : Pr_name_atom) (A x y : M.Domain) : Prop :=
  match o with
  | .eq => x = y
  | .mem => M.mem x y
  | .mark => M.mem x A

private noncomputable def pr_name_atom_m {d} (o : Pr_name_atom) (x y : Term d) : Formula 1 d :=
  match o with
  | .eq => pr_base_m (Formula.extensionalEq x y)
  | .mem => pr_mem_m x y
  | .mark => .mem x x

private theorem pr_name_atom_delta_l {d} (o : Pr_name_atom) (x y : Term d) :
    Pr_delta_d (pr_name_atom_m o x y) := by
  cases o
  · exact .pure (.atom ..)
  · exact .member ..
  · exact .predicate ..

private theorem pr_name_atom_closed_l {d} (o : Pr_name_atom) (x y : Term d)
    (hx : x.freeSupport = []) (hy : y.freeSupport = []) : (pr_name_atom_m o x y).FreeClosed := by
  cases o
  · exact pr_base_closed_l _ ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨hx, hy⟩)
  · balance [pr_mem_closed_l]
  · exact ⟨hx, hx⟩

private theorem pr_name_atom_sat_l (k : M.Models KP) {c C A R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c C A R) (tr : M.TransitiveSet C) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d)
    (o : Pr_name_atom) (x y : Term d) :
    Formula.satisfies ρ (pr_name_atom_m o x y) ↔ o.read_d A (x.eval ρ).val (y.eval ρ).val := by
  cases o
  · refine (pr_base_sat_l _ k hs tr ρ (Formula.extensionalEq x y) (.atom ..)).trans ?_
    simpa only [Pr_name_atom.read_d, pr_eval_l] using
      (Formula.satisfies_extensionalEq_iff_eq k.1 (pr_env_l _ (hs := hs) ρ) x y)
  · balance [pr_mem_sat_l]
  · exact (Formula.satisfies_mem_iff ρ x x).trans (spred_read_l _ k hs (x.eval ρ).val (x.eval ρ).val).1

noncomputable def pr_name_pair_body_m {d} (o : Pr_name_atom) (v : Fin 25 → Term d) : Formula 1 d :=
  .conj (pr_skw_body_m (fun j => v ⟨8+j.val, by omega⟩) (v 16) (v 24) (v 20) (v 19) (v 18))
    (.conj (pr_skw_body_m (fun j => v ⟨j.val, by omega⟩) (v 17) (v 24)
      (v 23) (v 22) (v 21)) (pr_name_atom_m o (v 16) (v 17)))

theorem pr_name_pair_body_closed_l {d} (o : Pr_name_atom) (v : Fin 25 → Term d)
    (h : ∀ j, (v j).freeSupport = []) : (pr_name_pair_body_m o v).FreeClosed :=
  ⟨pr_skw_body_closed_l _ _ _ _ _ _ (fun _ => h _) (h _) (h _) (h _) (h _) (h _),
    pr_skw_body_closed_l _ _ _ _ _ _ (fun _ => h _) (h _) (h _) (h _) (h _) (h _),
    pr_name_atom_closed_l _ _ _ (h _) (h _)⟩

theorem pr_name_pair_body_delta_l {d} (o : Pr_name_atom) (v : Fin 25 → Term d) :
    Pr_delta_d (pr_name_pair_body_m o v) :=
  .conj (pr_skw_body_delta_l ..) (.conj (pr_skw_body_delta_l ..) (pr_name_atom_delta_l ..))

theorem pr_name_pair_body_congr_l (k : M.Models KP) {c C B R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c C B R) (tr : M.TransitiveSet C) {m n}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) m)
    (η : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) n)
    (o : Pr_name_atom) {v : Fin 25 → Term m} {w : Fin 25 → Term n}
    (h : ∀ j, (v j).eval ρ = (w j).eval η) :
    Formula.satisfies ρ (pr_name_pair_body_m o v) ↔ Formula.satisfies η (pr_name_pair_body_m o w) := by
  simp only [pr_name_pair_body_m, Formula.satisfies_conj_iff, pr_name_atom_sat_l k hs tr, h]
  exact and_congr (pr_skw_body_congr_l k hs tr _ _ (fun _ => h _) (h _) (h _) (h _) (h _) (h _))
    (and_congr_left fun _ => pr_skw_body_congr_l k hs tr _ _ (fun _ => h _) (h _) (h _) (h _) (h _) (h _))

/-- 参数依次为两个名字各自的赋值列、变量、公式，以及共有的默认值。 -/
noncomputable def pr_name_pair_m (o : Pr_name_atom) : Formula 1 7 :=
  .existsE (.existsE (rt_exists_m 8 (rt_exists_m 8 (pr_name_pair_body_m o .bound))))

theorem pr_name_pair_closed_l (o : Pr_name_atom) : (pr_name_pair_m o).FreeClosed := by
  apply (rt_exists_closed_l _).mpr ∘ (rt_exists_closed_l _).mpr
  exact pr_name_pair_body_closed_l o .bound (fun _ => rfl)

theorem Pr_sigma1_d.rt_exists_l {d n} {φ : Formula 1 (d+n)} (h : Pr_sigma1_d φ) :
    Pr_sigma1_d (rt_exists_m n φ) := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih (.existsE h)

theorem pr_name_pair_sigma1_l (o : Pr_name_atom) : Pr_sigma1_d (pr_name_pair_m o) := by
  have h := Pr_sigma1_d.bounded (pr_name_pair_body_delta_l o (Term.bound : Fin 25 → Term 25))
  exact .existsE (.existsE ((h.rt_exists_l (n := 8)).rt_exists_l (n := 8)))

theorem pr_name_pair_read_l (Z : M.Models ZF) {A B α β c C R L : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β) (hL : Ra_order_value_d A β C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 7) (o : Pr_name_atom) :
    Formula.satisfies ρ (pr_name_pair_m o) ↔ ∃ x y, M.mem x C ∧ M.mem y C ∧
      Ra_sw_val_d (ZF.modelsKP Z) A C L (ρ.bound 6).val (ρ.bound 2).val (ρ.bound 1).val (ρ.bound 0).val x ∧
      Ra_sw_val_d (ZF.modelsKP Z) A C L (ρ.bound 6).val (ρ.bound 5).val (ρ.bound 4).val (ρ.bound 3).val y ∧
      o.read_d B x y := by
  let k := ZF.modelsKP Z
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  simp only [pr_name_pair_m, Formula.satisfies_exists_iff, rt_exists_sat_l]
  have body (y x : {z // M.mem z C}) (v w : Fin 8 → {z // M.mem z C}) :
      let σ := (ρ.push y).push x
      let ξ := rt_push_d σ 8 v
      let η := rt_push_d σ 8 w
      Formula.satisfies (rt_push_d ξ 8 w) (pr_name_pair_body_m o .bound) ↔
        Formula.satisfies ξ (pr_skw_body_m (fun j => .bound ⟨j.val, by omega⟩) (.bound 8) (.bound 16)
          (.bound 12) (.bound 11) (.bound 10)) ∧
        Formula.satisfies η (pr_skw_body_m (fun j => .bound ⟨j.val, by omega⟩) (.bound 9) (.bound 16)
          (.bound 15) (.bound 14) (.bound 13)) ∧ o.read_d B x.val y.val := by
    dsimp only
    rw [pr_name_pair_body_m, Formula.satisfies_conj_iff, Formula.satisfies_conj_iff, pr_name_atom_sat_l k hs tr]
    apply and_congr
    · exact pr_skw_body_congr_l k hs tr _ _ (fun j =>
        rt_push_old_l (rt_push_d ((ρ.push y).push x) 8 v) w ⟨j.val, by omega⟩) rfl rfl rfl rfl rfl
    · exact and_congr (pr_skw_body_congr_l k hs tr _ _ (fun j =>
        (rt_push_new_l (rt_push_d ((ρ.push y).push x) 8 v) w j).trans
          (rt_push_new_l ((ρ.push y).push x) w j).symm) rfl rfl rfl rfl rfl) Iff.rfl
  have left (y x : {z // M.mem z C}) := pr_skw_body_read_l Z oa hC ob hL hs same
    ((ρ.push y).push x) (.bound 0) (.bound 8) (.bound 4) (.bound 3) (.bound 2)
  have right (y x : {z // M.mem z C}) := pr_skw_body_read_l Z oa hC ob hL hs same
    ((ρ.push y).push x) (.bound 1) (.bound 8) (.bound 7) (.bound 6) (.bound 5)
  constructor
  · rintro ⟨y, x, v, w, hvw⟩
    obtain ⟨hv, hw, h⟩ := (body y x v w).mp hvw
    exact ⟨x.val, y.val, x.property, y.property, (left y x).mp ⟨v, hv⟩, (right y x).mp ⟨w, hw⟩, h⟩
  · rintro ⟨x, y, xC, yC, hx, hy, h⟩
    let x' : {z // M.mem z C} := ⟨x, xC⟩
    let y' : {z // M.mem z C} := ⟨y, yC⟩
    obtain_dep ⟨v, hv⟩ := (left y' x').mpr hx
    obtain_dep ⟨w, hw⟩ := (right y' x').mpr hy
    exact ⟨y', x', v, w, (body y' x' v w).mpr ⟨hv, hw, h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
