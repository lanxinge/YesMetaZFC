import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstNameAtoms
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFirstQueryTemplate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProofCodeOrdinal

/-! # 第一主码读回名字的原子关系

两个名字的公式码、变量与有限赋值先打成低层的一个记录。低层构造证书
用有限序数集唯一恢复记录；合并两个规范求值证书后，整个查询仍为 Σ₁。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

-- 规范值的见证槽与六个名字坐标共用，默认值从末槽读取。
private def pr_name_payload_t (j : Fin 25) : Term 30 :=
  .bound ⟨if j.val = 24 then 29 else j.val, by split <;> omega⟩

private noncomputable def pr_name_code_m : Formula 1 30 :=
  .conj (pr_cut_m (.bound 25) (.bound 27))
    (pr_base_m (.conj (ra_si_name_m (.bound 27) (.bound 25) (.bound 26) (.bound 28) (.bound 24))
      (rt_tuple0_m (fun j : Fin 6 => .bound ⟨18+j.val, by omega⟩) (.bound 24))))

private theorem pr_name_code_delta_l : Pr_delta_d pr_name_code_m :=
  .conj (.cut ..) (.pure (.conj (ra_si_name_delta_l ..) (rt_tuple0_delta_l ..)))

private theorem pr_name_code_closed_l : pr_name_code_m.FreeClosed :=
  ⟨pr_cut_closed_l _ _ rfl rfl, pr_base_closed_l _
    ⟨ra_si_name_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl, rt_tuple0_closed_l _ _ (fun _ => rfl) rfl⟩⟩

private noncomputable def pr_name_ordinal_body_m (o : Pr_name_atom) : Formula 1 30 :=
  .conj pr_name_code_m (pr_name_pair_body_m o pr_name_payload_t)

private theorem pr_name_ordinal_body_closed_l (o : Pr_name_atom) : (pr_name_ordinal_body_m o).FreeClosed :=
  ⟨pr_name_code_closed_l, pr_name_pair_body_closed_l o _ (fun _ => rfl)⟩

private theorem pr_name_ordinal_body_delta_l (o : Pr_name_atom) : Pr_delta_d (pr_name_ordinal_body_m o) :=
  .conj pr_name_code_delta_l (pr_name_pair_body_delta_l o pr_name_payload_t)

noncomputable def pr_name_ordinal_m (o : Pr_name_atom) : Formula 1 2 :=
  rt_exists_m 10 (rt_exists_m 18 (pr_name_ordinal_body_m o))

theorem pr_name_ordinal_closed_l (o : Pr_name_atom) : (pr_name_ordinal_m o).FreeClosed :=
  (rt_exists_closed_l _).mpr ((rt_exists_closed_l _).mpr (pr_name_ordinal_body_closed_l o))

theorem pr_name_ordinal_sigma1_l (o : Pr_name_atom) : Pr_sigma1_d (pr_name_ordinal_m o) :=
  ((Pr_sigma1_d.bounded (pr_name_ordinal_body_delta_l o)).rt_exists_l
    (n := 18)).rt_exists_l (n := 10)

private def pr_name_env_l {S : Structure.{u}} (v : Fin 6 → S.Domain) (p : S.Domain) : Env S 7 :=
  ⟨Fin.lastCases p v, fun _ => p⟩

private theorem pr_name_payload_eval_l {S : Structure.{u}} (ρ : Env S 2)
    (a : Fin 10 → S.Domain) (b : Fin 18 → S.Domain) (j : Fin 25) :
    (pr_name_payload_t j).eval (rt_push_d (rt_push_d ρ 10 a) 18 b) =
      (Term.bound j).eval (rt_push_d (pr_name_env_l (fun i => a ⟨i.val, by omega⟩) (ρ.bound 1)) 18 b) := by
  let f (i : Fin 6) := a ⟨i.val, by omega⟩
  let η := pr_name_env_l f (ρ.bound 1)
  by_cases h : j.val < 18
  · let i : Fin 18 := ⟨j.val, h⟩
    have ne : j.val ≠ 24 := by omega
    simp only [pr_name_payload_t, ite_eq_right ne]
    exact (rt_push_new_l (rt_push_d ρ 10 a) b i).trans (rt_push_new_l η b i).symm
  · let i : Fin 7 := ⟨j.val - 18, by omega⟩
    have eq : j.val = 18+i.val := by dsimp [i]; omega
    have old : (Term.bound j).eval (rt_push_d η 18 b) = η.bound i := by
      change (rt_push_d η 18 b).bound j = _
      rw [show j = ⟨18+i.val, by omega⟩ from Fin.ext eq]
      exact rt_push_old_l η b i
    by_cases last : j.val = 24
    · have hi : i = Fin.last 6 := Fin.ext (by dsimp [i]; omega)
      rw [old, hi]
      simp only [pr_name_payload_t, ite_eq_left last]
      rfl
    · let l : Fin 6 := ⟨i.val, by have hi := i.isLt; omega⟩
      have hi : i = l.castSucc := Fin.ext rfl
      have hη : η.bound l.castSucc = f l := by
        change Fin.lastCases (ρ.bound 1) f l.castSucc = f l
        exact Fin.lastCases_castSucc l
      rw [old, hi, hη]
      simp only [pr_name_payload_t, ite_eq_right last]
      change (rt_push_d (rt_push_d ρ 10 a) 18 b).bound ⟨j.val, by omega⟩ = f l
      rw [show (⟨j.val, by omega⟩ : Fin 30) = ⟨18+l.val, by omega⟩ from Fin.ext eq]
      exact (rt_push_old_l (rt_push_d ρ 10 a) b (⟨l.val, by omega⟩ : Fin 12)).trans
        (rt_push_new_l ρ a ⟨l.val, by omega⟩)

/-- 实际低序数参数的唯一构造记录，确定规范值原子式的全部实参。 -/
private theorem pr_name_ordinal_read_l (Z : M.Models ZF) {ω A B α c C R z T W : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 2)
    (v : Fin 6 → {y // M.mem y C}) (o : Pr_name_atom)
    (tC : M.mem T C) (wC : M.mem W C)
    (code : Ra_si_name_d B T W (ρ.bound 0).val z) (data : Rt_tuple_d (fun j => (v j).val) z) :
    Formula.satisfies ρ (pr_name_ordinal_m o) ↔ Formula.satisfies (pr_name_env_l v (ρ.bound 1)) (pr_name_pair_m o) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let tr := ja_value_trans_l K hC
  let p (a : Fin 10 → {y // M.mem y C}) (j : Fin 6) := a ⟨j.val, by omega⟩
  let η (a : Fin 10 → {y // M.mem y C}) := pr_name_env_l (p a) (ρ.bound 1)
  let ξ (a : Fin 10 → {y // M.mem y C}) (b : Fin 18 → {y // M.mem y C}) := rt_push_d (rt_push_d ρ 10 a) 18 b
  have check (a : Fin 10 → {y // M.mem y C}) (b : Fin 18 → {y // M.mem y C}) :
      Formula.satisfies (ξ a b) pr_name_code_m ↔ Ra_cut_d B (a 7).val (a 9).val ∧
        Ra_si_name_d (a 9).val (a 7).val (a 8).val (ρ.bound 0).val (a 6).val ∧
        Rt_tuple_d (fun j => (p a j).val) (a 6).val := by
    have eval (j : Fin 6) : (Term.bound ⟨18+j.val, by omega⟩ : Term 30).eval (ξ a b) = p a j :=
      (rt_push_old_l (rt_push_d ρ 10 a) b (⟨j.val, by omega⟩ : Fin 12)).trans
        (rt_push_new_l ρ a ⟨j.val, by omega⟩)
    rw [pr_name_code_m, Formula.satisfies_conj_iff, pr_cut_term_sat_l I k hs tr,
      pr_base_sat_l I k hs tr _ _ (.conj (ra_si_name_delta_l ..) (rt_tuple0_delta_l ..))]
    simp only [Formula.satisfies_conj_iff, ra_si_name_sat_l k, rt_tuple0_sat_l Z.1, pr_eval_l, eval]
    rfl
  have read (a : Fin 10 → {y // M.mem y C}) :
      (∃ b, Formula.satisfies (ξ a b) (pr_name_pair_body_m o pr_name_payload_t)) ↔
        Formula.satisfies (η a) (pr_name_pair_m o) := by
    change _ ↔ Formula.satisfies (η a) (rt_exists_m 18 (pr_name_pair_body_m o .bound))
    rw [rt_exists_sat_l]
    exact exists_congr fun b => pr_name_pair_body_congr_l k hs tr _ _ o (pr_name_payload_eval_l ρ a b)
  simp only [pr_name_ordinal_m, pr_name_ordinal_body_m, rt_exists_sat_l, Formula.satisfies_conj_iff]
  constructor
  · rintro ⟨a, b, desc, comp⟩
    obtain ⟨cut, nam, tuple⟩ := (check a b).mp desc
    have nam' := nam.congr_l Z (fun y hy => ((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy))
    have eq := ra_si_name_unique_l Z hw nam' code
    have tuple' := rt_tuple_inj_l (eq ▸ tuple) data
    have vals : p a = v := funext fun j => Subtype.ext (congrFun tuple' j)
    exact (congrArg (fun v => Formula.satisfies (pr_name_env_l v (ρ.bound 1)) (pr_name_pair_m o)) vals).mp
      ((read a).mp ⟨b, comp⟩)
  · intro comp
    have zC := tr T tC z code.output_l.2
    obtain_dep ⟨D, cut⟩ := ra_cut_exists_l k B T
    have dC := (ja_value_closed_l K oa hC).2 T tC D (ra_cut_iff_l.mpr fun y =>
      ((ra_cut_iff_l.mp cut) y).trans (and_congr_right fun yt => (same y (tr T tC y yt)).symm))
    let a : Fin 10 → {y // M.mem y C} := fun j =>
      if h : j.val < 6 then v ⟨j.val, h⟩
      else [⟨z, zC⟩, ⟨T, tC⟩, ⟨W, wC⟩, ⟨D, dC⟩].get ⟨j.val-6, by change j.val-6 < 4; omega⟩
    have vals : p a = v := funext (fun j => by simp [p, a, j.isLt])
    have nam := code.congr_l Z (fun y hy => (((ra_cut_iff_l.mp cut) y).trans (and_iff_right hy)).symm)
    have comp' : Formula.satisfies (η a) (pr_name_pair_m o) :=
      (congrArg (fun v => Formula.satisfies (pr_name_env_l v (ρ.bound 1)) (pr_name_pair_m o)) vals).mpr comp
    have tuple : Rt_tuple_d (fun j => (p a j).val) z := by rw [vals]; exact data
    obtain_dep ⟨b, pair⟩ := (read a).mpr comp'
    exact ⟨a, b, (check a b).mpr ⟨cut, nam, tuple⟩, pair⟩

/-- 相等、隶属和谓词关系都由实际第一主码的对角记录判定。 -/
theorem Ra_r1_d.name_atom_l (Z : M.Models ZF)
    {ω A A' α c C ρ p β B Q d R S γ L a n F r i b s a' n' F' r' i' b' s' : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A' S)
    (same : ∀ x, M.mem x C → (M.mem x A ↔ M.mem x A'))
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d R)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L) (pc : M.mem p C)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (iw : M.mem i ω) (bw : M.mem b ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s b ρ)
    (ha' : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a' n' F' r') (iw' : M.mem i' ω) (bw' : M.mem b' ω)
    (fn' : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' b' ρ) (o : Pr_name_atom) :
    ∃ q, M.mem q B ∧ (Rd_entry_d q q R ↔ ∃ x y, M.mem x C ∧ M.mem y C ∧
      Ra_sw_val_d (ZF.modelsKP Z) A C L p a i s x ∧ Ra_sw_val_d (ZF.modelsKP Z) A C L p a' i' s' y ∧
      o.read_d A' x y) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have tB := ja_value_trans_l K h.level
  have cl := (ja_value_closed_l K h.index.1 h.level).1
  have sub : M.MemberSubset ρ B := fun x hx => ((h.height x).mp hx).1
  have nat : M.MemberSubset ω B := fun x hx => sub x (ja_pr1_omega_l Z hw oa hC hρ x hx)
  have eB := nat i iw
  let v : Fin 6 → {x // M.mem x B} := fun j =>
    [⟨s, rd_finite_seq_mem_l Z hw cl eB bw (fn.mono_target_l I sub)⟩, ⟨i, nat i iw⟩,
      ⟨a, rd_sformula_mem_l Z hw cl nat ha.1⟩,
      ⟨s', rd_finite_seq_mem_l Z hw cl eB bw' (fn'.mono_target_l I sub)⟩, ⟨i', nat i' iw'⟩,
      ⟨a', rd_sformula_mem_l Z hw cl nat ha'.1⟩].get j
  obtain_dep ⟨z, data⟩ := rt_tuple_exists_l k (fun j => (v j).val)
  have zB := rd_tuple_mem_l k cl data (fun j => (v j).property)
  obtain_dep ⟨P, pB, fin, ord, T, hT, W, hW, name⟩ := ra_si_name_cover_l Z hw h.index.1 h.level zB
  have small : M.MemberSubset P ρ := fun y hy => (h.height y).mpr ⟨tB P pB y hy, ord y hy⟩
  obtain_dep ⟨_,_,fixed⟩ := h.fixed_query_l Z hw oa hC hρ hs pc (l := 28) (φ := pr_name_ordinal_body_m o)
    (pr_name_ordinal_body_delta_l o) (pr_name_ordinal_body_closed_l o)
  obtain_dep ⟨⟨w,mat⟩,read⟩ := fixed pB fin small
  let q := (w 0).val
  have qB := (w 0).property
  let η : Env (smdl_structure_l I (R := S) hs.1.2.1) 2 :=
    ⟨Fin.cases ⟨P, h.initial P pB⟩ (fun _ => ⟨p, pc⟩), fun _ => ⟨p, pc⟩⟩
  let v' (j : Fin 6) : {x // M.mem x C} := ⟨(v j).val, h.initial (v j).val (v j).property⟩
  have nam := name.congr_l Z (fun y hy => same y (h.initial y (tB T hT y hy)))
  have qr' : Rd_entry_d q q R ↔ Formula.satisfies η (pr_name_ordinal_m o) :=
    ((spred_read_l I k h.model q q).1).trans (read w mat)
  exact ⟨q, qB, qr'.trans ((pr_name_ordinal_read_l Z hw oa hC hs same η v' o
    (h.initial T hT) (h.initial W hW) nam data).trans
      (pr_name_pair_read_l Z oa hC og hL hs same (pr_name_env_l v' (η.bound 1)) o))⟩

end YesMetaZFC.SetTheory.InnerModel
