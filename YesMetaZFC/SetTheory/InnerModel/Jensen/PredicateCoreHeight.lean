import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCoreTruth
import YesMetaZFC.SetTheory.InnerModel.Separation.Definable

/-! # 无谓词 Jensen 层的第一核保持高度

把首次缺失的序数子集沿规范坍塌搬到核上定义。若核为严格初段，其定义集已经
属于原层，因而与该子集的缺失性矛盾。这给出纯 J 的 1-soundness 证明中的高度步骤。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem spred_empty_sem_l (k : M.Models KP) {c X A R : M.Domain}
    (hs : Spred_d (kp_pair_l k) c X A R) (empty : ∀ x, ¬ M.mem x A)
    (ne : Nonempty {x // M.mem x X}) {n} (p : Formula 1 n) (cp : p.FreeClosed)
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) n) :
    Formula.satisfies ρ p ↔ Formula.satisfies (⟨ρ.bound, ρ.free⟩ : Env (rt_model_l X ne) n) p := by
  let I := kp_pair_l k
  let J := smdl_structure_l I (R := R) hs.1.2.1
  refine pc_tarski_l (M := J) (N := rt_model_l X ne) (fun x y => x.val = y.val)
    (fun x => ⟨x, rfl⟩) ?_ ?_ p cp ρ ⟨ρ.bound, ρ.free⟩ (fun _ => rfl)
  · intro x y a b xa yb
    change M.PairMember I x.val y.val R ↔ M.mem a.val b.val
    rw [hs.2.2 x.val y.val, and_iff_right x.property, and_iff_right y.property, ← xa, ← yb]
    exact ⟨fun h => h.elim id (fun e => (empty x.val e.2).elim), Or.inl⟩
  · rintro n ψ σ τ eq ⟨a, h⟩
    exact ⟨a, a, rfl, h⟩

theorem Ra_c1_d.empty_mark_l (k : M.Models KP) {ω A α C ρ p H B D j b : M.Domain}
    (h : Ra_c1_d k ω A α C ρ p H B D j b) (empty : ∀ x, ¬ M.mem x A) : D = A :=
  k.1.eq_of_same_members D A fun y => iff_of_false (fun hy => h.collapse.elim fun _ q =>
    ((q.2.2 y).mp hy).elim fun x v => empty x v.1) (empty y)

/-- 缺失子集在第一核上重现，即使原定义另外使用投影以下的有限序数实参。 -/
theorem Ra_c1_d.empty_height_of_missing_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b W a n F r i e s : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (empty : ∀ x, ¬ M.mem x A)
    (hρ : Ra_pr1_d (ZF.modelsKP Z) ω c C ρ) (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b)
    (no : ¬ M.mem W C) (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (iw : M.mem i ω)
    (ew : M.mem e ω) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s e ρ)
    (spec : ∀ x, M.mem x W ↔ M.mem x ρ ∧ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a i s x) :
    b = α ∧ B = C := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  have dEq := h.empty_mark_l k empty
  have emptyD : ∀ y, ¬ M.mem y D := dEq.symm ▸ empty
  have ob := h.level.1
  have lev : Ja_value_d A b B := dEq ▸ h.level.2.1
  have eq : b = α := by
    rcases KP.ordinal_trichotomy_l k ob oa with eq | lt | lt
    · exact eq
    · exfalso
      have bC := ja_value_mem_l K lt lev hC
      have trB := ja_value_trans_l K lev
      have trC := ja_value_trans_l K hC
      obtain_dep ⟨u, d, S, hS, up, back⟩ := h.truth_l Z hw oa hC hs hρ
      have uB := h.range.1.1.input_mem_of_pairMember up
      have low : M.MemberSubset ρ B := fun x hx => h.range.1.1.input_mem_of_pairMember (h.fixed x hx)
      obtain_dep ⟨T, cl, inc, fix⟩ := h.fixed_rud_l Z hw oa hC hs hρ.1.transitive
      have nt : M.MemberSubset ω T := fun x hx => inc x (ja_pr1_omega_l Z hw oa hC hρ x hx)
      have aT := rd_sformula_mem_l Z hw cl nt ha.1
      have aB := h.range.1.1.input_mem_of_pairMember (fix a aT)
      have iB := h.range.1.1.input_mem_of_pairMember (fix i (nt i iw))
      have sT := rd_finite_seq_mem_l Z hw cl (nt i iw) ew (fn.mono_target_l I inc)
      have sB := h.range.1.1.input_mem_of_pairMember (fix s sT)
      let ne : Nonempty {x // M.mem x B} := ⟨⟨u, uB⟩⟩
      let ρ₀ : Env (smdl_structure_l I (R := S) hS.1.2.1) 4 := ⟨fun k =>
        [⟨u, uB⟩, ⟨a, aB⟩, ⟨i, iB⟩, ⟨s, sB⟩].get k, fun _ => ⟨u, uB⟩⟩
      let η : Env (rt_model_l B ne) 4 := ⟨ρ₀.bound, ρ₀.free⟩
      let ψ : UnarySchema 4 := { code := closedₛ[pr_swt_closed_l] pr_swt_m }
      have sat (x : (rt_model_l B ne).Domain) : ψ.denote η x ↔ Ssk_wit_d I ω d B u a i s x.val := by
        refine (UnarySchema.denote_iff ψ η x).trans ?_
        simp only [ψ, Definitional.ClosedFormula.erase_of_open]
        exact (spred_empty_sem_l k hS emptyD ne pr_swt_m pr_swt_closed_l (ρ₀.push x)).symm.trans
          (pr_swt_read_l Z hw ob h.level.2.1 hS (fun _ _ => Iff.rfl) (ρ₀.push x) ha iw)
      obtain_dep ⟨V, vC, v⟩ := rt_definable_l k (ja_value_closed_l K oa hC).1 bC (trC B bC) trB ne ψ η
      have read x : M.mem x V ↔ M.mem x B ∧ Ssk_wit_d I ω d B u a i s x :=
        (v x).trans ⟨fun ⟨hx, t⟩ => ⟨hx, (sat ⟨x, hx⟩).mp t⟩, fun ⟨hx, t⟩ => ⟨hx, (sat ⟨x, hx⟩).mpr t⟩⟩
      have hit x (xr : M.mem x ρ) : M.mem x V ↔ M.mem x W :=
        ((read x).trans ((and_iff_right (low x xr)).trans (back xr ha iw ew fn))).trans
          (((spec x).trans (and_iff_right xr)).symm)
      have wC : M.mem W C := by
        classical
        by_cases ρB : M.mem ρ B
        · let φ : Delta0UnarySchema 1 := { code := closedₛ .mem .newest (.bound 1), delta0 := deltaₛ .mem .. }
          let σ : Env M 1 := ⟨fun _ => ρ, fun _ => ρ⟩
          obtain_dep ⟨J, jC, cut⟩ := ja_separation_l Z oa hC vC φ σ (fun _ => trC B bC ρ ρB)
          have mark x : M.mem x J ↔ M.mem x V ∧ M.mem x ρ := (cut x).trans (and_congr_right fun _ => by
            simp only [φ, σ, schema_read, Formula.satisfies_mem_iff]
            rfl)
          have e : J = W := Z.1.eq_of_same_members J W fun x => (mark x).trans
            ⟨fun ⟨xv, xr⟩ => (hit x xr).mp xv, fun xw => by
              have xr := ((spec x).mp xw).1
              exact ⟨(hit x xr).mpr xw, xr⟩⟩
          exact e ▸ jC
        · have ord x (xb : M.mem x B) (ox : M.IsOrdinal x) : M.mem x ρ := by
            rcases KP.ordinal_trichotomy_l k ox hρ.1 with eq | lt | lt
            · exact (ρB (eq ▸ xb)).elim
            · exact lt
            · exact (ρB (trB x xb ρ lt)).elim
          let φ : Delta0UnarySchema 0 := { code := closedₛ KP.ord0_m .newest, delta0 := deltaₛ KP.ord0_delta_l _ }
          let σ : Env M 0 := ⟨Fin.elim0, fun _ => B⟩
          obtain_dep ⟨J, jC, cut⟩ := ja_separation_l Z oa hC vC φ σ (fun i => i.elim0)
          have mark x : M.mem x J ↔ M.mem x V ∧ M.IsOrdinal x :=
            (cut x).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l k _ _)
          have e : J = W := Z.1.eq_of_same_members J W fun x => (mark x).trans
            ⟨fun ⟨xv, ox⟩ => (hit x (ord x ((read x).mp xv).1 ox)).mp xv, fun xw => by
              have xr := ((spec x).mp xw).1
              exact ⟨(hit x xr).mpr xw, hρ.1.mem xr⟩⟩
          exact e ▸ jC
      exact no wC
    · exact (KP.mem_irrefl_d k α (h.level.2.2 α lt)).elim
  exact ⟨eq, ja_value_unique_l K (eq ▸ lev) hC⟩

/-- 只用标准参数定义缺失子集时，空谓词情形的第一核仍有原层的载体和高度。 -/
theorem Ra_c1_d.empty_height_l (Z : M.Models ZF) {ω A α c C R ρ p H B D j b : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (empty : ∀ x, ¬ M.mem x A)
    (hp : Ra_p1_d (ZF.modelsKP Z) ω c C ρ p) (h : Ra_c1_d (ZF.modelsKP Z) ω A α C ρ p H B D j b) :
    b = α ∧ B = C := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtain_dep ⟨_, _, W, no, _, a, n, F, r, i, iw, e, ew, he, ha, spec⟩ := hp.2.1
  have emp := Structure.IsSequenceOfLength.empty I he
  have fn : M.IsSetFunctionFromTo I e e ρ := ⟨emp.2.1, emp.2.2, fun x hx => (he x hx).elim⟩
  balance [h.empty_height_of_missing_l, hp.1]

end YesMetaZFC.SetTheory.InnerModel
