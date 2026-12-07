import YesMetaZFC.Model.Forcing.TwoStep.Flatten.Construction
import YesMetaZFC.Model.Forcing.TwoStep.Names.Forcing
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Projection

section _merged_0_RoundSyntax
/-! # 名称摊平后求值还原的内部归纳公式

在首阶段根条件以下，若原名称解释为第二阶段名称，则所有第二阶段条件都
迫使它等于摊平后再转换的名称。该断言保留为原模型内的一条实际力迫公式。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} in
set_predicate Round_body_formula_d / round_body_m (x0 x1 x2 x3) bound in M satisfies round_body_formula_l :=
  ⟪name_sat_l(x3, x1) → (∀ x, x ∈ x3 → eq_force_sat_l(x3, x2, x3, x, x1, x0))⟫

@[simp] theorem round_closed_l : round_body_m.FreeClosed := by
  simp only [round_body_m, Definitional.Formula.FreeClosed]
  exact ⟨name_m_freeClosed _ _ rfl rfl, ⟨rfl, rfl⟩, eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl⟩

noncomputable def round_env_l {M : SetTheory.Structure.{u}} (A T x t : M.Domain) : Env M 4 :=
  (((⟨fun _ => A, fun _ => A⟩ : Env M 1).push T).push x).push t

noncomputable def Round_force_d (M : SetTheory.Structure.{u}) (B R z A T p x t : M.Domain) : Prop :=
  Forces_d M B R z round_body_m (round_env_l A T x t) p

variable {M : SetTheory.Structure.{u}} in
set_predicate Round_force_check_d / round_force_m (B R z A T p x t) in M
    using (4 : Nat), round_body_m, round_closed_l satisfies round_force_read_l :=
  ⟪force_at_anchor_sat_l(rowₛ[t,x,T,A], B, R, z, p, A)⟫

theorem round_body_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) (ρ : Env M 4) :
    Formula.satisfies ρ round_body_m ↔ (Name_d M (ρ.bound 3) (ρ.bound 1) → ∀ q,
      M.mem q (ρ.bound 3) → Eq_force_d M (ρ.bound 3) (ρ.bound 2) (ρ.bound 3) q (ρ.bound 1) (ρ.bound 0)) := by
  simp only [round_body_m, Formula.satisfies_imp_iff, Formula.satisfies_forall_iff,
    Formula.satisfies_mem_iff, name_sat_l M hE, eq_force_sat_l M hE]
  rfl

theorem round_force_sat_l {M : SetTheory.Structure.{u}} (hE : Extensional M) {n} (ρ : Env M n)
    (B R z A T p x t : Term n) : Formula.satisfies ρ (round_force_m B R z A T p x t) ↔
      Round_force_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) (A.eval ρ) (T.eval ρ) (p.eval ρ) (x.eval ρ) (t.eval ρ) := by
  simp only [round_force_read_l hE, Round_force_check_d, Round_force_d]
  apply forces_env_l hE round_body_m round_closed_l
  exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i))))

variable {M : SetTheory.Structure.{u}} in
set_predicate Flat_round_d[M] / flat_round_m (B R z b A T C x) in M :=
  ⟪name_sat_l(B, x) → (∀ f t p, flat_sat_l(B, R, z, C, x, f) ∧ curry_sat_l(B, C, f, t) ∧
    below_sat_l(B, R, z, p, b) → round_force_sat_l(B, R, z, A, T, p, x, t))⟫


variable {M : SetTheory.Structure.{u}} in
set_predicate Flat_round_children_d / flat_round_children_m (B R z b A T C x) in M :=
  ⟪∀ a, entry_path_sat_l[3] (x, a) → flat_round_sat_l(B, R, z, b, A, T, C, a)⟫


end YesMetaZFC.Model.Forcing.Internal
end _merged_0_RoundSyntax

section _merged_1_RoundMatch
/-! # 摊平后第二阶段等号的双向条目匹配

原条目由三层后继名称代表；首阶段关系真值给出可加入摊平名称的真实二步条件。
反向展开摊平条目即可恢复原条目，两侧子名称等号都由同一内部归纳假设给出。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "E" => extension_l M hZF B R z U
include O hZF hU

theorem round_force_truth_l {x t} {Q D a d : (E).Domain}
    (hA : Qval_d M B R z U A Q) (hT : Qval_d M B R z U T D)
    (hx : Qval_d M B R z U x a) (ht : Qval_d M B R z U t d) :
    (∃ p, U p ∧ Round_force_d M B R z A T p x t) ↔
      (Name_d E Q a → ∀ q, q ∈ Q → Eq_force_d E Q D Q q a d) := by
  let ρ := round_env_l A T x t
  let η := round_env_l Q D a d
  have hρ : Env_val_d hZF ρ η := by
    intro w
    cases w with
    | free _ => exact hA
    | bound i => exact Fin.cases ht (Fin.cases hx (Fin.cases hT (fun _ => hA))) i
  exact (forcing_truth_l O hZF hU round_body_m round_closed_l ρ η hρ).trans
    (round_body_sat_l (extension_ext_l O hZF hU) η)

theorem flat_round_step_l (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C)
    (hb : U b) {Q D : (E).Domain} (hA : Qval_d M B R z U A Q) (hT : Qval_d M B R z U T D)
    {x f t} (hx : Name_d M B x) (hf : Flat_d M B R z C x f) (ht : Curry_d M B C f t)
    {a d : (E).Domain} (hxa : Qval_d M B R z U x a) (htd : Qval_d M B R z U t d) (ha : Name_d E Q a)
    (ih : ∀ y, Entry_path_d M 3 x y → Flat_round_d M B R z b A T C y)
    (q : (E).Domain) (hq : q ∈ Q) : Eq_force_d E Q D Q q a d := by
  let hI : Mem_ind_d M := check_ind_l M hZF
  let hPair := KP.exists_pair (ZF.modelsKP hZF)
  have hEN := preserves_zf_l O hZF hU
  have refl (r : (E).Domain) (hr : r ∈ Q) : Entry_d E r r D := by
    obtain_dep ⟨c, p, s, hc, hp, hcp, hs⟩ := (two_step_fiber_l O hZF hU h hb hA r).mp hr
    exact (rel_force_truth_l O hZF hU hs hs hT).mp ⟨p, hp, ((two_step_le_l h hc hc hcp hcp).mp (L.refl c hc)).2⟩
  have child {y fy ty} {v w : (E).Domain} (hy : Entry_path_d M 3 x y)
      (hfy : Flat_d M B R z C y fy) (hty : Curry_d M B C fy ty)
      (hyv : Qval_d M B R z U y v) (htw : Qval_d M B R z U ty w) (hv : Name_d E Q v)
      (r : (E).Domain) (hr : r ∈ Q) : Eq_force_d E Q D Q r v w :=
    (round_force_truth_l O hZF hU hA hT hyv htw).mp
      ⟨b, hb, ih y hy (qval_name_l hyv) fy ty b ⟨hfy, hty, below_refl_l O (hU.proper b hb).1 (hU.proper b hb).2⟩⟩ hv r hr
  apply (eq_force_unfold_l E hEN ha (curry_second_name_l O hZF hU h (flat_name_l M hZF hf) ht hA htd)).mpr
  refine ⟨hq, ?_, ?_⟩
  · intro v w hvw r hr hrw
    obtain_dep ⟨y, hy, hyv⟩ := qval_entry_path_l O hZF hU hxa hvw
    obtain_dep ⟨c, p, s, hc, hp, hcp, hsw⟩ := (two_step_fiber_l O hZF hU h hb hA w).mp (name_entry_l E ha hvw).2
    obtain_dep ⟨j, hj, hjp, hfRel⟩ := rel_force_below_l O hZF hU hp hyv hsw hxa hvw
    obtain_dep ⟨c', hcj, hc'⟩ := two_step_lift_l O hZF h L (qval_name_l hT) hc hcp hjp
    obtain_dep ⟨fy, hfy⟩ := flat_exists_l M hZF B R z C y
    obtain_dep ⟨ty, hty, htyN, _⟩ := two_step_curry_l M hZF h fy
    obtain_dep ⟨v', htv⟩ := name_value_l (R := R) (z := z) (U := U) htyN
    have hfc := (flat_entry_l M hZF.1 hI hPair hf fy c').mpr ⟨y, j, s, hy, hc'.1, hcj, hfRel, hfy⟩
    have hv'w := (curry_val_entry_l O hZF hU h ht htd).mpr ⟨fy, c', ty, j, s, hfc, hc'.1, hcj, hj, hty, htv, hsw⟩
    exact_pack ⟨r, v', w, ⟨hr.1, hr.2.1, refl r hr.1⟩, hv'w, hrw,
      child hy hfy hty hyv htv (name_entry_l E ha hvw).1 r hr.1⟩
  · intro v w hvw r hr hrw
    obtain_dep ⟨fy, c, ty, p, s, hfc, hc, hcp, hp, hty, htv, hsw⟩ :=
      (curry_val_entry_l O hZF hU h ht htd).mp hvw
    obtain_dep ⟨y, p', s', hy, _, hcp', hfRel, hfy⟩ := (flat_entry_l M hZF.1 hI hPair hf fy c).mp hfc
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hcp hcp'
    obtain_dep ⟨v', hyv⟩ := name_value_l (R := R) (z := z) (U := U) (entry_path_name_l 3 hx hy)
    have hv'w := (rel_force_truth_l O hZF hU hyv hsw hxa).mp ⟨p, hp, hfRel⟩
    exact_pack ⟨r, v', w, ⟨hr.1, hr.2.1, refl r hr.1⟩, hv'w, hrw,
      child hy hfy hty hyv htv (name_entry_l E ha hv'w).1 r hr.1⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_RoundMatch

section _merged_2_Round
/-! # 摊平后求值还原的全局证明

把第二阶段名称性作为目标公式的前提，按三层原条目作内部归纳。泛型判据只在
根条件以下应用，保证实际摊平的二步条件能覆盖所有第二阶段条目。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF)
variable (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (hT : Name_d M B T)
include O hZF h L hT

private theorem flat_round_global_step_l {x}
    (ih : ∀ y, Entry_path_d M 3 x y → Flat_round_d M B R z b A T C y) : Flat_round_d M B R z b A T C x := by
  rintro hx f t p ⟨hf, ht, hp⟩
  have htN : Name_d M B t := curry_name_l M hZF (fun c p s hc hcp => by
    obtain_dep ⟨hs, hp, _⟩ := (two_step_mem_l h hcp).mp hc
    exact ⟨hp.1, W, hs, h.closed⟩) ht
  let α : Formula 1 13 := .conj
    (two_step_m (.bound 8) (.bound 7) (.bound 6) (.bound 4) (.bound 12) (.bound 11) (.bound 3) (.bound 2) (.bound 1))
    (.conj (cond_order_m (.bound 2) (.bound 1) (.bound 2))
      (.conj (flat_m (.bound 8) (.bound 7) (.bound 6) (.bound 2) (.bound 10) .newest)
        (.conj (curry_m (.bound 8) (.bound 2) .newest (.bound 9))
          (.conj (below_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4))
            (flat_round_children_m (.bound 8) (.bound 7) (.bound 6) (.bound 4) (.bound 12) (.bound 11) (.bound 2) (.bound 10))))))
  have hα : α.FreeClosed := by
    simp only [α, Definitional.Formula.FreeClosed]
    exact_pack ⟨two_step_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      cond_order_m_freeClosed _ _ _ rfl rfl rfl, flat_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
      curry_m_freeClosed _ _ _ _ rfl rfl rfl rfl, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
      flat_round_children_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩
  let e : Fin 4 → Term 13 := fun i => .bound ⟨i.val + 9, by omega⟩
  let ρ := (((((fenv_l (round_env_l A T x t) B R z p).push b).push W).push C).push S).push f
  apply forces_of_generics_l round_body_m round_closed_l α hα e
    (.bound 8) (.bound 7) (.bound 6) (.bound 5) (fun _ => rfl) rfl rfl rfl rfl
    ?_ hZF ρ O (Fin.cases htN (Fin.cases hx (Fin.cases hT (fun _ => ⟨W, h.root, h.closed⟩)))) hp.1 hp.2.1 ?_
  · intro N hN η K _ _ _ hraw U hU hpU ξ hξ
    simp only [α, Formula.satisfies_conj_iff, two_step_sat_l hN.1, cond_order_sat_l hN.1,
      flat_sat_l N hN.1, curry_sat_l N hN.1, below_sat_l N hN.1, flat_round_children_sat_l hN.1] at hraw
    obtain_dep ⟨hstep, J, hf', ht', hp', hi⟩ := hraw
    have hbU := hU.upward (η.bound 5) (η.bound 4) hpU hstep.base hp'.2.2
    exact (round_body_sat_l (extension_ext_l K hN hU) ξ).mpr (fun hx' q hq =>
      flat_round_step_l K hN hU hstep J hbU (hξ 3) (hξ 2) (qval_name_l (hξ 1)) hf' ht' (hξ 1) (hξ 0) hx' hi q hq)
  · simp only [α, Formula.satisfies_conj_iff, two_step_sat_l hZF.1, cond_order_sat_l hZF.1,
      flat_sat_l M hZF.1, curry_sat_l M hZF.1, below_sat_l M hZF.1, flat_round_children_sat_l hZF.1]
    exact_pack ⟨h, L, hf, ht, hp, ih⟩

/-- 任意首阶段名称在根以下都被迫使：若它是第二阶段名称，则摊平后解释还原。 -/
theorem flat_round_force_l {x f t p} (hx : Name_d M B x) (hf : Flat_d M B R z C x f)
    (ht : Curry_d M B C f t) (hp : Below_d M B R z p b) : Round_force_d M B R z A T p x t := by
  let ρ : Env M 7 := ((((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b).push A).push T).push C
  let φ : UnarySchema 7 := {
    code := closedₛ flat_round_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ x : φ.denote ρ x ↔ Flat_round_d M B R z b A T C x := readₛ flat_round_sat_l hZF.1 (ρ.push x) _ _ _ _ _ _ _ _
  have hall := entry_path_ind_l hZF.1 (check_ind_l M hZF) 3 (by decide) φ ρ (fun x ih => (hφ x).mpr
    (flat_round_global_step_l O hZF h L hT (fun y hy => (hφ y).mp (ih y hy))))
  exact (hφ x).mp (hall x) hx f t p ⟨hf, ht, hp⟩

omit hT in
/-- 摊平后转换的名称，与原第二阶段名称在所有第二阶段条件上被迫使相等。 -/
theorem flat_round_l {U : M.Domain → Prop} (hU : Generic_d M B R z U) (hb : U b)
    {Q D a d : (extension_l M hZF B R z U).Domain} {x f t}
    (hA : Qval_d M B R z U A Q) (hT : Qval_d M B R z U T D)
    (hf : Flat_d M B R z C x f) (ht : Curry_d M B C f t)
    (hxa : Qval_d M B R z U x a) (htd : Qval_d M B R z U t d)
    (ha : Name_d (extension_l M hZF B R z U) Q a) (q) (hq : q ∈ Q) :
    Eq_force_d (extension_l M hZF B R z U) Q D Q q a d :=
  (round_force_truth_l O hZF hU hA hT hxa htd).mp
    ⟨b, hb, flat_round_force_l O hZF h L (qval_name_l hT) (qval_name_l hxa) hf ht
      (below_refl_l O (hU.proper b hb).1 (hU.proper b hb).2)⟩ ha q hq

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_Round
