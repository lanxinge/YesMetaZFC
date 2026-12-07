import YesMetaZFC.Model.Forcing.TwoStep.Atomic.Match
import YesMetaZFC.Model.Forcing.TwoStep.Atomic.Syntax
import YesMetaZFC.SetTheory.Notation.Predicate

section _merged_0_Push
/-! # 二步等号力迫向嵌套等号力迫传输

对子名称使用原模型内的实际条目归纳；归纳步骤通过有限参数泛型判据提升。
因此结论对任意原 ZF 模型成立，不增加外部可数性或良基性假设。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF)
variable (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (hT : Name_d M B T)
include O hZF h L hT

private theorem curry_eq_global_step_l {x}
    (ih : ∀ a c, Entry_d M a c x → Curry_eq_d M B R z A T C S a) : Curry_eq_d M B R z A T C S x := by
  intro hx y c p s u v hh
  obtain_dep ⟨hy, hcp, he, hu, hv⟩ := hh
  obtain_dep ⟨hs, hp, _⟩ := (two_step_mem_l h hcp).mp he.1
  have name {x t} (ht : Curry_d M B C x t) : Name_d M B t :=
    curry_name_l M hZF (fun c p s hc hcp => by
      obtain_dep ⟨hs, hp, _⟩ := (two_step_mem_l h hcp).mp hc
      exact ⟨hp.1, W, hs, h.closed⟩) ht
  let α : Formula 1 16 := .conj
    (two_step_m (.bound 10) (.bound 9) (.bound 8) (.bound 6) (.bound 15) (.bound 14) (.bound 5) (.bound 4) (.bound 3))
    (.conj (cond_order_m (.bound 4) (.bound 3) (.bound 4))
      (.conj (name_m (.bound 4) (.bound 2)) (.conj (name_m (.bound 4) (.bound 1))
        (.conj (eq_force_m (.bound 4) (.bound 3) (.bound 4) .newest (.bound 2) (.bound 1))
          (.conj (kpair_m .newest (.bound 7) (.bound 13))
            (.conj (curry_m (.bound 10) (.bound 4) (.bound 2) (.bound 12))
              (.conj (curry_m (.bound 10) (.bound 4) (.bound 1) (.bound 11))
                (curry_children_m (.bound 10) (.bound 9) (.bound 8) (.bound 15) (.bound 14) (.bound 4) (.bound 3) (.bound 2)))))))))
  have hα : α.FreeClosed := by
    simp only [α, Definitional.Formula.FreeClosed]
    exact_pack ⟨two_step_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      cond_order_m_freeClosed _ _ _ rfl rfl rfl, name_m_freeClosed _ _ rfl rfl,
      name_m_freeClosed _ _ rfl rfl, eq_force_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl,
      kpair_m_freeClosed _ _ _ rfl rfl rfl, curry_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
      curry_m_freeClosed _ _ _ _ rfl rfl rfl rfl,
      curry_children_m_freeClosed _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl⟩
  let e : Fin 5 → Term 16 := fun i => .bound ⟨i.val + 11, by omega⟩
  let ρ₀ := iter_eq_env_l A T s u v
  let ρ := (((((((fenv_l ρ₀ B R z p).push b).push W).push C).push S).push x).push y).push c
  apply forces_of_generics_l iter_eq_body_m iter_eq_closed_l α hα e
    (.bound 10) (.bound 9) (.bound 8) (.bound 7) (fun _ => rfl) rfl rfl rfl rfl
    ?_ hZF ρ O (Fin.cases (name hv) (Fin.cases (name hu)
      (Fin.cases (show Name_d M B s from ⟨W, hs, h.closed⟩) (Fin.cases hT (fun _ => ⟨W, h.root, h.closed⟩))))) hp.1 hp.2.1 ?_
  · intro N hN η K _ _ _ hraw U hU hpU ξ hξ
    simp only [α, Formula.satisfies_conj_iff, two_step_sat_l hN.1, cond_order_sat_l hN.1,
      name_sat_l N hN.1, eq_force_sat_l N hN.1, kpair_sat_l N hN.1,
      curry_sat_l N hN.1, curry_children_sat_l hN.1] at hraw
    obtain_dep ⟨hstep, J, hx', hy', he', hpair, hu', hv', hi⟩ := hraw
    let E := extension_l N hN (η.bound 10) (η.bound 9) (η.bound 8) U
    exact (eq_force_sat_l E (extension_ext_l K hN hU) ξ _ _ _ _ _ _).mpr
      (curry_eq_step_l K hN hU hstep J (hξ 4) (hξ 3) hx' hy' he' hpair hpU hu' hv' (hξ 2) (hξ 1) (hξ 0) hi)
  · simp only [α, Formula.satisfies_conj_iff, two_step_sat_l hZF.1, cond_order_sat_l hZF.1,
      name_sat_l M hZF.1, eq_force_sat_l M hZF.1, kpair_sat_l M hZF.1,
      curry_sat_l M hZF.1, curry_children_sat_l hZF.1]
    exact_pack ⟨h, L, hx, hy, he, hcp, hu, hv, ih⟩

/-- 二步条件 (p,s) 迫使原名称相等，则 p 迫使 s 在第二阶段迫使转换名称相等。 -/
theorem curry_forces_eq_l {x y c p s u v} (hx : Name_d M C x) (hy : Name_d M C y)
    (he : Eq_force_d M C S C c x y) (hcp : KPair_d M c p s)
    (hu : Curry_d M B C x u) (hv : Curry_d M B C y v) : Iter_eq_d M B R z A T p s u v := by
  let ρ : Env M 7 := ((((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push A).push T).push C).push S
  let φ : UnarySchema 7 := {
    code := closedₛ curry_eq_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have hφ a : φ.denote ρ a ↔ Curry_eq_d M B R z A T C S a := readₛ curry_eq_sat_l hZF.1 (ρ.push a) _ _ _ _ _ _ _ _
  have hall := entry_ind_l (check_ind_l M hZF) φ ρ (fun a ih => (hφ a).mpr
    (curry_eq_global_step_l O hZF h L hT (fun d f hd => (hφ d).mp (ih d f hd))))
  exact (hφ x).mp (hall x) hx y c p s u v ⟨hy, hcp, he, hu, hv⟩

omit hT in
/-- 首坐标进入泛型后，二步等号成为第一扩张内第二阶段的实际等号力迫。 -/
theorem curry_eq_push_l {U : M.Domain → Prop} (hU : Generic_d M B R z U)
    {Q D q a d : (extension_l M hZF B R z U).Domain} {x y c p s u v}
    (hA : Qval_d M B R z U A Q) (hT : Qval_d M B R z U T D)
    (hx : Name_d M C x) (hy : Name_d M C y) (he : Eq_force_d M C S C c x y)
    (hcp : KPair_d M c p s) (hp : U p) (hu : Curry_d M B C x u) (hv : Curry_d M B C y v)
    (hsq : Qval_d M B R z U s q) (hua : Qval_d M B R z U u a) (hvd : Qval_d M B R z U v d) :
    Eq_force_d (extension_l M hZF B R z U) Q D Q q a d :=
  (iter_eq_truth_l O hZF hU hA hT hsq hua hvd).mp
    ⟨p, hp, curry_forces_eq_l O hZF h L (qval_name_l hT) hx hy he hcp hu hv⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_Push

section _merged_1_PullSyntax
/-! # 反向二步等号传输的内部双模拟谓词

条件的首坐标迫使其第二坐标下的名称等号。把两个等号方向同时纳入关系，
其对称性成为直接的见证交换；后续证明再把此谓词分离为实际集合。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u

variable {M : SetTheory.Structure.{u}} in
set_predicate Curry_pull_d[M] / curry_pull_m (B R z A T C c x y) in M :=
  ⟪∃ p s u v, kpair_sat_l(c, p, s) ∧ curry_sat_l(B, C, x, u) ∧ curry_sat_l(B, C, y, v) ∧
    (iter_eq_sat_l(B, R, z, A, T, p, s, u, v) ∨ iter_eq_sat_l(B, R, z, A, T, p, s, v, u))⟫


theorem curry_pull_symm_l {M : SetTheory.Structure.{u}} {B R z A T C c x y}
    (h : Curry_pull_d M B R z A T C c x y) : Curry_pull_d M B R z A T C c y x := by
  obtain_dep ⟨p, s, u, v, hc, hu, hv, he⟩ := h
  exact_pack ⟨p, s, v, u, hc, hv, hu, he.symm⟩

variable {M : SetTheory.Structure.{u}} in
set_predicate Curry_pull_wit_d[M] / curry_pull_wit_m (B R z A T C S q a y) in M :=
  ⟪∃ r e f, below_sat_l(C, S, C, r, q) ∧ entry_sat_l(e, f, y) ∧ entry_sat_l(r, f, S) ∧
    curry_pull_sat_l(B, R, z, A, T, C, r, a, e)⟫


end YesMetaZFC.Model.Forcing.Internal
end _merged_1_PullSyntax

section _merged_2_PullMatch
/-! # 嵌套等号的第二阶段匹配提升

在首阶段泛型中解释嵌套等号，匹配后的条件和条目都回到原二步名称。
第一次真值定理再给出新的嵌套等号证书，作为内部双模拟的下一条边。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain} {U : M.Domain → Prop}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF) (hU : Generic_d M B R z U)
local_alias "E" => extension_l M hZF B R z U
include O hZF hU

theorem curry_pull_generic_match_l (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C)
    (hT : Name_d M B T) {x y c a d q p s} (hx : Name_d M C x) (hy : Name_d M C y)
    (hc : M.mem c C) (he : Curry_pull_d M B R z A T C c x y)
    (had : Entry_d M a d x) (hq : Below_d M C S C q c) (hqd : Entry_d M q d S)
    (hqp : KPair_d M q p s) (hp : U p) : Curry_pull_wit_d M B R z A T C S q a y := by
  have names {x t} (ht : Curry_d M B C x t) : Name_d M B t :=
    curry_name_l M hZF (fun c p s hc hcp => by
      obtain_dep ⟨hs, hp, _⟩ := (two_step_mem_l h hcp).mp hc
      exact ⟨hp.1, W, hs, h.closed⟩) ht
  obtain_dep ⟨Q, hA⟩ := name_value_l (R := R) (z := z) (U := U) (show Name_d M B A from ⟨W, h.root, h.closed⟩)
  obtain_dep ⟨D, hD⟩ := name_value_l (R := R) (z := z) (U := U) hT
  obtain_dep ⟨p₀, s₀, u, v, hcp, hu, hv, he⟩ := he
  obtain_dep ⟨hs₀, hp₀, _⟩ := (two_step_mem_l h hcp).mp hc
  obtain ⟨s₀', hs₀'⟩ := name_value_l (R := R) (z := z) (U := U) (show Name_d M B s₀ from ⟨W, hs₀, h.closed⟩)
  obtain_dep ⟨u', huu⟩ := name_value_l (R := R) (z := z) (U := U) (names hu)
  obtain_dep ⟨v', hvv⟩ := name_value_l (R := R) (z := z) (U := U) (names hv)
  have hqc := (two_step_le_l h hq.1 hc hqp hcp).mp hq.2.2
  have hp₀U := hU.upward p p₀ hp hp₀.1 hqc.1.2.2
  have hEN := preserves_zf_l O hZF hU
  have huN := curry_second_name_l O hZF hU h hx hu hA huu
  have hvN := curry_second_name_l O hZF hU h hy hv hA hvv
  have hEq : Eq_force_d E Q D Q s₀' u' v' := he.elim
    (fun he => (iter_eq_truth_l O hZF hU hA hD hs₀' huu hvv).mp ⟨p₀, hp₀U, he⟩)
    (fun he => eq_force_symm_l hEN hvN huN
      ((iter_eq_truth_l O hZF hU hA hD hs₀' hvv huu).mp ⟨p₀, hp₀U, he⟩))
  obtain_dep ⟨hs, _, hsm⟩ := (two_step_mem_l h hqp).mp hq.1
  obtain_dep ⟨s', hss⟩ := name_value_l (R := R) (z := z) (U := U) (show Name_d M B s from ⟨W, hs, h.closed⟩)
  have hsQ := (qval_mem_forcing_l O hZF hU hss hA).mp ⟨p, hp, hsm⟩
  have hss₀ := (rel_force_truth_l O hZF hU hss hs₀' hD).mp ⟨p, hp, hqc.2⟩
  have hdC := (name_entry_l M hx had).2
  obtain_dep ⟨pd, sd, hdp, hsd, hpd, _⟩ := (h.conditions d).mp hdC
  obtain_dep ⟨sd', hsdd⟩ := name_value_l (R := R) (z := z) (U := U) (show Name_d M B sd from ⟨W, hsd, h.closed⟩)
  have hqd' := (two_step_le_l h hq.1 hdC hqp hdp).mp hqd
  have hpdU := hU.upward p pd hp hpd.1 hqd'.1.2.2
  have hssd := (rel_force_truth_l O hZF hU hss hsdd hD).mp ⟨p, hp, hqd'.2⟩
  obtain_dep ⟨ua, hau, hua, _⟩ := two_step_curry_l M hZF h a
  obtain_dep ⟨a', hua'⟩ := name_value_l (R := R) (z := z) (U := U) hua
  have had' := (curry_val_entry_l O hZF hU h hu huu).mpr ⟨a, d, ua, pd, sd, had, hdC, hdp, hpdU, hau, hua', hsdd⟩
  have hsq : Below_d E Q D Q s' s₀' :=
    ⟨hsQ, fun hh => KP.mem_irrefl_d (ZF.modelsKP hEN) Q (hh ▸ hsQ), hss₀⟩
  obtain_dep ⟨r', e', f', hrs, hef, hrf, hae⟩ := ((eq_force_unfold_l E hEN huN hvN).mp hEq).2.1 a' sd' had' s' hsq hssd
  obtain_dep ⟨e, f, ve, pe, se, hef₀, hfC, hfp, hpe, hev, hve', hse'⟩ :=
    (curry_val_entry_l O hZF hU h hv hvv).mp hef
  obtain_dep ⟨r, l, t, hrl, hl, htr, hrq, hreff⟩ := two_step_common_l O hZF hU h L hA hD
    hq.1 hfC hqp hfp hp hpe hss hse' hrs.1 hrs.2.2 hrf
  obtain_dep ⟨k, hk, hit⟩ := (iter_eq_truth_l O hZF hU hA hD htr hua' hve').mpr hae
  obtain_dep ⟨j, hj, hjk, hjl⟩ := hU.directed k l hk hl
  have hj' := hU.proper j hj
  have hρ : ∀ w : Term 5, Name_d M B (w.eval (iter_eq_env_l A T t ua ve)) := by
    intro w
    cases w with
    | free _ => exact qval_name_l hA
    | bound i => exact Fin.cases (qval_name_l hve') (Fin.cases (qval_name_l hua')
        (Fin.cases (qval_name_l htr) (Fin.cases hT (fun _ => qval_name_l hA)))) i
  have hit' : Iter_eq_d M B R z A T j t ua ve :=
    (forces_regular_l O hZF iter_eq_body_m (iter_eq_env_l A T t ua ve) hρ).1 k j (hU.proper k hk).1 ⟨hj'.1, hj'.2, hjk⟩ hit
  obtain_dep ⟨w, hwj, hwr⟩ := two_step_lift_l O hZF h L hT hrq.1 hrl ⟨hj'.1, hj'.2, hjl⟩
  exact_pack ⟨w, e, f, below_trans_l L hq.1 hwr hrq, hef₀,
    (below_trans_l L hfC hwr hreff).2.2, j, t, ua, ve, hwj, hau, hev, Or.inl hit'⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_2_PullMatch

section _merged_3_Pull
/-! # 嵌套等号反射为原二步等号

先用有限参数反射取得原模型的匹配见证，再在名称闭支撑上分离实际双模拟。
其对称性及两侧匹配均已证明，因此嵌套等号与原二步等号精确等价。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z b A T W C S : M.Domain}
variable (O : Cond_order_d M B R z) (hZF : M.Models ZF)
variable (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (hT : Name_d M B T)
include O hZF h L hT

/-- 泛型中取得的匹配反射回原模型；调用者无需提供任何外部枚举或泛型。 -/
theorem curry_pull_match_l {x y c a d q} (hx : Name_d M C x) (hy : Name_d M C y)
    (hc : M.mem c C) (he : Curry_pull_d M B R z A T C c x y)
    (had : Entry_d M a d x) (hq : Below_d M C S C q c) (hqd : Entry_d M q d S) :
    Curry_pull_wit_d M B R z A T C S q a y := by
  obtain_dep ⟨p, s, hqp, _, hp, _⟩ := (h.conditions q).mp hq.1
  let ρ₀ : Env M 9 := ((((((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b).push A).push T).push W).push C).push S
  let ρ := (((((((ρ₀.push x).push y).push c).push a).push d).push q).push p).push s
  let α : Formula 1 17 := .conj
    (two_step_m (.bound 16) (.bound 15) (.bound 14) (.bound 13) (.bound 12) (.bound 11) (.bound 10) (.bound 9) (.bound 8))
    (.conj (cond_order_m (.bound 9) (.bound 8) (.bound 9))
      (.conj (name_m (.bound 16) (.bound 11)) (.conj (name_m (.bound 9) (.bound 7))
        (.conj (name_m (.bound 9) (.bound 6)) (.conj (.mem (.bound 5) (.bound 9))
          (.conj (curry_pull_m (.bound 16) (.bound 15) (.bound 14) (.bound 12) (.bound 11) (.bound 9) (.bound 5) (.bound 7) (.bound 6))
            (.conj (entry_m (.bound 4) (.bound 3) (.bound 7))
              (.conj (below_m (.bound 9) (.bound 8) (.bound 9) (.bound 2) (.bound 5))
                (.conj (entry_m (.bound 2) (.bound 3) (.bound 8)) (kpair_m (.bound 2) (.bound 1) .newest))))))))))
  let β : Formula 1 17 := curry_pull_wit_m (.bound 16) (.bound 15) (.bound 14) (.bound 12) (.bound 11)
    (.bound 9) (.bound 8) (.bound 2) (.bound 4) (.bound 6)
  have hα : α.FreeClosed := by
    simp only [α, Definitional.Formula.FreeClosed]
    exact_pack ⟨two_step_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      cond_order_m_freeClosed _ _ _ rfl rfl rfl, name_m_freeClosed _ _ rfl rfl,
      name_m_freeClosed _ _ rfl rfl, name_m_freeClosed _ _ rfl rfl, ⟨rfl, rfl⟩,
      curry_pull_m_freeClosed _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      entry_m_freeClosed _ _ _ rfl rfl rfl, below_m_freeClosed _ _ _ _ _ rfl rfl rfl rfl rfl,
      entry_m_freeClosed _ _ _ rfl rfl rfl, kpair_m_freeClosed _ _ _ rfl rfl rfl⟩
  have hβ : β.FreeClosed := curry_pull_wit_m_freeClosed _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  apply (curry_pull_wit_sat_l hZF.1 ρ (.bound 16) (.bound 15) (.bound 14) (.bound 12) (.bound 11)
    (.bound 9) (.bound 8) (.bound 2) (.bound 4) (.bound 6)).mp
  apply source_of_generics_l α β hα hβ (.bound 16) (.bound 15) (.bound 14) (.bound 1) rfl rfl rfl rfl
    ?_ hZF ρ O hp.1 hp.2.1 ?_
  · intro N hN η K hraw U hU hpU
    simp only [α, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, two_step_sat_l hN.1,
      cond_order_sat_l hN.1, name_sat_l N hN.1, curry_pull_sat_l hN.1, entry_sat_l N hN.1,
      below_sat_l N hN.1, kpair_sat_l N hN.1] at hraw
    obtain_dep ⟨hstep, J, hT', hx', hy', hc', he', had', hq', hqd', hqp'⟩ := hraw
    exact (curry_pull_wit_sat_l hN.1 η _ _ _ _ _ _ _ _ _ _).mpr
      (curry_pull_generic_match_l K hN hU hstep J hT' hx' hy' hc' he' had' hq' hqd' hqp' hpU)
  · simp only [α, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff, two_step_sat_l hZF.1,
      cond_order_sat_l hZF.1, name_sat_l M hZF.1, curry_pull_sat_l hZF.1, entry_sat_l M hZF.1,
      below_sat_l M hZF.1, kpair_sat_l M hZF.1]
    exact_pack ⟨h, L, hT, hx, hy, hc, he, had, hq, hqd, hqp⟩

/-- 条件 (p,s) 的嵌套等号证书在原模型内构成实际二步双模拟。 -/
theorem curry_forces_eq_pull_l {x y c p s u v} (hx : Name_d M C x) (hy : Name_d M C y)
    (hc : M.mem c C) (hcp : KPair_d M c p s) (hu : Curry_d M B C x u) (hv : Curry_d M B C y v)
    (he : Iter_eq_d M B R z A T p s u v) : Eq_force_d M C S C c x y := by
  obtain_dep ⟨Z, hxZ, hyZ, hZ⟩ := name_support_l M (KP.exists_pair (ZF.modelsKP hZF))
    (KP.exists_union (ZF.modelsKP hZF)) hx hy
  let ρ : Env M 6 := (((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push A).push T).push C
  let φ : BinarySchema 7 := {
    code := closedₛ curry_pull_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨F, hF⟩ := rel_separation_l hZF φ ρ C Z
  have hf q a d : Rel_d M F q a d ↔ M.mem q C ∧ M.mem a Z ∧ M.mem d Z ∧ Curry_pull_d M B R z A T C q a d := by
    simpa only [schema_eval, φ, curry_pull_sat_l hZF.1] using! hF q a d
  have symm {q a d} (had : Rel_d M F q a d) : Rel_d M F q d a := by
    obtain_dep ⟨hq, ha, hd, had⟩ := (hf q a d).mp had
    exact (hf q d a).mpr ⟨hq, hd, ha, curry_pull_symm_l had⟩
  have forth q a d (had : Rel_d M F q a d) : Match_d M false C S C F q a d := by
    obtain_dep ⟨hq, ha, hd, had⟩ := (hf q a d).mp had
    intro e f hef r hr hrf
    obtain_dep ⟨j, v, w, hj, hvw, hjw, hev⟩ := curry_pull_match_l O hZF h L hT ⟨Z, ha, hZ⟩ ⟨Z, hd, hZ⟩ hq had hef hr hrf
    exact_pack ⟨j, v, w, hj, hvw, hjw, (hf j e v).mpr
      ⟨hj.1, (supp_entry_l M hZ ha hef).1, (supp_entry_l M hZ hd hvw).1, hev⟩⟩
  refine ⟨hc, F, ?_, (hf c x y).mpr ⟨hc, hxZ, hyZ, p, s, u, v, hcp, hu, hv, Or.inl he⟩⟩
  intro q a d had
  refine ⟨forth q a d had, ?_⟩
  intro e f hef r hr hrf
  obtain_dep ⟨j, v, w, hj, hvw, hjw, hev⟩ := forth q d a (symm had) e f hef r hr hrf
  exact_pack ⟨j, v, w, hj, hvw, hjw, symm hev⟩

/-- 原二步等号与嵌套等号在每个真实二步条件上精确等价。 -/
theorem curry_forces_eq_iff_l {x y c p s u v} (hx : Name_d M C x) (hy : Name_d M C y)
    (hc : M.mem c C) (hcp : KPair_d M c p s) (hu : Curry_d M B C x u) (hv : Curry_d M B C y v) :
    Eq_force_d M C S C c x y ↔ Iter_eq_d M B R z A T p s u v :=
  ⟨fun he => curry_forces_eq_l O hZF h L hT hx hy he hcp hu hv,
    curry_forces_eq_pull_l O hZF h L hT hx hy hc hcp hu hv⟩

omit hT in
/-- 第一扩张中的等号力迫可反射到首坐标仍被泛型接受的二步加强。 -/
theorem curry_eq_pull_l {U : M.Domain → Prop} (hU : Generic_d M B R z U)
    {Q D q a d : (extension_l M hZF B R z U).Domain} {x y c p s u v}
    (hA : Qval_d M B R z U A Q) (hT : Qval_d M B R z U T D)
    (hx : Name_d M C x) (hy : Name_d M C y) (hc : M.mem c C)
    (hcp : KPair_d M c p s) (hp : U p) (hu : Curry_d M B C x u) (hv : Curry_d M B C y v)
    (hsq : Qval_d M B R z U s q) (hua : Qval_d M B R z U u a) (hvd : Qval_d M B R z U v d)
    (he : Eq_force_d (extension_l M hZF B R z U) Q D Q q a d) :
    ∃ w r, Below_d M C S C w c ∧ KPair_d M w r s ∧ U r ∧ Eq_force_d M C S C w x y := by
  obtain_dep ⟨k, hk, hit⟩ := (iter_eq_truth_l O hZF hU hA hT hsq hua hvd).mpr he
  obtain_dep ⟨r, hr, hrk, hrp⟩ := hU.directed k p hk hp
  have hr' := hU.proper r hr
  have hρ : ∀ t : Term 5, Name_d M B (t.eval (iter_eq_env_l A T s u v)) := by
    intro t
    cases t with
    | free _ => exact qval_name_l hA
    | bound i => exact Fin.cases (qval_name_l hvd) (Fin.cases (qval_name_l hua)
        (Fin.cases (qval_name_l hsq) (Fin.cases (qval_name_l hT) (fun _ => qval_name_l hA)))) i
  have hit' : Iter_eq_d M B R z A T r s u v :=
    (forces_regular_l O hZF iter_eq_body_m (iter_eq_env_l A T s u v) hρ).1 k r (hU.proper k hk).1 ⟨hr'.1, hr'.2, hrk⟩ hit
  obtain_dep ⟨w, hwr, hw⟩ := two_step_lift_l O hZF h L (qval_name_l hT) hc hcp ⟨hr'.1, hr'.2, hrp⟩
  exact_pack ⟨w, r, hw, hwr, hr, curry_forces_eq_pull_l O hZF h L (qval_name_l hT) hx hy hw.1 hwr hu hv hit'⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_3_Pull
