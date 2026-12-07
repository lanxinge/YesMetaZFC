import YesMetaZFC.SetTheory.Ideal.QuotientOrder
import YesMetaZFC.SetTheory.Ideal.ClubIntersection
import YesMetaZFC.Model.Forcing.CCC.Bounds
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! # CCC 强迫中的函数覆盖、生成理想、完备性、预稠密保持与函数代表

在任意满足内部可数链条件（或 μ-c.c.）的 ZFC 强迫扩张中，先通过对偶碰撞方法把
扩张中旧集合间的任意函数覆盖到地模型中的 μ-小纤维族；随后构造地模型理想 J 在
扩张中生成的理想 J_G，并在 μ = ω ∈ κ 与 J κ-完备下证明：J_G 在 e(κ) 上仍完备、
任意 J_G-商泛型都限制为原 J-商泛型、且扩张中的任意 D → θ 函数在某正集上等于旧函数。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v

/-- μ-c.c. 强迫把扩张中旧集合之间的任意函数覆盖到地模型 μ-小族。 -/
theorem ccc_fn_cover_l {M : SetTheory.Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) {μ b X Y : M.Domain}
    (hc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) μ B R z)
    (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    {F : (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain}
    (hF : Fn0_d (e X) (e Y) F) :
    ∃ P K, M.IsPowerSetOf P Y ∧ Fn0_d X P K ∧
      ∀ x C, M.mem x X → Rd_entry_d x C K →
        M.CardinalLessOrEqual (kpair_interpretation_l M hZFC.1
          (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) C μ ∧
        ∀ y, Rd_entry_d (e x) y F → y ∈ e C := by
  classical
  let hZF := ZFC.models_zf_l hZFC
  let hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B R z U
  have hE := preserves_zf_l O hZF hU
  have hEKP := ZF.modelsKP hE
  let J := kpair_interpretation_l E (extension_ext_l O hZF hU) (internal_pair_l O hZF hU)
  obtain_dep ⟨WYX, hWYX⟩ := KP.exists_unionOfTwo hEKP (e Y) (e X)
  let φT : BinarySchema 3 := {
    code := closedₛ .conj (.mem (.bound 1) (.bound 3)) (.conj (.mem .newest (.bound 2))
      (rd_entry0_m .newest (.bound 1) (.bound 4))) }
  let ρT : Env E 3 := ((⟨Fin.elim0, fun _ => F⟩ : Env E 0).push F).push (e Y) |>.push (e X)
  have hφT y x : φT.denote ρT y x ↔
      E.mem y (e Y) ∧ E.mem x (e X) ∧ Rd_entry_d x y F := by
    simp only [schema_eval, φT, ρT, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l hE.1, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push]
  obtain_dep ⟨FT, _, hFT_spec⟩ := ZF.exists_setRelationOn_of_denote hE J φT ρT WYX
  have specFT y x : Entry_d E y x FT ↔
      E.mem y (e Y) ∧ E.mem x (e X) ∧ Rd_entry_d x y F := by
    refine (hFT_spec y x).trans ⟨fun h => (hφT y x).mp h.2.2, fun h => ?_⟩
    exact ⟨(hWYX y).mpr (Or.inl h.1), (hWYX x).mpr (Or.inr h.2.1), (hφT y x).mpr h⟩
  obtain_dep ⟨f, _, hfval⟩ := value_name_l (R := R) (z := z) (U := U) FT
  let ρν : Env M 7 := ((((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b).push
    f).push X).push Y
  let ν : UnarySchema 7 := {
    code := closedₛ collision_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 1) .newest }
  have hν : Defined_d M (Collision_d M B R z b f X Y) :=
    ⟨7, ν, ρν, fun p => readₛ collision_sat_l M hZF.1 (ρν.push p) _ _ _ _ _ _ _ _⟩
  have hn : ¬ ∃ p, U p ∧ Collision_d M B R z b f X Y p := by
    rintro ⟨p, hp, x, y, v, hxX, hyY, hvY, hyv, hxy, hxv⟩
    have hyF := ((specFT (e y) (e x)).mp
      ((value_truth_l O hZF hU hb e he hv hfval y x).mp ⟨p, hp, hxy⟩)).2.2
    have hvF := ((specFT (e v) (e x)).mp
      ((value_truth_l O hZF hU hb e he hv hfval v x).mp ⟨p, hp, hxv⟩)).2.2
    exact hyv (hi (hF.2.2 (e x) ((he X (e x)).mpr ⟨x, hxX, rfl⟩)
      (e y) ((he Y (e y)).mpr ⟨y, hyY, rfl⟩)
      (e v) ((he Y (e v)).mpr ⟨v, hvY, rfl⟩) hyF hvF))
  obtain_dep ⟨p, hp, hneg⟩ := (generic_decide_l O hZF hU hν).elim (fun h => False.elim (hn h)) id
  let δ : Env M 6 := (((((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push z).push b).push
    f).push p
  let φ : BinarySchema 6 := {
    code := closedₛ .existsE (.conj (below_m (.bound 8) (.bound 7) (.bound 6) .newest (.bound 3))
      (value_m (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) .newest
        (.bound 1) (.bound 2))) }
  have hφ x y : φ.denote δ x y ↔ ∃ q, Below_d M B R z q p ∧ Value_d M B R z b f q y x := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      below_sat_l M hZF.1, value_sat_l M hZF.1]
    rfl
  obtain_dep ⟨P, hP, K, hK, hKfiber⟩ := ZF.fiber_function_l I hZF φ δ X Y
  have hK0 : Fn0_d X P K := fn0_of_function_l hKP hK
  refine ⟨P, K, hP, hK0, fun x C hxX hxC => ?_⟩
  have hCspec : ∀ y, M.mem y C ↔
      M.mem y Y ∧ ∃ q, Below_d M B R z q p ∧ Value_d M B R z b f q y x := fun y =>
    ((hKfiber x C).mp hxC).2 y |>.trans (and_congr_right fun _ => hφ x y)
  refine ⟨ccc_fiber_l O hZFC hc (hU.proper p hp).1 hxX hneg hCspec, fun y hy => ?_⟩
  obtain ⟨y₀, hy₀Y, rfl⟩ := (he Y y).mp (hF.bound_l hy).2
  have hFTmem : Entry_d E (e y₀) (e x) FT :=
    (specFT (e y₀) (e x)).mpr ⟨(he Y (e y₀)).mpr ⟨y₀, hy₀Y, rfl⟩,
      (he X (e x)).mpr ⟨x, hxX, rfl⟩, hy⟩
  obtain_dep ⟨q, hq, hqv⟩ := (value_truth_l O hZF hU hb e he hv hfval y₀ x).mpr hFTmem
  obtain_dep ⟨r, hr, hrp, hrq⟩ := hU.directed p q hp hq
  have hr' := hU.proper r hr
  have hy₀C : M.mem y₀ C := (hCspec y₀).mpr ⟨hy₀Y, r, ⟨hr'.1, hr'.2, hrp⟩,
    value_lower_l O b f y₀ x q r (hU.proper q hq).1 ⟨hr'.1, hr'.2, hrq⟩ hqv⟩
  exact (he C (e y₀)).mpr ⟨y₀, hy₀C, rfl⟩

/-- 扩张 E 中由原模型理想 J 在载体 D 上生成的理想。 -/
noncomputable def Id_gen_d {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain)
    (D J : M.Domain) (J_G : N.Domain) : Prop :=
  ∀ X, N.mem X J_G ↔ N.MemberSubset X (e D) ∧ ∃ A, M.mem A J ∧ N.MemberSubset X (e A)

/-- ZF 中对任意成员满单射存在由原理想生成的理想载体。 -/
theorem id_gen_exists_l {M : Structure.{u}} {N : Structure.{v}} (hZF : N.Models ZF)
    (e : M.Domain → N.Domain) (he : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (D J : M.Domain) : ∃ J_G, Id_gen_d e D J J_G := by
  obtain_dep ⟨P, hP⟩ := ZF.exists_powerSet hZF (e D)
  let φ : UnarySchema 1 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (Formula.subset (.bound 1) .newest)) }
  let ρ : Env N 1 := (⟨Fin.elim0, fun _ => e J⟩ : Env N 0).push (e J)
  obtain_dep ⟨J_G, hJG⟩ := ZF.separation_exists_d hZF φ ρ P
  refine ⟨J_G, fun X => (hJG X).trans (and_congr (hP X) ?_)⟩
  simp only [schema_read, φ, ρ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_subset_iff, Definitional.Term.eval_newest,
    Term.eval_bound_one_push, Term.eval_bound_two_push]
  exact ⟨fun ⟨Y, hYJ, hXY⟩ => let ⟨A, hAJ, heq⟩ := (he J Y).mp hYJ; ⟨A, hAJ, heq ▸ hXY⟩,
    fun ⟨A, hAJ, hXA⟩ => ⟨e A, (he J (e A)).mpr ⟨A, hAJ, rfl⟩, hXA⟩⟩

/-- 生成理想在地面集合上的成员迹与 J 一致，并保持理想与非主性。 -/
theorem id_gen_ideal_l {M : Structure.{u}} {N : Structure.{v}} (hZF : N.Models ZF)
    (e : M.Domain → N.Domain) (hi : Function.Injective e)
    (he : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {D J : M.Domain} {J_G : N.Domain}
    (hId : Id_ideal_d D J) (hGen : Id_gen_d e D J J_G) :
    (∀ A, M.MemberSubset A D → (N.mem (e A) J_G ↔ M.mem A J)) ∧
    Id_ideal_d (e D) J_G ∧
    (Id_nonprincipal_d D J → Id_nonprincipal_d (e D) J_G) := by
  have hmem {a b} : M.mem a b ↔ N.mem (e a) (e b) := (image_member_l e hi he).symm
  have hsub {A B} : M.MemberSubset A B ↔ N.MemberSubset (e A) (e B) := by
    constructor
    · intro h y hy
      obtain ⟨x, hx, rfl⟩ := (he A y).mp hy
      exact hmem.mp (h x hx)
    · intro h x hx
      exact hmem.mpr (h (e x) (hmem.mp hx))
  have htrace : ∀ A, M.MemberSubset A D → (N.mem (e A) J_G ↔ M.mem A J) := fun A hAD => by
    refine (hGen (e A)).trans ⟨fun ⟨_, B, hBJ, hAB⟩ => ?_, fun hAJ => ?_⟩
    · exact hId.1.2.2.1 B A hBJ (hsub.mpr hAB)
    · exact ⟨hsub.mp hAD, A, hAJ, fun _ h => h⟩
  refine ⟨htrace, ⟨⟨fun X hX => ((hGen X).mp hX).1, ?_, fun X Y hX hYX => ?_,
      fun X Y hX hY => ?_⟩, fun hDG => ?_⟩, fun hnp y hy => ?_⟩
  · obtain_dep ⟨o, ho, hoJ⟩ := hId.1.2.1
    exact ⟨e o, fun y hy => by obtain ⟨x, hx, rfl⟩ := (he o y).mp hy; exact ho x hx,
      (htrace o (fun x hx => (ho x hx).elim)).mpr hoJ⟩
  · obtain_dep ⟨_, A, hAJ, hXA⟩ := (hGen X).mp hX
    exact (hGen Y).mpr ⟨fun z hz => ((hGen X).mp hX).1 z (hYX z hz),
      A, hAJ, fun z hz => hXA z (hYX z hz)⟩
  · obtain_dep ⟨hXD, A, hAJ, hXA⟩ := (hGen X).mp hX
    obtain_dep ⟨hYD, B, hBJ, hYB⟩ := (hGen Y).mp hY
    obtain_dep ⟨C, hCJ, hCAB⟩ := hId.1.2.2.2 A B hAJ hBJ
    obtain_dep ⟨W, hW⟩ := KP.exists_unionOfTwo (ZF.modelsKP hZF) X Y
    refine ⟨W, (hGen W).mpr ⟨fun z hz => ((hW z).mp hz).elim (hXD z) (hYD z), C, hCJ, fun z hz => ?_⟩, hW⟩
    rcases (hW z).mp hz with hzX | hzY
    · obtain ⟨a, haA, rfl⟩ := (he A z).mp (hXA z hzX)
      exact hmem.mp ((hCAB a).mpr (Or.inl haA))
    · obtain ⟨b, hbB, rfl⟩ := (he B z).mp (hYB z hzY)
      exact hmem.mp ((hCAB b).mpr (Or.inr hbB))
  · exact hId.2 ((htrace D (fun _ h => h)).mp hDG)
  · obtain ⟨x, hxD, rfl⟩ := (he D y).mp hy
    obtain_dep ⟨s, hsJ, hsx⟩ := hnp x hxD
    refine ⟨e s, (htrace s (hId.1.1 s hsJ)).mpr hsJ, fun z => ⟨fun hz => ?_, fun heq => ?_⟩⟩
    · obtain ⟨w, hw, rfl⟩ := (he s z).mp hz
      exact ((hsx w).mp hw).symm ▸ rfl
    · exact heq ▸ hmem.mp ((hsx x).mpr rfl)

private theorem countable_ideal_union_l {M : Structure.{u}} (hZF : M.Models ZF)
    {κ ω D J C : M.Domain} (_hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hId : Id_ideal_d D J) (hComp : Id_complete_d κ D J)
    (hCJ : M.MemberSubset C J)
    (hCc : M.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP hZF)) C ω) :
    ∃ B, M.mem B J ∧ ∀ A, M.mem A C → M.MemberSubset A B := by
  classical
  let hKP := ZF.modelsKP hZF
  let I := kp_pair_l hKP
  by_cases hne : ∃ a₀, M.mem a₀ C
  · obtain ⟨a₀, ha₀C⟩ := hne
    obtain_dep ⟨g, hg⟩ := hCc
    let φ : BinarySchema 3 := {
      code := closedₛ .disj (.conj (.mem .newest (.bound 2))
          (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 4)))
        (.conj (.neg (.existsE (.conj (.mem .newest (.bound 3))
            (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 5)))))
          (Formula.extensionalEq .newest (.bound 3))) }
    let ρ : Env M 3 := ((⟨Fin.elim0, fun _ => g⟩ : Env M 0).push g).push a₀ |>.push C
    have hφ n A : φ.denote ρ n A ↔
        (M.mem A C ∧ M.PairMember I A n g) ∨
        ((¬ ∃ A', M.mem A' C ∧ M.PairMember I A' n g) ∧ A = a₀) := by
      simp only [schema_eval, φ, ρ, Formula.satisfies_disj_iff,
        Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_neg_iff,
        Formula.satisfies_exists_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
        Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
        Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
        Term.eval_bound_five_push]
    obtain_dep ⟨G, hG, hGread⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
      (source := ω) (target := J)
      (fun n _ => by
        by_cases hh : ∃ A', M.mem A' C ∧ M.PairMember I A' n g
        · obtain_dep ⟨A', hA'C, hA'n⟩ := hh
          exact ⟨A', (hφ n A').mpr (Or.inl ⟨hA'C, hA'n⟩)⟩
        · exact ⟨a₀, (hφ n a₀).mpr (Or.inr ⟨hh, rfl⟩)⟩)
      (fun n _ A₁ A₂ h₁ h₂ => by
        rcases (hφ n A₁).mp h₁ with h₁ | h₁ <;> rcases (hφ n A₂).mp h₂ with h₂ | h₂
        · exact hg.2 A₁ A₂ n h₁.2 h₂.2
        · exact False.elim (h₂.1 ⟨A₁, h₁⟩)
        · exact False.elim (h₁.1 ⟨A₂, h₂⟩)
        · exact h₁.2.trans h₂.2.symm)
      (fun n A _ h => by
        rcases (hφ n A).mp h with h | h
        · exact hCJ A h.1
        · exact h.2 ▸ hCJ a₀ ha₀C)
    obtain_dep ⟨B, hBJ, hB⟩ := hComp ω G hωκ (fn0_of_function_l hKP hG)
    refine ⟨B, hBJ, fun A hAC x hx => ?_⟩
    obtain_dep ⟨n, hnω, hAn⟩ := hg.1.2.2 A hAC
    obtain_dep ⟨A', _, hGA'⟩ := hG.2.2 n hnω
    have hAA' : A' = A := by
      rcases (hφ n A').mp ((hGread n A').mp hGA').2 with h | h
      · exact hg.2 A' A n h.2 hAn
      · exact False.elim (h.1 ⟨A, hAC, hAn⟩)
    exact (hB x).mpr ⟨hId.1.1 A (hCJ A hAC) x hx, n, A, hnω, hAA' ▸ hGA', hx⟩
  · obtain_dep ⟨o, ho, hoJ⟩ := hId.1.2.1
    exact ⟨o, hoJ, fun A hAC => False.elim (hne ⟨A, hAC⟩)⟩

/-- 在 ω ∈ κ 且 J κ-完备时，ω-c.c. 强迫保持生成理想在 e(κ) 上的完备性。 -/
theorem ccc_gen_complete_l {M : SetTheory.Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U : M.Domain → Prop}
    (hU : Generic_d M B R z U) {ω κ b D J : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z)
    (hb : U b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U s (e a))
    (hId : Id_ideal_d D J) (hComp : Id_complete_d κ D J)
    {J_G : (extension_l M (ZFC.models_zf_l hZFC) B R z U).Domain}
    (hGen : Id_gen_d e D J J_G) :
    Id_complete_d (e κ) (e D) J_G := by
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let E := extension_l M hZF B R z U
  have hEZFC := preserves_zfc_l O hZFC hU
  have hEZF := ZFC.models_zf_l hEZFC
  have hEKP := ZF.modelsKP hEZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let I_E := kpair_interpretation_l E hEZF.1 (KP.exists_pair hEKP)
  intro δ_E F_E hδκ hFE
  obtain ⟨δ, hδ, rfl⟩ := (he κ δ_E).mp hδκ
  let ρΦ : Env E 2 := ((⟨Fin.elim0, fun _ => F_E⟩ : Env E 0).push F_E).push (e J)
  let φΦ : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
      (Formula.subset .newest (.bound 1))) }
  have hφΦ i Y : φΦ.denote ρΦ i Y ↔ ∃ X, Rd_entry_d i X F_E ∧ E.MemberSubset X Y := by
    simp only [schema_eval, φΦ, ρΦ, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l hEZF.1, Formula.satisfies_subset_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_four_push]
    rfl
  obtain_dep ⟨Φ_E, hΦ_E, hΦread⟩ := ZFC.uniformize_formula_l I_E hEZFC φΦ ρΦ
    (X := e δ) (Y := e J) (fun i hiδ => by
      obtain_dep ⟨X, hXJG, hiX⟩ := hFE.2.1 i hiδ
      obtain_dep ⟨_, A, hAJ, hXA⟩ := (hGen X).mp hXJG
      exact ⟨e A, (he J (e A)).mpr ⟨A, hAJ, rfl⟩, (hφΦ i (e A)).mpr ⟨X, hiX, hXA⟩⟩)
  have hΦ0 := fn0_of_function_l hEKP hΦ_E
  obtain_dep ⟨P, K, hP, hK, hKcov⟩ := ccc_fn_cover_l O hZFC hU hc hb e hi he hv hΦ0
  let φB : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
      (Formula.forallMem .newest (Formula.subset .newest (.bound 2)))) }
  let ρB : Env M 2 := ((⟨Fin.elim0, fun _ => K⟩ : Env M 0).push K).push J
  have hφB i B : φB.denote ρB i B ↔
      ∃ C, Rd_entry_d i C K ∧ ∀ A, M.mem A C → M.MemberSubset A B := by
    simp only [schema_eval, φB, ρB, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_forallMem_iff,
      Formula.satisfies_subset_iff, Definitional.Term.eval_newest, Term.eval_bound_two_push,
      Term.eval_bound_four_push]
    rfl
  obtain_dep ⟨H, hH, hHread⟩ := ZFC.uniformize_formula_l I hZFC φB ρB (X := δ) (Y := J) (fun i hiδ => by
    obtain_dep ⟨C, _, hiC⟩ := hK.2.1 i hiδ
    have hCP := (hK.bound_l hiC).2
    have hCJ : M.MemberSubset C J := (hP C).mp hCP
    obtain_dep ⟨B_i, hB_iJ, hB_i⟩ := countable_ideal_union_l hZF hω hωκ hId hComp hCJ
      (hKcov i C hiδ hiC).1
    exact ⟨B_i, hB_iJ, (hφB i B_i).mpr ⟨C, hiC, hB_i⟩⟩)
  obtain_dep ⟨B_tot, hB_totJ, hB_tot⟩ := hComp δ H hδ (fn0_of_function_l hKP hH)
  let φU : UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 2) (.existsE (.conj
      (rd_entry0_m (.bound 1) .newest (.bound 3)) (.mem (.bound 2) .newest))) }
  let ρU : Env E 2 := ((⟨Fin.elim0, fun _ => e δ⟩ : Env E 0).push (e δ)).push F_E
  obtain_dep ⟨B_E, hBE⟩ := ZF.separation_exists_d hEZF φU ρU (e D)
  have specBE x : E.mem x B_E ↔
      E.mem x (e D) ∧ ∃ i A, E.mem i (e δ) ∧ Rd_entry_d i A F_E ∧ E.mem x A := by
    refine (hBE x).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φU, ρU, Formula.satisfies_existsMem_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l hEZF.1, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_two_push, Term.eval_bound_three_push]
    exact ⟨fun ⟨i, hi, A, hA⟩ => ⟨i, A, hi, hA⟩, fun ⟨i, A, hi, hA⟩ => ⟨i, hi, A, hA⟩⟩
  refine ⟨B_E, (hGen B_E).mpr ⟨fun x hx => ((specBE x).mp hx).1, B_tot, hB_totJ, fun x hx => ?_⟩, specBE⟩
  obtain_dep ⟨_, i, A, hiδ, hiA, hxA⟩ := (specBE x).mp hx
  obtain ⟨i₀, hi₀δ, rfl⟩ := (he δ i).mp hiδ
  obtain_dep ⟨C, _, hi₀C⟩ := hK.2.1 i₀ hi₀δ
  obtain_dep ⟨Y, _, hi₀Y⟩ := hΦ_E.2.2 (e i₀) hiδ
  obtain_dep ⟨X', hi₀X', hX'Y⟩ := (hφΦ (e i₀) Y).mp (hΦread (e i₀) Y hi₀Y)
  have hAX' : A = X' := hFE.2.2 (e i₀) hiδ A (hFE.bound_l hiA).2 X' (hFE.bound_l hi₀X').2 hiA hi₀X'
  have hYeC : E.mem Y (e C) := (hKcov i₀ C hi₀δ hi₀C).2 Y hi₀Y
  obtain ⟨A₀, hA₀C, rfl⟩ := (he C Y).mp hYeC
  obtain_dep ⟨B_i, _, hi₀Bi⟩ := hH.2.2 i₀ hi₀δ
  obtain_dep ⟨C', hi₀C', hCiBi⟩ := (hφB i₀ B_i).mp (hHread i₀ B_i hi₀Bi)
  have hCC' : C = C' := hK.2.2 i₀ hi₀δ C (hK.bound_l hi₀C).2 C' (hK.bound_l hi₀C').2 hi₀C hi₀C'
  have hA₀Bi : M.MemberSubset A₀ B_i := hCiBi A₀ (hCC' ▸ hA₀C)
  obtain ⟨z₀, hz₀A₀, rfl⟩ := (he A₀ x).mp (hX'Y x (hAX' ▸ hxA))
  exact (he B_tot (e z₀)).mpr ⟨z₀, (hB_tot z₀).mpr ⟨hId.1.1 B_i (hH.output_mem_of_pairMember hi₀Bi)
    z₀ (hA₀Bi z₀ hz₀A₀), i₀, B_i, hi₀δ, hi₀Bi, hA₀Bi z₀ hz₀A₀⟩, rfl⟩

/-- 在 ω ∈ κ 且 J κ-完备下，生成理想商的泛型滤子沿 e 限制回原理想商的泛型滤子。 -/
theorem ccc_gen_predense_l {M : SetTheory.Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U_B : M.Domain → Prop}
    (hUB : Generic_d M B R z U_B) {ω κ b D J Q_M R_M : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z)
    (hb : U_B b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U_B s (e a))
    (hId : Id_ideal_d D J) (hComp : Id_complete_d κ D J)
    (hQM : Id_pos_carrier_d D J Q_M)
    (hRM : ∀ p q, Entry_d M p q R_M ↔ M.mem p Q_M ∧ M.mem q Q_M ∧ M.MemberSubset p q)
    {J_G Q_E R_E : (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).Domain}
    (hGen : Id_gen_d e D J J_G)
    (hQE : Id_pos_carrier_d (e D) J_G Q_E)
    (hRE : ∀ p q, Entry_d (extension_l M (ZFC.models_zf_l hZFC) B R z U_B) p q R_E ↔
      (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).mem p Q_E ∧
      (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).mem q Q_E ∧
      (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).MemberSubset p q)
    {U : (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).Domain → Prop}
    (hU : Generic_d (extension_l M (ZFC.models_zf_l hZFC) B R z U_B) Q_E R_E Q_E U) :
    Generic_d M Q_M R_M Q_M (fun A => M.mem A Q_M ∧ U (e A)) := by
  classical
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B R z U_B
  have hEZFC := preserves_zfc_l O hZFC hUB
  have hEZF := ZFC.models_zf_l hEZFC
  have hEKP := ZF.modelsKP hEZF
  let I_E := kpair_interpretation_l E hEZF.1 (KP.exists_pair hEKP)
  have ⟨htrace, hIdG, _⟩ := id_gen_ideal_l hEZF e hi he hId hGen
  have hmem {a b} : M.mem a b ↔ E.mem (e a) (e b) := (image_member_l e hi he).symm
  have hDQM : M.mem D Q_M := (hQM D).mpr ⟨fun _ h => h, hId.2⟩
  have hDQE : E.mem (e D) Q_E := (hQE (e D)).mpr ⟨fun _ h => h, hIdG.2⟩
  have hUeD : U (e D) := by
    obtain_dep ⟨X, hXU⟩ := hU.inhabited
    have hXQE := (hU.proper X hXU).1
    exact hU.upward X (e D) hXU hDQE ((hRE X (e D)).mpr ⟨hXQE, hDQE, ((hQE X).mp hXQE).1⟩)
  refine ⟨fun A hA => ⟨hA.1, fun he => KP.mem_irrefl_d hKP Q_M (he ▸ hA.1)⟩,
    ⟨D, hDQM, hUeD⟩, fun p q hp hq hpq => ⟨hq, hU.upward (e p) (e q) hp.2 ((hQE (e q)).mpr ?_) ?_⟩,
    fun A B hA hB => ?_, fun A₀ hA₀ 𝒟 hdense => ?_⟩
  · have hqpos := (hQM q).mp hq
    exact ⟨fun y hy => by obtain ⟨x, hx, rfl⟩ := (he q y).mp hy; exact hmem.mp (hqpos.1 x hx),
      fun hj => hqpos.2 ((htrace q hqpos.1).mp hj)⟩
  · have hpQE := (hU.proper (e p) hp.2).1
    have hqpos := (hQM q).mp hq
    have hqQE : E.mem (e q) Q_E := (hQE (e q)).mpr
      ⟨fun y hy => by obtain ⟨x, hx, rfl⟩ := (he q y).mp hy; exact hmem.mp (hqpos.1 x hx),
        fun hj => hqpos.2 ((htrace q hqpos.1).mp hj)⟩
    exact (hRE (e p) (e q)).mpr ⟨hpQE, hqQE, fun y hy => by
      obtain ⟨x, hx, rfl⟩ := (he p y).mp hy
      exact hmem.mp (((hRM p q).mp hpq).2.2 x hx)⟩
  · obtain_dep ⟨C, hCU, hCA, hCB⟩ := hU.directed (e A) (e B) hA.2 hB.2
    obtain_dep ⟨W, hW⟩ := KP.intersection_exists_d hKP A B
    have hWQ : M.mem W Q_M := by
      refine (hQM W).mpr ⟨fun x hx => ((hQM A).mp hA.1).1 x ((hW x).mp hx).1, fun hWJ => ?_⟩
      have hCQE := (hU.proper C hCU).1
      have hCW : E.MemberSubset C (e W) := fun y hy => by
        obtain ⟨x, hxA, rfl⟩ := (he A y).mp (((hRE C (e A)).mp hCA).2.2 y hy)
        have hyB := ((hRE C (e B)).mp hCB).2.2 (e x) hy
        exact hmem.mp ((hW x).mpr ⟨hxA, hmem.mpr hyB⟩)
      exact ((hQE C).mp hCQE).2 (hIdG.1.2.2.1 (e W) C
        ((htrace W (fun x hx => ((hQM A).mp hA.1).1 x ((hW x).mp hx).1)).mpr hWJ) hCW)
    have hWQE : E.mem (e W) Q_E := (hQE (e W)).mpr ⟨fun y hy => by
        obtain ⟨x, hx, rfl⟩ := (he W y).mp hy
        exact hmem.mp (((hQM W).mp hWQ).1 x hx),
      fun hWJ => ((hQM W).mp hWQ).2 ((htrace W (fun x hx => ((hQM W).mp hWQ).1 x hx)).mp hWJ)⟩
    have hCUW : E.MemberSubset C (e W) := fun y hy => by
      obtain ⟨x, hxA, rfl⟩ := (he A y).mp (((hRE C (e A)).mp hCA).2.2 y hy)
      have hyB := ((hRE C (e B)).mp hCB).2.2 (e x) hy
      exact hmem.mp ((hW x).mpr ⟨hxA, hmem.mpr hyB⟩)
    exact ⟨W, ⟨hWQ, hU.upward C (e W) hCU hWQE ((hRE C (e W)).mpr ⟨(hU.proper C hCU).1, hWQE, hCUW⟩)⟩,
      (hRM W A).mpr ⟨hWQ, hA.1, fun x hx => ((hW x).mp hx).1⟩,
      (hRM W B).mpr ⟨hWQ, hB.1, fun x hx => ((hW x).mp hx).2⟩⟩
  · let φ𝒟 : UnarySchema 2 := { code := closedₛ .conj (.mem .newest (.bound 2)) (Formula.subset .newest (.bound 1)) }
    let ρ𝒟 : Env M 2 := ((⟨Fin.elim0, fun _ => Q_M⟩ : Env M 0).push Q_M).push A₀
    obtain ⟨𝒟', h𝒟'⟩ := ZF.separation_exists_d hZF φ𝒟 ρ𝒟 𝒟
    have spec𝒟 a : M.mem a 𝒟' ↔ M.mem a 𝒟 ∧ M.mem a Q_M ∧ M.MemberSubset a A₀ := by
      refine (h𝒟' a).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φ𝒟, ρ𝒟, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
        Formula.satisfies_subset_iff, Definitional.Term.eval_newest, Term.eval_bound_one_push,
        Term.eval_bound_two_push]
      rfl
    let φM : UnarySchema 1 := {
      code := closedₛ .existsE (.conj (.mem .newest (.bound 2)) (Formula.subset (.bound 1) .newest)) }
    let ρM : Env E 1 := (⟨Fin.elim0, fun _ => e 𝒟'⟩ : Env E 0).push (e 𝒟')
    obtain_dep ⟨ED, hED⟩ := ZF.separation_exists_d hEZF φM ρM Q_E
    have specED Y : E.mem Y ED ↔
        E.mem Y Q_E ∧ ∃ a, E.mem a (e 𝒟') ∧ E.MemberSubset Y a := by
      refine (hED Y).trans (and_congr_right fun _ => ?_)
      simp only [schema_read, φM, ρM, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_subset_iff, Definitional.Term.eval_newest,
        Term.eval_bound_one_push, Term.eval_bound_two_push]
      rfl
    have hDenseED : Dense_d E Q_E R_E Q_E (fun Y => E.mem Y ED) (e A₀) := by
      intro X hX
      have hXQE := hX.1
      have hXA₀ := ((hRE X (e A₀)).mp hX.2.2).2.2
      apply Classical.byContradiction
      intro hnone
      let ρΦ : Env E 2 := ((⟨Fin.elim0, fun _ => X⟩ : Env E 0).push X).push (e J)
      let φΦ : BinarySchema 2 := {
        code := closedₛ Formula.forallMem (.bound 3) (.imp (.mem .newest (.bound 2)) (.mem .newest (.bound 1))) }
      have hφΦ a Y : φΦ.denote ρΦ a Y ↔ ∀ x, E.mem x X → E.mem x a → E.mem x Y := by
        simp only [schema_eval, φΦ, ρΦ, Formula.satisfies_forallMem_iff,
          Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, Definitional.Term.eval_newest,
          Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push]
        rfl
      obtain_dep ⟨Φ_E, hΦ_E, hΦread⟩ := ZFC.uniformize_formula_l I_E hEZFC φΦ ρΦ
        (X := e 𝒟') (Y := e J) (fun a ha => by
          obtain_dep ⟨W, hW⟩ := KP.intersection_exists_d hEKP X a
          have hWJG : E.mem W J_G := Classical.byContradiction fun hnJG => hnone ⟨W, by
            have hWQE : E.mem W Q_E := (hQE W).mpr
              ⟨fun x hx => ((hQE X).mp hXQE).1 x ((hW x).mp hx).1, hnJG⟩
            exact ⟨⟨hWQE, fun he => KP.mem_irrefl_d hEKP Q_E (he ▸ hWQE),
                (hRE W X).mpr ⟨hWQE, hXQE, fun x hx => ((hW x).mp hx).1⟩⟩,
              (specED W).mpr ⟨hWQE, a, ha, fun x hx => ((hW x).mp hx).2⟩⟩⟩
          obtain_dep ⟨_, B₀, hB₀J, hWB₀⟩ := (hGen W).mp hWJG
          exact ⟨e B₀, (he J (e B₀)).mpr ⟨B₀, hB₀J, rfl⟩,
            (hφΦ a (e B₀)).mpr fun x hxX hxa => hWB₀ x ((hW x).mpr ⟨hxX, hxa⟩)⟩)
      obtain_dep ⟨P, K, hP, hK, hKcov⟩ := ccc_fn_cover_l O hZFC hUB hc hb e hi he hv
        (fn0_of_function_l hEKP hΦ_E)
      let φB : BinarySchema 2 := {
        code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
          (Formula.forallMem .newest (Formula.subset .newest (.bound 2)))) }
      let ρB : Env M 2 := ((⟨Fin.elim0, fun _ => K⟩ : Env M 0).push K).push J
      have hφB a B : φB.denote ρB a B ↔
          ∃ C, Rd_entry_d a C K ∧ ∀ c, M.mem c C → M.MemberSubset c B := by
        simp only [schema_eval, φB, ρB, Formula.satisfies_exists_iff,
          Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, Formula.satisfies_forallMem_iff,
          Formula.satisfies_subset_iff, Definitional.Term.eval_newest, Term.eval_bound_two_push,
          Term.eval_bound_four_push]
        rfl
      obtain_dep ⟨H, hH, hHread⟩ := ZFC.uniformize_formula_l I hZFC φB ρB (X := 𝒟') (Y := J) (fun a ha => by
        obtain_dep ⟨C, _, haC⟩ := hK.2.1 a ha
        obtain_dep ⟨B_a, hB_aJ, hB_a⟩ := countable_ideal_union_l hZF hω hωκ hId hComp
          ((hP C).mp (hK.bound_l haC).2) (hKcov a C ha haC).1
        exact ⟨B_a, hB_aJ, (hφB a B_a).mpr ⟨C, haC, hB_a⟩⟩)
      let φZ : UnarySchema 1 := {
        code := closedₛ .forallE (.forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 3))
          (.imp (.mem (.bound 2) (.bound 1)) (.mem (.bound 2) .newest)))) }
      obtain_dep ⟨Z, hZ⟩ := ZF.separation_exists_d hZF φZ ((⟨Fin.elim0, fun _ => H⟩ : Env M 0).push H) A₀
      have specZ x : M.mem x Z ↔
          M.mem x A₀ ∧ ∀ a B, Rd_entry_d a B H → M.mem x a → M.mem x B := by
        refine (hZ x).trans (and_congr_right fun _ => ?_)
        simp only [schema_read, φZ, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
          rd_entry0_sat_l hZF.1, Formula.satisfies_mem_iff, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Definitional.Term.eval_newest]
        rfl
      have hZA₀ : M.MemberSubset Z A₀ := fun x hx => ((specZ x).mp hx).1
      have hZD : M.MemberSubset Z D := fun x hx => ((hQM A₀).mp hA₀.1).1 x (hZA₀ x hx)
      have hZJ : M.mem Z J := by
        apply Classical.byContradiction
        intro hnZJ
        have hZQM : M.mem Z Q_M := (hQM Z).mpr ⟨hZD, hnZJ⟩
        obtain_dep ⟨a, haZ, ha𝒟⟩ := hdense Z ((id_below_iff_l hKP hRM hA₀.1).mpr ⟨hZQM, hZA₀⟩)
        have haQM : M.mem a Q_M := haZ.1
        have haA₀ : M.MemberSubset a A₀ := fun x hx => hZA₀ x (((hRM a Z).mp haZ.2.2).2.2 x hx)
        have ha𝒟' : M.mem a 𝒟' := (spec𝒟 a).mpr ⟨ha𝒟, haQM, haA₀⟩
        obtain_dep ⟨B_a, hB_aJ, haBa⟩ := hH.2.2 a ha𝒟'
        have haSub : M.MemberSubset a B_a := fun x hxa =>
          ((specZ x).mp (((hRM a Z).mp haZ.2.2).2.2 x hxa)).2 a B_a haBa hxa
        exact ((hQM a).mp haQM).2 (hId.1.2.2.1 B_a a hB_aJ haSub)
      have hXsubZ : E.MemberSubset X (e Z) := by
        intro y hyX
        obtain ⟨x, hxA₀, rfl⟩ := (he A₀ y).mp (hXA₀ y hyX)
        refine hmem.mp ((specZ x).mpr ⟨hxA₀, fun a B haB hxa => ?_⟩)
        have ha𝒟' : M.mem a 𝒟' := ((fn0_of_function_l hKP hH).bound_l haB).1
        obtain_dep ⟨C', haC', hC'B⟩ := (hφB a B).mp (hHread a B haB)
        obtain_dep ⟨C, _, haC⟩ := hK.2.1 a ha𝒟'
        have hCC' : C = C' :=
          hK.2.2 a ha𝒟' C (hK.bound_l haC).2 C' (hK.bound_l haC').2 haC haC'
        obtain_dep ⟨Y, _, haY⟩ := hΦ_E.2.2 (e a) ((he 𝒟' (e a)).mpr ⟨a, ha𝒟', rfl⟩)
        have hxY : E.mem (e x) Y := (hφΦ (e a) Y).mp (hΦread (e a) Y haY) (e x) hyX (hmem.mp hxa)
        obtain_dep ⟨c, hcC, heq⟩ := (he C Y).mp ((hKcov a C ha𝒟' haC).2 Y haY)
        have hxB : E.mem (e x) (e B) := by
          obtain_dep ⟨w, hwc, hwex⟩ := (he c (e x)).mp (heq ▸ hxY)
          cases hi hwex
          exact hmem.mp (hC'B c (hCC' ▸ hcC) x hwc)
        exact hmem.mpr hxB
      exact ((hQE X).mp hXQE).2 ((hGen X).mpr ⟨((hQE X).mp hXQE).1, Z, hZJ, hXsubZ⟩)
    obtain_dep ⟨Y, hYU, hYED⟩ := hU.meets (e A₀) hA₀.2 ED hDenseED
    obtain_dep ⟨hYQE, a, ha𝒟', hYa⟩ := (specED Y).mp hYED
    obtain ⟨a₀, ha₀𝒟', rfl⟩ := (he 𝒟' a).mp ha𝒟'
    have ⟨h𝒟a₀, ha₀QM, ha₀A₀⟩ := (spec𝒟 a₀).mp ha₀𝒟'
    have ha₀QE : E.mem (e a₀) Q_E := (hQE (e a₀)).mpr ⟨fun y hy => by
        obtain ⟨x, hx, rfl⟩ := (he a₀ y).mp hy
        exact hmem.mp (((hQM a₀).mp ha₀QM).1 x hx),
      fun hj => ((hQM a₀).mp ha₀QM).2 ((htrace a₀ ((hQM a₀).mp ha₀QM).1).mp hj)⟩
    exact ⟨a₀, ⟨ha₀QM, hU.upward Y (e a₀) hYU ha₀QE ((hRE Y (e a₀)).mpr ⟨hYQE, ha₀QE, hYa⟩)⟩, h𝒟a₀⟩

/-- ω-c.c. 下，扩张中从 e(D) 到旧序数 θ 的任意函数都在某商泛型条件 Y 上等于旧函数。 -/
theorem ccc_gen_fn_rep_l {M : SetTheory.Structure.{u}} {B R z : M.Domain}
    (O : Cond_order_d M B R z) (hZFC : M.Models ZFC) {U_B : M.Domain → Prop}
    (hUB : Generic_d M B R z U_B) {ω κ b D J θ : M.Domain}
    (hω : M.IsOmega ω) (hωκ : M.mem ω κ)
    (hc : Ccc_d M (kpair_interpretation_l M hZFC.1
      (KP.exists_pair (ZF.modelsKP (ZFC.models_zf_l hZFC)))) ω B R z)
    (hb : U_B b)
    (e : M.Domain → (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).Domain)
    (hi : Function.Injective e)
    (he : ∀ a y, y ∈ e a ↔ ∃ c, M.mem c a ∧ e c = y)
    (hv : ∀ a s, Check_d M b a s → Qval_d M B R z U_B s (e a))
    (hId : Id_ideal_d D J) (hComp : Id_complete_d κ D J) (hθ : M.IsOrdinal θ)
    {J_G Q_E R_E : (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).Domain}
    (hGen : Id_gen_d e D J J_G)
    (hQE : Id_pos_carrier_d (e D) J_G Q_E)
    (hRE : ∀ p q, Entry_d (extension_l M (ZFC.models_zf_l hZFC) B R z U_B) p q R_E ↔
      (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).mem p Q_E ∧
      (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).mem q Q_E ∧
      (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).MemberSubset p q)
    {U : (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).Domain → Prop}
    (hU : Generic_d (extension_l M (ZFC.models_zf_l hZFC) B R z U_B) Q_E R_E Q_E U)
    {f : (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).Domain}
    (hf : Fn0_d (e D) (e θ) f) :
    ∃ g, Fn0_d D θ g ∧ ∃ Y, U Y ∧
      ∀ y v, (extension_l M (ZFC.models_zf_l hZFC) B R z U_B).mem y Y →
        Rd_entry_d y v f → Rd_entry_d y v (e g) := by
  classical
  have hZF := ZFC.models_zf_l hZFC
  have hKP := ZF.modelsKP hZF
  let I := kpair_interpretation_l M hZF.1 (KP.exists_pair hKP)
  let E := extension_l M hZF B R z U_B
  have hEZF := preserves_zf_l O hZF hUB
  have hEKP := ZF.modelsKP hEZF
  let _ := hθ
  have ⟨_, hIdG, _⟩ := id_gen_ideal_l hEZF e hi he hId hGen
  have hCompG := ccc_gen_complete_l O hZFC hUB hω hωκ hc hb e hi he hv hId hComp hGen
  obtain_dep ⟨P, K, hP, hK, hKcov⟩ := ccc_fn_cover_l O hZFC hUB hc hb e hi he hv hf
  obtain ⟨P_ωθ, hP_ωθ⟩ := ZF.exists_cartesianProduct hZF I ω θ
  obtain ⟨P_ωθ_pow, hP_ωθ_pow⟩ := ZF.exists_powerSet hZF P_ωθ
  let φF : UnarySchema 2 := { code := closedₛ fn0_m (.bound 2) (.bound 1) .newest }
  let ρF : Env M 2 := ((⟨Fin.elim0, fun _ => ω⟩ : Env M 0).push ω).push θ
  obtain ⟨F_ωθ, hF_ωθ⟩ := ZF.separation_exists_d hZF φF ρF P_ωθ_pow
  have specF s : M.mem s F_ωθ ↔ M.MemberSubset s P_ωθ ∧ Fn0_d ω θ s := by
    refine (hF_ωθ s).trans (and_congr (hP_ωθ_pow s) ?_)
    simp only [schema_read, φF, ρF, fn0_sat_l hZF.1, Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_two_push]
    rfl
  let φS : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
      (.conj (fn0_m (.bound 3) .newest (.bound 1))
        (Formula.forallMem .newest (.existsE (.conj (.mem .newest (.bound 5))
          (rd_entry0_m .newest (.bound 1) (.bound 3))))))) }
  let ρS : Env M 2 := ((⟨Fin.elim0, fun _ => K⟩ : Env M 0).push K).push ω
  have hφS x s : φS.denote ρS x s ↔
      ∃ C, Rd_entry_d x C K ∧ Fn0_d ω C s ∧ ∀ v, M.mem v C → ∃ n, M.mem n ω ∧ Rd_entry_d n v s := by
    simp only [schema_eval, φS, ρS, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, fn0_sat_l hZF.1,
      Formula.satisfies_forallMem_iff, Formula.satisfies_mem_iff,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_five_push]
    rfl
  obtain_dep ⟨S_fn, hS_fn, hSread⟩ := ZFC.uniformize_formula_l I hZFC φS ρS
    (X := D) (Y := F_ωθ) (fun x hxD => by
      obtain_dep ⟨C, _, hxC⟩ := hK.2.1 x hxD
      have hCθ : M.MemberSubset C θ := (hP C).mp (hK.bound_l hxC).2
      obtain_dep ⟨v₀, _, hxv₀⟩ := hf.2.1 (e x) ((he D (e x)).mpr ⟨x, hxD, rfl⟩)
      obtain_dep ⟨y₀, hy₀C, _⟩ := (he C v₀).mp ((hKcov x C hxD hxC).2 v₀ hxv₀)
      obtain_dep ⟨j, hj⟩ := (hKcov x C hxD hxC).1
      let φsur : BinarySchema 3 := {
        code := closedₛ .disj (.conj (.mem .newest (.bound 2))
            (Formula.orderedPairMem kpair_convention_l .newest (.bound 1) (.bound 4)))
          (.conj (.neg (.existsE (.conj (.mem .newest (.bound 3))
              (Formula.orderedPairMem kpair_convention_l .newest (.bound 2) (.bound 5)))))
            (Formula.extensionalEq .newest (.bound 3))) }
      let ρsur : Env M 3 := ((⟨Fin.elim0, fun _ => j⟩ : Env M 0).push j).push y₀ |>.push C
      have hφsur n v : φsur.denote ρsur n v ↔
          (M.mem v C ∧ M.PairMember I v n j) ∨
          ((¬ ∃ v', M.mem v' C ∧ M.PairMember I v' n j) ∧ v = y₀) := by
        simp only [schema_eval, φsur, ρsur, Formula.satisfies_disj_iff,
          Formula.satisfies_conj_iff, Formula.satisfies_mem_iff,
          Formula.satisfies_orderedPairMem_iff I, Formula.satisfies_neg_iff,
          Formula.satisfies_exists_iff, Formula.satisfies_extensionalEq_iff_eq hZF.1,
          Definitional.Term.eval_newest, Term.eval_bound_zero_push, Term.eval_bound_one_push,
          Term.eval_bound_two_push, Term.eval_bound_three_push, Term.eval_bound_four_push,
          Term.eval_bound_five_push]
      obtain_dep ⟨s, hs, hsread⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φsur ρsur
        (source := ω) (target := C)
        (fun n _ => by
          by_cases hh : ∃ v', M.mem v' C ∧ M.PairMember I v' n j
          · obtain_dep ⟨v', hv'C, hv'n⟩ := hh
            exact ⟨v', (hφsur n v').mpr (Or.inl ⟨hv'C, hv'n⟩)⟩
          · exact ⟨y₀, (hφsur n y₀).mpr (Or.inr ⟨hh, rfl⟩)⟩)
        (fun n _ v₁ v₂ h₁ h₂ => by
          rcases (hφsur n v₁).mp h₁ with h₁ | h₁ <;> rcases (hφsur n v₂).mp h₂ with h₂ | h₂
          · exact hj.2 v₁ v₂ n h₁.2 h₂.2
          · exact False.elim (h₂.1 ⟨v₁, h₁⟩)
          · exact False.elim (h₁.1 ⟨v₂, h₂⟩)
          · exact h₁.2.trans h₂.2.symm)
        (fun n v _ h => by
          rcases (hφsur n v).mp h with h | h
          · exact h.1
          · exact h.2 ▸ hy₀C)
      have hs0 : Fn0_d ω C s := fn0_of_function_l hKP hs
      have hsθ : Fn0_d ω θ s := hs0.mono_target_l hCθ
      have hsF : M.mem s F_ωθ := (specF s).mpr ⟨fun q hq => by
        obtain_dep ⟨n, hn, v, hv, hcode⟩ := hsθ.1 q hq
        exact (hP_ωθ q).mpr ⟨n, hn, v, hv, hcode⟩, hsθ⟩
      refine ⟨s, hsF, (hφS x s).mpr ⟨C, hxC, hs0, fun v hvC => ?_⟩⟩
      obtain_dep ⟨n, hnω, hvn⟩ := hj.1.2.2 v hvC
      obtain_dep ⟨v', hv'C, hnv'⟩ := hs.2.2 n hnω
      have hvv' : v' = v := by
        rcases (hφsur n v').mp ((hsread n v').mp hnv').2 with h | h
        · exact hj.2 v' v n h.2 hvn
        · exact False.elim (h.1 ⟨v, hvC, hvn⟩)
      exact ⟨n, hnω, hvv' ▸ hnv'⟩)
  have hS0 := fn0_of_function_l hKP hS_fn
  obtain ⟨P_Dθ, hP_Dθ⟩ := ZF.exists_cartesianProduct hZF I D θ
  obtain ⟨P_Dθ_pow, hP_Dθ_pow⟩ := ZF.exists_powerSet hZF P_Dθ
  let φG : UnarySchema 2 := { code := closedₛ fn0_m (.bound 2) (.bound 1) .newest }
  let ρG : Env M 2 := ((⟨Fin.elim0, fun _ => D⟩ : Env M 0).push D).push θ
  obtain ⟨F_Dθ, hF_Dθ⟩ := ZF.separation_exists_d hZF φG ρG P_Dθ_pow
  have specG g : M.mem g F_Dθ ↔ M.MemberSubset g P_Dθ ∧ Fn0_d D θ g := by
    refine (hF_Dθ g).trans (and_congr (hP_Dθ_pow g) ?_)
    simp only [schema_read, φG, ρG, fn0_sat_l hZF.1, Definitional.Term.eval_newest, Term.eval_bound_one_push,
      Term.eval_bound_two_push]
    rfl
  let φGS : BinarySchema 3 := {
    code := closedₛ .conj (fn0_m (.bound 3) (.bound 2) .newest)
      (Formula.forallMem (.bound 3) (.existsE (.existsE
        (.conj (rd_entry0_m (.bound 2) (.bound 1) (.bound 7))
          (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
            (rd_entry0_m (.bound 4) .newest (.bound 1))))))) }
  let ρGS : Env M 3 := (((⟨Fin.elim0, fun _ => S_fn⟩ : Env M 0).push S_fn).push D).push θ
  have hφGS n g : φGS.denote ρGS n g ↔ Fn0_d D θ g ∧
      ∀ x, M.mem x D → ∃ s y, Rd_entry_d x s S_fn ∧ Rd_entry_d x y g ∧ Rd_entry_d n y s := by
    simp only [schema_eval, φGS, ρGS, Formula.satisfies_conj_iff, fn0_sat_l hZF.1,
      Formula.satisfies_forallMem_iff, Formula.satisfies_exists_iff, rd_entry0_sat_l hZF.1,
      Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_three_push, Term.eval_bound_four_push, Term.eval_bound_seven_push]
    rfl
  obtain_dep ⟨G_seq, hG_seq, hG_read⟩ := ZFC.uniformize_formula_l I hZFC φGS ρGS
    (X := ω) (Y := F_Dθ) (fun n hnω => by
      let φgn : BinarySchema 2 := {
        code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4))
          (rd_entry0_m (.bound 3) (.bound 1) .newest)) }
      let ρgn : Env M 2 := ((⟨Fin.elim0, fun _ => S_fn⟩ : Env M 0).push S_fn).push n
      have hφgn x y : φgn.denote ρgn x y ↔
          ∃ s, Rd_entry_d x s S_fn ∧ Rd_entry_d n y s := by
        simp only [schema_eval, φgn, ρgn, Formula.satisfies_exists_iff,
          Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1, Definitional.Term.eval_newest,
          Term.eval_bound_one_push, Term.eval_bound_two_push, Term.eval_bound_three_push,
          Term.eval_bound_four_push]
        rfl
      obtain_dep ⟨g, hg, hgread⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φgn ρgn
        (source := D) (target := θ)
        (fun x hxD => by
          obtain_dep ⟨s, hsF, hxs⟩ := hS0.2.1 x hxD
          have hsfn := (specF s).mp hsF |>.2
          obtain_dep ⟨y, _, hny⟩ := hsfn.2.1 n hnω
          exact ⟨y, (hφgn x y).mpr ⟨s, hxs, hny⟩⟩)
        (fun x hxD y₁ y₂ h₁ h₂ => by
          obtain_dep ⟨s₁, hxs₁, hny₁⟩ := (hφgn x y₁).mp h₁
          obtain_dep ⟨s₂, hxs₂, hny₂⟩ := (hφgn x y₂).mp h₂
          have hs12 : s₁ = s₂ :=
            hS0.2.2 x hxD s₁ (hS0.bound_l hxs₁).2 s₂ (hS0.bound_l hxs₂).2 hxs₁ hxs₂
          have hsfn := (specF s₂).mp (hS0.bound_l hxs₂).2 |>.2
          exact hsfn.2.2 n hnω y₁ (hsfn.bound_l (hs12 ▸ hny₁)).2
            y₂ (hsfn.bound_l hny₂).2 (hs12 ▸ hny₁) hny₂)
        (fun x y hxD h => by
          obtain_dep ⟨s, hxs, hny⟩ := (hφgn x y).mp h
          exact ((specF s).mp (hS0.bound_l hxs).2 |>.2.bound_l hny).2)
      have hg0 : Fn0_d D θ g := fn0_of_function_l hKP hg
      have hgF : M.mem g F_Dθ := (specG g).mpr ⟨fun q hq => by
        obtain_dep ⟨x, hx, y, hy, hcode⟩ := hg0.1 q hq
        exact (hP_Dθ q).mpr ⟨x, hx, y, hy, hcode⟩, hg0⟩
      refine ⟨g, hgF, (hφGS n g).mpr ⟨hg0, fun x hxD => ?_⟩⟩
      obtain_dep ⟨y, _, hxy⟩ := hg.2.2 x hxD
      obtain_dep ⟨s, hxs, hny⟩ := (hφgn x y).mp ((hgread x y).mp hxy).2
      exact ⟨s, y, hxs, hxy, hny⟩)
  have hmem {a b} : M.mem a b ↔ E.mem (e a) (e b) := (image_member_l e hi he).symm
  have hDQE : E.mem (e D) Q_E := (hQE (e D)).mpr ⟨fun _ h => h, hIdG.2⟩
  let φCov : UnarySchema 3 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 4)) (.existsE (.conj
      (rd_entry0_m (.bound 1) .newest (.bound 4))
      (Formula.forallMem (.bound 2) (.forallE (.imp (rd_entry0_m (.bound 1) .newest (.bound 5))
        (rd_entry0_m (.bound 1) .newest (.bound 2)))))))) }
  let ρCov : Env E 3 := ((⟨Fin.elim0, fun _ => e ω⟩ : Env E 0).push (e ω)).push (e G_seq) |>.push f
  obtain_dep ⟨E_cov, hEcov⟩ := ZF.separation_exists_d hEZF φCov ρCov Q_E
  have specCov Z : E.mem Z E_cov ↔ E.mem Z Q_E ∧ ∃ n g, E.mem n (e ω) ∧
      Rd_entry_d n g (e G_seq) ∧ ∀ y v, E.mem y Z → Rd_entry_d y v f → Rd_entry_d y v g := by
    refine (hEcov Z).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φCov, ρCov, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l hEZF.1, Formula.satisfies_forallMem_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Definitional.Term.eval_newest,
      Term.eval_bound_zero_push, Term.eval_bound_one_push, Term.eval_bound_two_push,
      Term.eval_bound_four_push, Term.eval_bound_five_push]
    exact ⟨fun ⟨n, hn, g, hg, h⟩ => ⟨n, g, hn, hg, fun y v hy hv => h y hy v hv⟩,
      fun ⟨n, g, hn, hg, h⟩ => ⟨n, hn, g, hg, fun y hy v hv => h y v hy hv⟩⟩
  have hDenseCov : Dense_d E Q_E R_E Q_E (fun Z => E.mem Z E_cov) (e D) := by
    intro X hX
    have hXQE := hX.1
    apply Classical.byContradiction
    intro hnone
    let ρAm : Env E 3 := ((⟨Fin.elim0, fun _ => X⟩ : Env E 0).push X).push (e G_seq) |>.push f
    let ψAm : BinarySchema 3 := {
      code := closedₛ .forallE (.iff (.mem .newest (.bound 1))
        (.conj (.mem .newest (.bound 5)) (.existsE (.conj
          (rd_entry0_m (.bound 3) .newest (.bound 5))
          (.forallE (.imp (rd_entry0_m (.bound 2) .newest (.bound 5))
            (rd_entry0_m (.bound 2) .newest (.bound 1)))))))) }
    have hψAm n A : ψAm.denote ρAm n A ↔ ∀ y, E.mem y A ↔ E.mem y X ∧
        ∃ g, Rd_entry_d n g (e G_seq) ∧ ∀ v, Rd_entry_d y v f → Rd_entry_d y v g := by
      simp only [schema_eval, ψAm, ρAm, Formula.satisfies_forall_iff,
        Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_conj_iff,
        Formula.satisfies_exists_iff, rd_entry0_sat_l hEZF.1, Formula.satisfies_imp_iff,
        Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
        Term.eval_bound_three_push, Term.eval_bound_five_push]
      rfl
    let I_E := kpair_interpretation_l E hEZF.1 (KP.exists_pair hEKP)
    let φSep : UnarySchema 3 := {
      code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
        (.forallE (.imp (rd_entry0_m (.bound 2) .newest (.bound 5))
          (rd_entry0_m (.bound 2) .newest (.bound 1))))) }
    obtain_dep ⟨F_A, hFA, hFAread⟩ := ZF.exists_setFunctionFromTo_of_denote hEZF I_E ψAm ρAm
      (source := e ω) (target := J_G)
      (fun n hnω => by
        obtain ⟨n₀, hn₀, rfl⟩ := (he ω n).mp hnω
        obtain_dep ⟨g₀, hgn₀, hn₀g₀⟩ := hG_seq.2.2 n₀ hn₀
        obtain_dep ⟨A, hA⟩ := ZF.separation_exists_d hEZF φSep
          (((⟨Fin.elim0, fun _ => e G_seq⟩ : Env E 0).push f).push (e G_seq) |>.push (e n₀)) X
        have specA y : E.mem y A ↔ E.mem y X ∧
            ∃ g, Rd_entry_d (e n₀) g (e G_seq) ∧ ∀ v, Rd_entry_d y v f → Rd_entry_d y v g := by
          refine (hA y).trans (and_congr_right fun _ => ?_)
          simp only [schema_read, φSep, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
            rd_entry0_sat_l hEZF.1, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
            Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
            Term.eval_bound_three_push, Term.eval_bound_five_push]
          rfl
        have hAX : E.MemberSubset A X := fun y hy => ((specA y).mp hy).1
        have hAQE : E.MemberSubset A (e D) := fun y hy => ((hQE X).mp hXQE).1 y (hAX y hy)
        exact ⟨A, (hψAm (e n₀) A).mpr specA⟩)
      (fun n _ A₁ A₂ h₁ h₂ => hEZF.1.eq_of_same_members A₁ A₂ fun y =>
        ((hψAm n A₁).mp h₁ y).trans ((hψAm n A₂).mp h₂ y).symm)
      (fun n A hn h => by
        obtain ⟨n₀, hn₀, rfl⟩ := (he ω n).mp hn
        obtain_dep ⟨g₀, _, hn₀g₀⟩ := hG_seq.2.2 n₀ hn₀
        obtain_dep ⟨A', hA'⟩ := ZF.separation_exists_d hEZF φSep
          (((⟨Fin.elim0, fun _ => e G_seq⟩ : Env E 0).push f).push (e G_seq) |>.push (e n₀)) X
        have specA' y : E.mem y A' ↔ E.mem y X ∧
            ∃ g, Rd_entry_d (e n₀) g (e G_seq) ∧ ∀ v, Rd_entry_d y v f → Rd_entry_d y v g := by
          refine (hA' y).trans (and_congr_right fun _ => ?_)
          simp only [schema_read, φSep, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
            rd_entry0_sat_l hEZF.1, Formula.satisfies_forall_iff, Formula.satisfies_imp_iff,
            Definitional.Term.eval_newest, Term.eval_bound_one_push, Term.eval_bound_two_push,
            Term.eval_bound_three_push, Term.eval_bound_five_push]
          rfl
        have hAA' : A = A' := hEZF.1.eq_of_same_members A A' fun y =>
          ((hψAm (e n₀) A).mp h y).trans (specA' y).symm
        subst hAA'
        have hAX : E.MemberSubset A X := fun y hy => ((specA' y).mp hy).1
        have hAQE : E.MemberSubset A (e D) := fun y hy => ((hQE X).mp hXQE).1 y (hAX y hy)
        exact Classical.byContradiction fun hnJG => hnone ⟨A,
          ⟨(hQE A).mpr ⟨hAQE, hnJG⟩, fun he => KP.mem_irrefl_d hEKP Q_E (he ▸ (hQE A).mpr ⟨hAQE, hnJG⟩),
            (hRE A X).mpr ⟨(hQE A).mpr ⟨hAQE, hnJG⟩, hXQE, hAX⟩⟩,
          (specCov A).mpr ⟨(hQE A).mpr ⟨hAQE, hnJG⟩, e n₀, e g₀, hn, by
            obtain_dep ⟨p₀, hp₀, hp₀G⟩ := hn₀g₀
            exact ⟨e p₀, image_kpair_l e he hp₀, hmem.mp hp₀G⟩, fun y v hyA hyvf => by
            obtain_dep ⟨_, g', hg', hsub⟩ := (specA' y).mp hyA
            obtain_dep ⟨p', hp', hp'G⟩ := hg'
            obtain ⟨p'₀, hp'₀, rfl⟩ := (he G_seq p').mp hp'G
            obtain_dep ⟨a', _, b', _, hab'⟩ := (fn0_of_function_l hKP hG_seq).1 p'₀ hp'₀
            obtain ⟨ha', rfl⟩ := kpair_injective_l E (image_kpair_l e he hab') hp'
            cases hi ha'
            have heq : b' = g₀ := hG_seq.1.2 n₀ b' g₀ ⟨p'₀, hab', hp'₀⟩ hn₀g₀
            exact congrArg e heq ▸ hsub v hyvf⟩⟩)
    obtain_dep ⟨B_E, hBEJG, hBE⟩ := hCompG (e ω) F_A ((he κ (e ω)).mpr ⟨ω, hωκ, rfl⟩)
      (fn0_of_function_l hEKP hFA)
    apply ((hQE X).mp hXQE).2
    refine hIdG.1.2.2.1 B_E X hBEJG fun y hyX => (hBE y).mpr ⟨((hQE X).mp hXQE).1 y hyX, ?_⟩
    obtain ⟨x, hxD, rfl⟩ := (he D y).mp (((hQE X).mp hXQE).1 y hyX)
    obtain_dep ⟨v, hvθ, hfv⟩ := hf.2.1 (e x) ((he D (e x)).mpr ⟨x, hxD, rfl⟩)
    obtain_dep ⟨C, _, hxC⟩ := hK.2.1 x hxD
    obtain_dep ⟨v₀, hv₀C, hve⟩ := (he C v).mp ((hKcov x C hxD hxC).2 v hfv)
    subst v
    obtain_dep ⟨s, _, hxs⟩ := hS0.2.1 x hxD
    obtain_dep ⟨C', hxC', hsfn0, hsonto⟩ := (hφS x s).mp (hSread x s hxs)
    have hCC' : C = C' :=
      hK.2.2 x hxD C (hK.bound_l hxC).2 C' (hK.bound_l hxC').2 hxC hxC'
    obtain_dep ⟨n₀, hn₀ω, hn₀v₀⟩ := hsonto v₀ (hCC' ▸ hv₀C)
    obtain_dep ⟨g₀, _, hn₀g₀⟩ := hG_seq.2.2 n₀ hn₀ω
    obtain_dep ⟨A, _, hAn₀⟩ := hFA.2.2 (e n₀) ((he ω (e n₀)).mpr ⟨n₀, hn₀ω, rfl⟩)
    have hgspec := (hφGS n₀ g₀).mp (hG_read n₀ g₀ hn₀g₀)
    obtain_dep ⟨s', y', hxs', hxy', hn₀y'⟩ := hgspec.2 x hxD
    have hss' : s = s' :=
      hS0.2.2 x hxD s (hS0.bound_l hxs).2 s' (hS0.bound_l hxs').2 hxs hxs'
    have hy'v₀ : y' = v₀ := by
      have hsfn := (specF s).mp (hS0.bound_l hxs).2 |>.2
      exact hsfn.2.2 n₀ hn₀ω y' (hsfn.bound_l (hss' ▸ hn₀y')).2
        v₀ (hsfn.bound_l hn₀v₀).2 (hss' ▸ hn₀y') hn₀v₀
    have hxg₀ : Rd_entry_d (e x) (e v₀) (e g₀) := by
      obtain_dep ⟨q₀, hq₀, hq₀g⟩ := hy'v₀ ▸ hxy'
      exact ⟨e q₀, image_kpair_l e he hq₀, hmem.mp hq₀g⟩
    have heGmem : Rd_entry_d (e n₀) (e g₀) (e G_seq) := by
      obtain_dep ⟨p₀, hp₀, hp₀G⟩ := hn₀g₀
      exact ⟨e p₀, image_kpair_l e he hp₀, hmem.mp hp₀G⟩
    refine ⟨e n₀, A, (he ω (e n₀)).mpr ⟨n₀, hn₀ω, rfl⟩, hAn₀,
      ((hψAm (e n₀) A).mp ((hFAread (e n₀) A).mp hAn₀).2 (e x)).mpr ⟨hyX, e g₀, heGmem, fun w hw => ?_⟩⟩
    have hwv₀ : w = e v₀ := hf.2.2 (e x) ((he D (e x)).mpr ⟨x, hxD, rfl⟩)
      w (hf.bound_l hw).2 (e v₀) (hf.bound_l hfv).2 hw hfv
    exact hwv₀ ▸ hxg₀
  obtain ⟨X₀, hX₀U⟩ := hU.inhabited
  have hUeD : U (e D) := hU.upward X₀ (e D) hX₀U hDQE
    ((hRE X₀ (e D)).mpr ⟨(hU.proper X₀ hX₀U).1, hDQE, ((hQE X₀).mp (hU.proper X₀ hX₀U).1).1⟩)
  obtain_dep ⟨Z, hZU, hZcov⟩ := hU.meets (e D) hUeD E_cov hDenseCov
  obtain_dep ⟨_, n, g, hnω, hng, hmatch⟩ := (specCov Z).mp hZcov
  obtain ⟨n₀, hn₀ω, rfl⟩ := (he ω n).mp hnω
  obtain_dep ⟨p, hp, hpG⟩ := hng
  obtain ⟨p₀, hp₀, rfl⟩ := (he G_seq p).mp hpG
  obtain_dep ⟨a₀, _, g₀, _, hap₀⟩ := (fn0_of_function_l hKP hG_seq).1 p₀ hp₀
  obtain ⟨ha₀, rfl⟩ := kpair_injective_l E (image_kpair_l e he hap₀) hp
  cases hi ha₀
  exact ⟨g₀, ((hφGS n₀ g₀).mp (hG_read n₀ g₀ ⟨p₀, hap₀, hp₀⟩)).1, Z, hZU, hmatch⟩

end YesMetaZFC.SetTheory.Ideal
