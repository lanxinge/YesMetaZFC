import YesMetaZFC.SetTheory.Combinatorics.BlockDiagonal
import YesMetaZFC.SetTheory.Combinatorics.PointExtraction
import YesMetaZFC.SetTheory.Card.BoundedComparison

/-! # 内部有限包归纳与理想正集的正交抽取 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Bl_packets_d / bl_packets_m (B k D) in M using I :=
  ⟪∀ A ∈ D, Formula.satisfies_equinumerous_iff(k, A) ∧ ∃ V ∈ B, A ⊆ V⟫

set_predicate Bl_miss_d / bl_miss_m (F b T) in M :=
  ⟪∀ x ∈ T, x ∉ b ∧ ∀ e ∈ F, x ∉ e⟫

set_predicate Bl_avoid_d / bl_avoid_m (ω E D) in M using I :=
  ⟪∀ F, F ⊆ E → finite_sat_l(ω, F) → ∀ b ∈ ω, ∃ T ∈ D, Bl_miss_d(F, b, T)⟫

set_predicate Bl_extract_d / bl_extract_m (ω B E k) in M using I :=
  ⟪(∃ j, j ∈ k) → ∀ D, Bl_packets_d(B, k, D) → Bl_avoid_d(ω, E, D) →
    ∃ Q, Q ⊆ ω ∧ Fe_late_d(ω, D, Q) ∧ ∀ e ∈ E, Fe_orth_d(ω, Q, e)⟫

private set_predicate Bl_project_d / bl_project_m (A X m) in M :=
  ⟪m ∈ A ∧ (∀ x ∈ A, x ∈ m ∨ Formula.satisfies_extensionalEq_iff_eq(x, m)) ∧
    ∀ x, x ∈ X ↔ x ∈ A ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x, m)⟫

private set_predicate Bl_lift_d / bl_lift_m (D F X A m) in M :=
  ⟪A ∈ D ∧ (∀ x ∈ A, ∀ e ∈ F, x ∉ e) ∧ Bl_project_d(A, X, m)⟫

private set_predicate Bl_proj_set_d / bl_proj_set_m (D F X) in M :=
  ⟪∃ A m, Bl_lift_d(D, F, X, A, m)⟫

private set_predicate Bl_extra_d / bl_extra_m (D F Q m) in M :=
  ⟪∃ A X, Bl_lift_d(D, F, X, A, m) ∧ X ⊆ Q⟫

omit I in
private theorem bl_nat_succ_l (Z : M.Models ZF) {ω n k} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hk : M.SuccessorOf k n) : M.mem k ω := by
  obtain ⟨j, hj, hjω⟩ := hω.1.2 n hn
  exact hj.eq Z.1 hk ▸ hjω

private theorem bl_packet_size_l (Z : M.Models ZF) {ω n T}
    (hn : M.mem n ω) (hne : ∃ i, M.mem i n) (h : M.Equinumerous I n T) :
    Finite_d I ω T ∧ ∃ x, M.mem x T := by
  obtain ⟨G, hG⟩ := h.symm Z I
  obtain ⟨_, hF⟩ := h
  obtain ⟨i, hi⟩ := hne
  exact ⟨⟨n, hn, G, hG.1⟩, (hF.1.1.2.2 i hi).imp fun x hx => hx.1⟩

private theorem bl_delete_card_l (Z : M.Models ZF) {ω n k A X m} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hk : M.SuccessorOf k n) (hA : M.Equinumerous I k A)
    (hm : M.mem m A) (hX : ∀ x, M.mem x X ↔ M.mem x A ∧ x ≠ m) :
    M.Equinumerous I n X := by
  let K := ZF.modelsKP Z
  let o := hω.isOrdinal K
  obtain ⟨G, hG⟩ := hA.symm Z I
  have hle := ZF.delete_bound_l I Z hk ⟨G, hG.1⟩ hm hX
  obtain ⟨j, F, hj, hF⟩ := ZF.bounded_cardinal_l I Z (o.mem hn) hle
  have eq : M.Equinumerous I j X := ⟨F, hF⟩
  rcases KP.ordinal_trichotomy_l K hj.1 (o.mem hn) with rfl | h | h
  · exact eq
  · obtain ⟨s, hs, _⟩ := hω.1.2 j (o.transitive n hn j h)
    obtain ⟨H, hH⟩ := eq.symm Z I
    have hi : ∀ x, M.mem x A ↔ M.mem x X ∨ x = m := by
      intro x
      rw [hX x]
      exact ⟨fun hx => (Classical.em (x = m)).elim Or.inr (fun h => Or.inl ⟨hx, h⟩),
        fun h => h.elim And.left (fun he => he.symm ▸ hm)⟩
    obtain ⟨_, hAs⟩ := ZF.insert_bound_l I Z hs ⟨H, hH.1⟩ hi
    obtain ⟨_, hsn⟩ := ZF.exists_inclusionInjection Z I (source := s) (target := n) (fun x hx =>
      ((hs x).mp hx).elim ((o.mem hn).transitive j h x) (fun hx => Z.1.eq_of_same_members x j hx ▸ h))
    obtain ⟨_, hAn⟩ := ZF.exists_compositionInjection Z I hAs hsn
    obtain ⟨_, hKA⟩ := hA
    exact (ZF.finite_ordinal_not_le_l I Z hω k (bl_nat_succ_l Z hω hn hk) n hk.predecessor_mem (ZF.exists_compositionInjection Z I hKA.1 hAn)).elim
  · obtain ⟨_, hXn⟩ := hle
    exact (ZF.cardinal_not_le_member_l I Z hj h (ZF.exists_compositionInjection Z I hF.1 hXn)).elim

private theorem bl_project_exists_l (Z : M.Models ZF) {ω n k A} (hω : M.IsOmega ω)
    (hn : M.mem n ω) (hk : M.SuccessorOf k n) (hA : M.MemberSubset A ω)
    (h : M.Equinumerous I k A) : ∃ X m, Bl_project_d A X m := by
  obtain ⟨hf, hne⟩ := bl_packet_size_l I Z (bl_nat_succ_l Z hω hn hk) ⟨n, hk.predecessor_mem⟩ h
  obtain ⟨m, hm, hmax⟩ := ZF.finite_max_l I Z hω (hω.isOrdinal (ZF.modelsKP Z)) hf hA hne
  obtain ⟨X, hX⟩ := ZF.erase_set_l Z m A
  exact ⟨X, m, hm, hmax, hX⟩

/-- 固定大小的候选包的单点情形就是正集上的单点抽取。 -/
theorem bl_packets_one_l (Z : M.Models ZFC) {ω W k P N B E κ a o} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ)
    (hE : M.CardinalLessOrEqual I E a) (ad : Fe_ad_d I ω E) (hB : Bl_family_d I ω W B)
    (ho : ∀ x, ¬ M.mem x o) (hk : M.SuccessorOf k o) :
    Bl_extract_d I ω B E k := by
  let z := ZFC.models_zf_l Z
  intro _ D hD avoid
  obtain ⟨V, hV⟩ := KP.exists_union (ZF.modelsKP z) D
  have hVo : M.MemberSubset V ω := by
    intro x hx
    obtain ⟨T, hT, hx⟩ := (hV x).mp hx
    obtain ⟨_, U, hU, hTU⟩ := hD T hT
    exact hB.1 x ((hB.2.2 U hU).1 x (hTU x hx))
  have one T (hT : M.mem T D) : ∃ x, ∀ y, M.mem y T ↔ y = x := by
    obtain ⟨G, hg⟩ := (hD T hT).1
    obtain ⟨x, hx, hox⟩ := hg.1.1.2.2 o hk.predecessor_mem
    refine ⟨x, fun y => ⟨fun hy => ?_, fun eq => eq.symm ▸ hx⟩⟩
    obtain ⟨j, hj, hjy⟩ := hg.2 y hy
    have eq := z.1.eq_of_same_members j o (((hk j).mp hj).resolve_left (ho j))
    exact hg.1.1.1.2 o y x (eq ▸ hjy) hox
  obtain ⟨Q, hQ, hcof, horth⟩ := fe_point_extract_l I Z hω hP hN hb hκ ha hE ad hVo
    (fun F hF fin b hb => by
      obtain ⟨T, hT, hh⟩ := avoid F hF fin b hb
      obtain ⟨x, hx⟩ := one T hT
      have hxT := (hx x).mpr rfl
      exact ⟨x, (hV x).mpr ⟨T, hT, hxT⟩, hh x hxT⟩)
  refine ⟨Q, fun x hx => hVo x (hQ x hx), fun b hb => ?_, horth⟩
  obtain ⟨x, hx, hn⟩ := hcof b hb
  obtain ⟨T, hT, hxT⟩ := (hV x).mp (hQ x hx)
  obtain ⟨y, hy⟩ := one T hT
  exact ⟨T, hT, fun j hj => ((hy j).mp hj |>.trans ((hy x).mp hxT).symm).symm ▸ hx, x, hxT, hn⟩

/-- 过滤已排除成员后，去掉包的最大点，对投影使用归纳假设，再提升。 -/
theorem bl_lift_row_l (z : M.Models ZF) {ω W B P E n k D F} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (ad : Fe_ad_d I ω E) (hB : Bl_family_d I ω W B)
    (hn : M.mem n ω) (hk : M.SuccessorOf k n) (hne : ∃ j, M.mem j n)
    (ih : Bl_extract_d I ω B E n) (hD : Bl_packets_d I B k D) (avoid : Bl_avoid_d I ω E D)
    (hF : M.MemberSubset F E) (fF : Finite_d I ω F) :
    (∃ R, M.MemberSubset R ω ∧ Fe_late_d ω D R ∧ ∀ e, M.mem e E → Fe_orth_d I ω R e) ∨
    (∃ e R, M.mem e E ∧ ¬ M.mem e F ∧ M.MemberSubset R ω ∧ Fe_late_d ω D R ∧
      ∀ a, M.mem a E → a ≠ e → Fe_orth_d I ω R a) := by
  classical
  let K := ZF.modelsKP z
  have nat A (hA : M.mem A D) : M.MemberSubset A ω := by
    obtain ⟨_, U, hU, hAU⟩ := hD A hA
    exact fun x hx => hB.1 x ((hB.2.2 U hU).1 x (hAU x hx))
  let φ : UnarySchema 2 := {code := closedₛ (bl_proj_set_m (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => D, fun _ => D⟩ : Env M 1).push F
  obtain ⟨S, hS⟩ := ZF.separation_exists_d z φ ρ P
  have ss X : M.mem X S ↔ M.mem X P ∧ Bl_proj_set_d D F X :=
    (hS X).trans (and_congr_right fun _ => by exact readₛ bl_proj_set_sat_l z.1 _ _ _ _)
  have hS' : Bl_packets_d I B n S := by
    intro X hX
    obtain ⟨_, A, m, hA, _, hp⟩ := (ss X).mp hX
    obtain ⟨size, U, hU, hAU⟩ := hD A hA
    exact ⟨bl_delete_card_l I z hω hn hk size hp.1 hp.2.2, U, hU,
      fun x hx => hAU x ((hp.2.2 x).mp hx).1⟩
  have av : Bl_avoid_d I ω E S := by
    intro G hG fG c hc
    obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K F G
    have hUE i (hi : M.mem i U) : M.mem i E := ((hU i).mp hi).elim (hF i) (hG i)
    obtain ⟨A, hA, h⟩ := avoid U hUE (ZF.finite_union_l I z hω fF fG hU) c hc
    obtain ⟨X, m, hp⟩ := bl_project_exists_l I z hω hn hk (nat A hA) (hD A hA).1
    have sub x (hx : M.mem x X) := ((hp.2.2 x).mp hx).1
    exact ⟨X, (ss X).mpr ⟨(hP X).mpr (fun x hx => nat A hA x (sub x hx)), A, m, hA,
      fun x hx e he => (h x hx).2 e ((hU e).mpr (Or.inl he)), hp⟩,
      fun x hx => ⟨(h x (sub x hx)).1,
        fun e he => (h x (sub x hx)).2 e ((hU e).mpr (Or.inr he))⟩⟩
  obtain ⟨Q, hQ, many, orth⟩ := ih hne S hS' av
  let ψ : UnarySchema 3 := {code := closedₛ (bl_extra_m (.bound 3) (.bound 2) (.bound 1) .newest)}
  obtain ⟨Y, hY⟩ := ZF.separation_exists_d z ψ (ρ.push Q) ω
  have yy m : M.mem m Y ↔ M.mem m ω ∧ Bl_extra_d D F Q m :=
    (hY m).trans (and_congr_right fun _ => by exact readₛ bl_extra_sat_l z.1 _ _ _ _ _)
  have lift_union {X A m Z U} (hp : Bl_project_d A X m)
      (hX : M.MemberSubset X Q) (hm : M.mem m Z) (hU : ∀ x, M.mem x U ↔ M.mem x Q ∨ M.mem x Z) :
      M.MemberSubset A U := fun x hx => (hU x).mpr ((Classical.em (x = m)).elim
        (fun h => Or.inr (h.symm ▸ hm)) (fun h => Or.inl (hX x ((hp.2.2 x).mpr ⟨hx, h⟩))))
  have union_orth {R U e} (hU : ∀ x, M.mem x U ↔ M.mem x Q ∨ M.mem x R)
      (h : Fe_orth_d I ω Q e) (k : Fe_orth_d I ω R e) : Fe_orth_d I ω U e := by
    obtain ⟨A, hA, h⟩ := h
    obtain ⟨B, hB, k⟩ := k
    obtain ⟨C, hC⟩ := KP.exists_unionOfTwo K A B
    exact ⟨C, ZF.finite_union_l I z hω hA hB hC, fun x hx he => (hC x).mpr
      (((hU x).mp hx).imp (fun hx => h x hx he) (fun hx => k x hx he))⟩
  by_cases all : ∀ e, M.mem e E → Fe_orth_d I ω Y e
  · obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K Q Y
    refine Or.inl ⟨U, fun x hx => ((hU x).mp hx).elim (hQ x) (fun hx => ((yy x).mp hx).1),
      ?_, fun e he => union_orth hU (orth e he) (all e he)⟩
    intro c hc
    obtain ⟨X, hX, hXQ, x, hx, hxn⟩ := many c hc
    obtain ⟨_, A, m, hA, hm, hp⟩ := (ss X).mp hX
    have hmY := (yy m).mpr ⟨nat A hA m hp.1, A, X, ⟨hA, hm, hp⟩, hXQ⟩
    exact ⟨A, hA, lift_union hp hXQ hmY hU, x, ((hp.2.2 x).mp hx).1, hxn⟩
  · obtain ⟨e, he, no⟩ : ∃ e, M.mem e E ∧ ¬ Fe_orth_d I ω Y e :=
      Classical.byContradiction fun h => all (fun e he => Classical.byContradiction fun ne => h ⟨e, he, ne⟩)
    obtain ⟨R, hR⟩ := KP.intersection_exists_d K Y e
    have rn : M.MemberSubset R ω := fun x hx => ((yy x).mp ((hR x).mp hx).1).1
    have cof c (hc : M.mem c ω) : ∃ m, M.mem m R ∧ ¬ M.mem m c := by
      apply Classical.byContradiction
      intro h
      exact no ((fe_orth_iff_inter_l I z hR).mpr ((fe_fin_iff_bound_l I z hω rn).mpr
        ⟨c, hc, fun m hm => Classical.byContradiction (fun hmc => h ⟨m, hm, hmc⟩)⟩))
    obtain ⟨o, _, ho⟩ := hω.1.1
    obtain ⟨m, hm, _⟩ := cof o ho
    have hnot (h : M.mem e F) : False := by
      obtain ⟨A, X, ⟨_, miss, hp⟩, _⟩ := ((yy m).mp ((hR m).mp hm).1).2
      exact miss m hp.1 e h ((hR m).mp hm).2
    obtain ⟨U, hU⟩ := KP.exists_unionOfTwo K Q R
    refine Or.inr ⟨e, U, he, hnot, fun x hx => ((hU x).mp hx).elim (hQ x) (rn x), ?_, ?_⟩
    · intro c hc
      obtain ⟨m, hm, hmc⟩ := cof c hc
      obtain ⟨A, X, ⟨hA, _, hp⟩, hXQ⟩ := ((yy m).mp ((hR m).mp hm).1).2
      exact ⟨A, hA, lift_union hp hXQ hm hU, m, hp.1, hmc⟩
    · intro a ha ne
      obtain ⟨A, hA, h⟩ := ad.2 e he a ha (Ne.symm ne)
      exact union_orth hU (orth a ha) ⟨A, hA, fun x hx => h x ((hR x).mp hx).2⟩


private set_predicate Bl_touch_d / bl_touch_m (B x V) in M :=
  ⟪V ∈ B ∧ x ∈ V⟫

private set_predicate Bl_touch_set_d / bl_touch_set_m (b V) in M :=
  ⟪∃ x ∈ b, x ∈ V⟫

/-- 与有限初段相交的所有块合起来仍有有限界。 -/
theorem bl_touch_bound_l (Z : M.Models ZF) {ω W B b} (hω : M.IsOmega ω)
    (hB : Bl_family_d I ω W B) (hb : M.mem b ω) :
    ∃ c, M.mem c ω ∧ ∀ V, M.mem V B → (∃ x, M.mem x b ∧ M.mem x V) → M.MemberSubset V c := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 1 := {code := closedₛ (bl_touch_set_m (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => b, fun _ => b⟩
  obtain ⟨S, hS⟩ := ZF.separation_exists_d Z φ ρ B
  have ss V : M.mem V S ↔ M.mem V B ∧ Bl_touch_set_d b V :=
    (hS V).trans (and_congr_right fun _ => by exact readₛ bl_touch_set_sat_l _ _ _)
  obtain ⟨T, hT⟩ := KP.intersection_exists_d K W b
  have fin : Finite_d I ω T := ⟨b, hb, ZF.exists_inclusionInjection Z I (fun x hx => ((hT x).mp hx).2)⟩
  let ψ : BinarySchema 1 := {code := closedₛ (bl_touch_m (.bound 2) (.bound 1) .newest)}
  let η : Env M 1 := ⟨fun _ => B, fun _ => B⟩
  have sat x V : ψ.denote η x V ↔ Bl_touch_d B x V := readₛ bl_touch_sat_l _ _ _ _
  have hfin := ZF.finite_defined_image_l I Z hω fin ψ η
    (fun x hx => (hB.2.1 x ((hT x).mp hx).1).imp fun V h => (sat x V).mpr h)
    (fun x _ U V hU hV => by
      obtain ⟨hU, hxU⟩ := (sat x U).mp hU
      obtain ⟨hV, hxV⟩ := (sat x V).mp hV
      exact Classical.byContradiction (fun ne => (hB.2.2 U hU).2.2.2 V hV ne x hxU hxV))
    (Y := S) (fun V => ⟨fun h => by
      obtain ⟨hV, x, hx, hxV⟩ := (ss V).mp h
      exact ⟨x, (hT x).mpr ⟨(hB.2.2 V hV).1 x hxV, hx⟩, (sat x V).mpr ⟨hV, hxV⟩⟩,
      fun ⟨x, hx, h⟩ => by
        obtain ⟨hV, hxV⟩ := (sat x V).mp h
        exact (ss V).mpr ⟨hV, x, ((hT x).mp hx).2, hxV⟩⟩)
  obtain ⟨U, hU, hu, cover⟩ := fe_finite_cover_l I Z hω hfin (fun V hV =>
    let h := hB.2.2 V ((ss V).mp hV).1
    ⟨fun x hx => hB.1 x (h.1 x hx), h.2.1⟩)
  obtain ⟨c, hc, bound⟩ := (fe_fin_iff_bound_l I Z hω hU).mp hu
  exact ⟨c, hc, fun V hv h x hx => bound x (cover V ((ss V).mpr ⟨hv, h⟩) x hx)⟩

/-- 有限初段只触及有限多个块，故足够晚的见证点所在整块避开该初段。 -/
theorem bl_late_avoid_l (Z : M.Models ZF) {ω W B k D Q b} (hω : M.IsOmega ω)
    (hB : Bl_family_d I ω W B) (hD : Bl_packets_d I B k D) (many : Fe_late_d ω D Q)
    (hb : M.mem b ω) :
    ∃ A, M.mem A D ∧ M.MemberSubset A Q ∧ ∀ x, M.mem x A → ¬ M.mem x b := by
  obtain ⟨c, hc, bound⟩ := bl_touch_bound_l I Z hω hB hb
  obtain ⟨A, hA, hAQ, x, hxA, hn⟩ := many c hc
  obtain ⟨_, V, hV, hAV⟩ := hD A hA
  exact ⟨A, hA, hAQ, fun y hy hyb => hn (bound V hV ⟨y, hyb, hAV y hy⟩ x (hAV x hxA))⟩

private set_predicate Bl_row_d / bl_row_m (ω E D F H Q) in M using I :=
  ⟪∃ e ∈ E, e ∉ F ∧ (∀ x, x ∈ H ↔ x ∈ F ∨ Formula.satisfies_extensionalEq_iff_eq(x, e)) ∧
    Q ⊆ ω ∧ Fe_late_d(ω, D, Q) ∧ ∀ a ∈ E, ¬ Formula.satisfies_extensionalEq_iff_eq(a, e) →
      Fe_orth_d(ω, Q, a)⟫

private set_predicate Bl_move_d / bl_move_m (ω E D F H) in M using I :=
  ⟪∃ Q, Bl_row_d(ω, E, D, F, H, Q)⟫

private set_predicate Bl_read_d / bl_read_m (ω E D F i Q) in M using I :=
  ⟪∃ j A H, Formula.satisfies_isSuccessor_iff(j, i) ∧
    Formula.satisfies_orderedPairMem_iff(i, A, F) ∧ Formula.satisfies_orderedPairMem_iff(j, H, F) ∧
    Bl_row_d(ω, E, D, A, H, Q)⟫

private set_predicate Bl_inc_d / bl_inc_m (F j) in M using I :=
  ⟪∀ i ∈ j, ∀ A H, Formula.satisfies_orderedPairMem_iff(i, A, F) →
    Formula.satisfies_orderedPairMem_iff(j, H, F) → A ⊆ H⟫

/-- 相邻阶段的排除族单调，便可沿全部内部自然数阶段追踪一次排除。 -/
private theorem bl_inc_l (Z : M.Models ZF) {ω F U} (hω : M.IsOmega ω)
    (hF : M.IsSetFunctionFromTo I F ω U)
    (step : ∀ i j A H, M.SuccessorOf j i → M.PairMember I i A F → M.PairMember I j H F → M.MemberSubset A H) :
    ∀ j, M.mem j ω → Bl_inc_d I F j := by
  let φ : UnarySchema 1 := {code := closedₛ (bl_inc_m (𝒞 := 𝒞) (.bound 1) .newest)}
  let ρ : Env M 1 := ⟨fun _ => F, fun _ => F⟩
  have sat j : φ.denote ρ j ↔ Bl_inc_d I F j := readₛ bl_inc_sat_l I _ _ _
  apply hω.induction (Bl_inc_d I F)
  · obtain ⟨S, hS⟩ := ZF.separation_exists_d Z φ ρ ω
    exact ⟨S, fun j => (hS j).trans (and_congr_right fun _ => sat j)⟩
  · exact fun o ho i hi => (ho i hi).elim
  · intro i hi ih j hj l hl A H hlA hjH
    obtain ⟨U, _, hiU⟩ := hF.2.2 i hi
    have sub := step i j U H hj hiU hjH
    rcases (hj l).mp hl with hl | h
    · exact fun x hx => sub x (ih l hl A U hlA hiU x hx)
    · have he := hF.1.2 i A U (Z.1.eq_of_same_members l i h ▸ hlA) hiU
      exact he.symm ▸ sub

/-- 提升若一直遇到例外，就逐步排除新例外，再从这些行对角取包。 -/
private theorem bl_packets_step_l (Z : M.Models ZFC) {ω W B P N E κ a n k D} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ)
    (hE : M.CardinalLessOrEqual I E a) (ad : Fe_ad_d I ω E) (hB : Bl_family_d I ω W B)
    (hn : M.mem n ω) (hk : M.SuccessorOf k n) (hne : ∃ j, M.mem j n)
    (ih : Bl_extract_d I ω B E n) (hD : Bl_packets_d I B k D) (avoid : Bl_avoid_d I ω E D) :
    ∃ Q, M.MemberSubset Q ω ∧ Fe_late_d ω D Q ∧ ∀ e, M.mem e E → Fe_orth_d I ω Q e := by
  apply Classical.byContradiction
  intro no
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  obtain ⟨V, hV⟩ := ZF.exists_powerSet z E
  let θ : UnarySchema 1 := {code := closedₛ finite_m 𝒞 (.bound 1) .newest}
  let η : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
  obtain ⟨U, hU⟩ := ZF.separation_exists_d z θ η V
  have uu F : M.mem F U ↔ M.MemberSubset F E ∧ Finite_d I ω F :=
    (hU F).trans (and_congr (hV F) (by exact readₛ finite_sat_l I z.1 _ _ _))
  let φ : BinarySchema 3 := {code := closedₛ (bl_move_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (η.push E).push D
  have sat F H : φ.denote ρ F H ↔ Bl_move_d I ω E D F H := readₛ bl_move_sat_l I z.1 ..
  obtain ⟨L, hL, hl⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := U) (Y := U) (by
    intro F hF
    obtain ⟨sub, fin⟩ := (uu F).mp hF
    obtain ⟨e, Q, he, hnF, hQ, many, horth⟩ :=
      (bl_lift_row_l I z hω hP ad hB hn hk hne ih hD avoid sub fin).resolve_left no
    obtain ⟨H, hH⟩ := KP.exists_insert K F e
    exact ⟨H, (uu H).mpr ⟨fun x hx => ((hH x).mp hx).elim (sub x) (fun h => h.symm ▸ he),
      ZF.finite_insert_l I z hω fin hH⟩, (sat F H).mpr ⟨Q, e, he, hnF, hH, hQ, many, horth⟩⟩)
  obtain ⟨o, ho, how⟩ := hω.1.1
  obtain ⟨F, hF, _, step⟩ := ZFC.iterate_l I z hω hL
    ((uu o).mpr ⟨fun x hx => (ho x hx).elim, ZF.finite_empty_l I z hω ho⟩)
  have move {i j A H} (hj : M.SuccessorOf j i) (hiA : M.PairMember I i A F) (hjH : M.PairMember I j H F) :=
    (sat A H).mp (hl A H (step i j A H hj hiA hjH))
  have inc := bl_inc_l I z hω hF (fun i j A H hj hiA hjH => by
    obtain ⟨Q, e, _, _, hH, _⟩ := move hj hiA hjH
    exact fun x hx => (hH x).mpr (Or.inl hx))
  let ψ : BinarySchema 4 := {code := closedₛ (bl_read_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  have read i Q : ψ.denote (ρ.push F) i Q ↔ Bl_read_d I ω E D F i Q := readₛ bl_read_sat_l I z.1 ..
  obtain ⟨C, hC, hc⟩ := ZFC.uniformize_formula_l I Z ψ (ρ.push F) (X := ω) (Y := P) (by
    intro i hi
    obtain ⟨j, hj, hjω⟩ := hω.1.2 i hi
    obtain ⟨A, _, hiA⟩ := hF.2.2 i hi
    obtain ⟨H, _, hjH⟩ := hF.2.2 j hjω
    obtain ⟨Q, h⟩ := move hj hiA hjH
    have sub : M.MemberSubset Q ω := h.elim fun _ h => h.2.2.2.1
    exact ⟨Q, (hP Q).mpr sub, (read i Q).mpr ⟨j, A, H, hj, hiA, hjH, h⟩⟩)
  have late e (he : M.mem e E) : ∃ n, M.mem n ω ∧
      ∀ i R, ¬ M.mem i n → M.PairMember I i R C → Fe_orth_d I ω R e := by
    classical
    -- 一旦某个旧成员被记录，所有后来行都已排除它作为新的例外。
    by_cases hit : ∃ j H, M.PairMember I j H F ∧ M.mem e H
    · obtain ⟨j, H, hjH, heH⟩ := hit
      have hj := hF.input_mem_of_pairMember hjH
      obtain ⟨s, hs, hsω⟩ := hω.1.2 j hj
      refine ⟨s, hsω, fun i R hi hiR => ?_⟩
      have hiω := hC.input_mem_of_pairMember hiR
      have hji : M.mem j i := by
        rcases (hω.isOrdinal K).compare_eq_l z.1 hj hiω with rfl | h | h
        · exact (hi hs.predecessor_mem).elim
        · exact h
        · exact (hi ((hs i).mpr (Or.inl h))).elim
      obtain ⟨_, A, _, _, hiA, _, f, _, hfa, _, _, _, horth⟩ := (read i R).mp (hc i R hiR)
      exact horth e he (fun eq => hfa (eq ▸ inc i hiω j hji H A hjH hiA e heH))
    · refine ⟨o, how, fun i R _ hiR => ?_⟩
      obtain ⟨j, _, H, _, _, hjH, f, _, _, hH, _, _, horth⟩ := (read i R).mp (hc i R hiR)
      exact horth e he (fun eq => hit ⟨j, H, hjH, (hH e).mpr (Or.inr eq)⟩)
  have pick i R (hiR : M.PairMember I i R C) b (hb : M.mem b ω) :
      ∃ T, M.mem T D ∧ M.MemberSubset T R ∧ ∀ x, M.mem x T → ¬ M.mem x b := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, many, _⟩ := (read i R).mp (hc i R hiR)
    balance [bl_late_avoid_l]
  obtain ⟨Q, hQ, _, hq, ort⟩ := fe_diag_select_l I Z hω hP hN hC hb hκ ha hE
    (fun T hT => bl_packet_size_l I z (bl_nat_succ_l z hω hn hk) ⟨n, hk.predecessor_mem⟩ (hD T hT).1)
    pick late
  exact no ⟨Q, hQ, hq, ort⟩

/-- 有限包抽取对模型内的所有正有限大小成立。 -/
theorem bl_packets_extract_l (Z : M.Models ZFC) {ω W B P N E κ a} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ)
    (hE : M.CardinalLessOrEqual I E a) (ad : Fe_ad_d I ω E) (hB : Bl_family_d I ω W B) :
    ∀ k, M.mem k ω → Bl_extract_d I ω B E k := by
  let z := ZFC.models_zf_l Z
  let φ : UnarySchema 3 := {code := closedₛ (bl_extract_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push B).push E
  have sat k : φ.denote ρ k ↔ Bl_extract_d I ω B E k := readₛ bl_extract_sat_l I z.1 ..
  apply hω.induction (Bl_extract_d I ω B E)
  · obtain ⟨S, hS⟩ := ZF.separation_exists_d z φ ρ ω
    exact ⟨S, fun k => (hS k).trans (and_congr_right fun _ => sat k)⟩
  · exact fun o ho ⟨i, hi⟩ => (ho i hi).elim
  · intro n hn ih k hk
    classical
    by_cases hne : ∃ i, M.mem i n
    · exact fun _ D hd av => bl_packets_step_l I Z hω hP hN hb hκ ha hE ad hB hn hk hne ih hd av
    · exact bl_packets_one_l I Z hω hP hN hb hκ ha hE ad hB (fun x hx => hne ⟨x, hx⟩) hk



private set_predicate Bl_source_d / bl_source_m (B A k T) in M using I :=
  ⟪T ⊆ A ∧ Formula.satisfies_equinumerous_iff(k, T) ∧ ∃ V ∈ B, T ⊆ V⟫

private set_predicate Bl_cof_packets_d / bl_cof_packets_m (ω B k R) in M using I :=
  ⟪∀ b ∈ ω, ∃ T, Bl_source_d(B, R, k, T) ∧ ∀ x ∈ T, x ∉ b⟫

private set_predicate Bl_pos_row_d / bl_pos_row_m (ω B Y E i R) in M using I :=
  ⟪∃ A k, Formula.satisfies_orderedPairMem_iff(i, A, Y) ∧ Formula.satisfies_isSuccessor_iff(k, i) ∧
    R ⊆ A ∧ Bl_cof_packets_d(ω, B, k, R) ∧ ∀ e ∈ E, Fe_orth_d(ω, R, e)⟫

/-- 理想正性给出任意指定大小的避让包族。 -/
private theorem bl_pos_candidates_l (Z : M.Models ZF) {ω W B P E J A k} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hW : M.MemberSubset W ω) (hA : M.MemberSubset A W)
    (hJ : Ideal.Id_base_d W J)
    (hw : ∀ X, M.mem X J ↔ M.MemberSubset X W ∧ Bl_width_d I ω B X)
    (hj : ∀ X, M.MemberSubset X W → Finite_d I ω X → M.mem X J)
    (hp : ¬ Ideal.Id_fin_extend_d I ω W J E A) (hk : M.mem k ω) :
    ∃ D, (∀ T, M.mem T D ↔ Bl_source_d I B A k T) ∧
      Bl_packets_d I B k D ∧ Bl_avoid_d I ω E D := by
  let K := ZF.modelsKP Z
  let φ : UnarySchema 3 := {code := closedₛ (bl_source_m (𝒞 := 𝒞)
    (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := ((⟨fun _ => B, fun _ => B⟩ : Env M 1).push A).push k
  obtain ⟨D, hD⟩ := ZF.separation_exists_d Z φ ρ P
  have dd T : M.mem T D ↔ Bl_source_d I B A k T := by
    have sat : φ.denote ρ T ↔ Bl_source_d I B A k T := readₛ bl_source_sat_l I Z.1 ..
    exact (hD T).trans ⟨fun h => sat.mp h.2, fun h =>
      ⟨(hP T).mpr (fun x hx => hW x (hA x (h.1 x hx))), sat.mpr h⟩⟩
  refine ⟨D, dd, fun T hT => ((dd T).mp hT).2, fun F hFE hF b hb => ?_⟩
  obtain ⟨R, hR⟩ := KP.intersection_exists_d K W b
  have rJ := hj R (fun x hx => ((hR x).mp hx).1)
    ⟨b, hb, ZF.exists_inclusionInjection Z I (fun x hx => ((hR x).mp hx).2)⟩
  obtain ⟨V, T, hV, hT, h⟩ := bl_pos_exact_packet_l I Z hω hk hJ hw hW hA hp hF hFE rJ
  refine ⟨T, (dd T).mpr ⟨fun x hx => (h x hx).1, hT, V, hV, fun x hx => (h x hx).2.1⟩,
    fun x hx => ⟨fun hxb => ?_, (h x hx).2.2.2⟩⟩
  exact (h x hx).2.2.1 ((hR x).mpr ⟨hA x (h x hx).1, hxb⟩)

/-- 引理 4.1 的块情形：由正性构造逐行正交的包族，再取块宽正的共同伪交。 -/
theorem bl_pos_diag_extract_l (Z : M.Models ZFC) {ω W B P N Y E κ a J} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hY : M.IsSetFunctionFromTo I Y ω P)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ)
    (hE : M.CardinalLessOrEqual I E a) (ad : Fe_ad_d I ω E) (hB : Bl_family_d I ω W B)
    (hw : ∀ X, M.mem X J ↔ M.MemberSubset X W ∧ Bl_width_d I ω B X)
    (pos : ∀ i A, M.PairMember I i A Y → M.MemberSubset A W ∧ ¬ Ideal.Id_fin_extend_d I ω W J E A)
    (dec : ∀ i j A A', M.mem i j → M.PairMember I i A Y → M.PairMember I j A' Y → M.MemberSubset A' A) :
    ∃ Q, M.MemberSubset Q W ∧ ¬ Bl_width_d I ω B Q ∧
      (∀ i A, M.PairMember I i A Y → Fe_subset_d I ω Q A) ∧
      ∀ e, M.mem e E → Fe_orth_d I ω Q e := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  obtain ⟨J', hJ, hJw, hJf⟩ := bl_width_ideal_l I z hω W B
  have eq : J' = J := z.1.eq_of_same_members J' J (fun X => (hJw X).trans (hw X).symm)
  subst J'
  let φ : BinarySchema 4 := {code := closedₛ (bl_pos_row_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push B).push Y).push E
  have sat i R : φ.denote ρ i R ↔ Bl_pos_row_d I ω B Y E i R := readₛ bl_pos_row_sat_l I z.1 ..
  obtain ⟨C, hC, hc⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := ω) (Y := P) (by
    intro i hi
    obtain ⟨A, hA, hiA⟩ := hY.2.2 i hi
    obtain ⟨hAW, hpos⟩ := pos i A hiA
    obtain ⟨k, hki, hk⟩ := hω.1.2 i hi
    obtain ⟨D, hd, hD, avoid⟩ := bl_pos_candidates_l I z hω hP hB.1 hAW hJ hw hJf hpos hk
    obtain ⟨Q, _, many, orth⟩ :=
      bl_packets_extract_l I Z hω hP hN hb hκ ha hE ad hB k hk ⟨i, hki.predecessor_mem⟩ D hD avoid
    obtain ⟨R, hR⟩ := KP.intersection_exists_d K Q A
    refine ⟨R, (hP R).mpr (fun x hx => (hP A).mp hA x ((hR x).mp hx).2),
      (sat i R).mpr ⟨A, k, hiA, hki, fun x hx => ((hR x).mp hx).2, ?_, ?_⟩⟩
    · intro b hb
      obtain ⟨T, hT, hTQ, avoid⟩ := bl_late_avoid_l I z hω hB hD many hb
      obtain ⟨hTA, h⟩ := (hd T).mp hT
      exact ⟨T, ⟨fun x hx => (hR x).mpr ⟨hTQ x hx, hTA x hx⟩, h⟩, avoid⟩
    · intro e he
      obtain ⟨F, hF, h⟩ := orth e he
      exact ⟨F, hF, fun x hx => h x ((hR x).mp hx).1⟩)
  have read i R (hiR : M.PairMember I i R C) := (sat i R).mp (hc i R hiR)
  refine bl_diag_packets_l I z hω (fun V hV => (hB.2.2 V hV).2.1)
    (fun V T hV => (hB.2.2 V hV).2.2.2 T) hP hN hC hY hb hκ ha hE
    (fun i R A hiR hiA => ?_) (fun i A hiA => (pos i A hiA).1) dec
    (fun e he i R hiR => ?_) (fun i R hiR b hb => ?_)
  · obtain ⟨A', _, hiA', _, sub, _, _⟩ := read i R hiR
    exact hY.1.2 i A' A hiA' hiA ▸ sub
  · obtain ⟨_, _, _, _, _, _, h⟩ := read i R hiR
    exact h e he
  · obtain ⟨_, k, _, hki, _, h, _⟩ := read i R hiR
    obtain ⟨T, ⟨hTR, ⟨F, hF⟩, V, hV, hTV⟩, hTb⟩ := h b hb
    have hi := hC.input_mem_of_pairMember hiR
    have size : ¬ M.CardinalLessOrEqual I T i := fun ⟨_, h⟩ =>
      ZF.finite_ordinal_not_le_l I z hω k (bl_nat_succ_l z hω hi hki) i hki.predecessor_mem
        (ZF.exists_compositionInjection z I hF.1 h)
    exact ⟨V, T, hV, size, fun x hx => ⟨hTR x hx, hTV x hx, hTb x hx⟩⟩

/-- 单个理想正集内存在块宽正的正交子集。 -/
theorem bl_pos_orth_l (Z : M.Models ZFC) {ω W B P N A E κ a J} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ)
    (hE : M.CardinalLessOrEqual I E a) (ad : Fe_ad_d I ω E) (hB : Bl_family_d I ω W B)
    (hw : ∀ X, M.mem X J ↔ M.MemberSubset X W ∧ Bl_width_d I ω B X)
    (hA : M.MemberSubset A W) (pos : ¬ Ideal.Id_fin_extend_d I ω W J E A) :
    ∃ Q, M.MemberSubset Q A ∧ ¬ Bl_width_d I ω B Q ∧ ∀ e, M.mem e E → Fe_orth_d I ω Q e := by
  let z := ZFC.models_zf_l Z
  let K := ZF.modelsKP z
  obtain ⟨Y, hY, hy⟩ := ZF.exists_constantFunction z I (source := ω) ((hP A).mpr (fun x hx => hB.1 x (hA x hx)))
  obtain ⟨Q, hQ, hwidth, sub, orth⟩ := bl_pos_diag_extract_l I Z hω hP hN hY hb hκ ha hE ad hB hw
    (fun i V hV => ((hy i V).mp hV).2.symm ▸ And.intro hA pos)
    (fun i j V T _ hiV hjT => ((hy i V).mp hiV).2.symm ▸ ((hy j T).mp hjT).2.symm ▸ fun _ hx => hx)
  obtain ⟨o, _, ho⟩ := hω.1.1
  obtain ⟨F, hF, hf⟩ := sub o A ((hy o A).mpr ⟨ho, rfl⟩)
  obtain ⟨R, hR⟩ := KP.intersection_exists_d K Q A
  obtain ⟨L, hL, wl, fl⟩ := bl_width_ideal_l I z hω W B
  obtain ⟨U, hU⟩ := KP.intersection_exists_d K Q F
  have hu := fl U (fun x hx => hQ x ((hU x).mp hx).1) (ZF.finite_subset_l I z hF (fun x hx => ((hU x).mp hx).2))
  refine ⟨R, fun x hx => ((hR x).mp hx).2, fun hr => ?_, fun e he => ?_⟩
  · have hrL := (wl R).mpr ⟨fun x hx => hQ x ((hR x).mp hx).1, hr⟩
    obtain ⟨V, hV, hv⟩ := hL.2.2.2 R U hrL hu
    exact hwidth ((wl Q).mp (hL.2.2.1 V Q hV (fun x hx => (hv x).mpr
      ((hf x hx).imp (fun h => (hR x).mpr ⟨hx, h⟩) (fun h => (hU x).mpr ⟨hx, h⟩))))).2
  · obtain ⟨T, hT, ht⟩ := orth e he
    exact ⟨T, hT, fun x hx => ht x ((hR x).mp hx).1⟩



private set_predicate Bl_width_row_d / bl_width_row_m (ω B Y E i R) in M using I :=
  ⟪∃ A, Formula.satisfies_orderedPairMem_iff(i, A, Y) ∧ R ⊆ A ∧
    ¬ Bl_width_d(ω, B, R) ∧ ∀ e ∈ E, Fe_orth_d(ω, R, e)⟫

/-- 将逐行的块宽正交子集收集成一个内部函数图。 -/
theorem bl_pos_orth_rows_l (Z : M.Models ZFC) {ω W B P N Y E κ a J} (hω : M.IsOmega ω)
    (hP : M.IsPowerSetOf P ω) (hN : M.IsFunctionSpace I N ω ω) (hY : M.IsSetFunctionFromTo I Y ω P)
    (hb : Ev_b_d I ω N κ) (hκ : M.IsOrdinal κ) (ha : M.mem a κ)
    (hE : M.CardinalLessOrEqual I E a) (ad : Fe_ad_d I ω E) (hB : Bl_family_d I ω W B)
    (hw : ∀ X, M.mem X J ↔ M.MemberSubset X W ∧ Bl_width_d I ω B X)
    (pos : ∀ i A, M.PairMember I i A Y → M.MemberSubset A W ∧ ¬ Ideal.Id_fin_extend_d I ω W J E A) :
    ∃ C, M.IsSetFunctionFromTo I C ω P ∧
      ∀ i R, M.PairMember I i R C → ¬ Bl_width_d I ω B R ∧
        (∀ A, M.PairMember I i A Y → M.MemberSubset R A) ∧
        ∀ e, M.mem e E → Fe_orth_d I ω R e := by
  let φ : BinarySchema 4 := {code := closedₛ (bl_width_row_m (𝒞 := 𝒞)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (((⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push B).push Y).push E
  have sat i R : φ.denote ρ i R ↔ Bl_width_row_d I ω B Y E i R := readₛ bl_width_row_sat_l I Z.1 ..
  obtain ⟨C, hC, h⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := ω) (Y := P) (by
    intro i hi
    obtain ⟨A, hA, hiA⟩ := hY.2.2 i hi
    obtain ⟨hAW, hp⟩ := pos i A hiA
    obtain ⟨R, sub, hr, ho⟩ := bl_pos_orth_l I Z hω hP hN hb hκ ha hE ad hB hw hAW hp
    exact ⟨R, (hP R).mpr (fun x hx => (hP A).mp hA x (sub x hx)), (sat i R).mpr ⟨A, hiA, sub, hr, ho⟩⟩)
  refine ⟨C, hC, fun i R hiR => ?_⟩
  obtain ⟨A, hiA, sub, hr, ho⟩ := (sat i R).mp (h i R hiR)
  exact ⟨hr, fun T hiT => hY.1.2 i A T hiA hiT ▸ sub, ho⟩

end YesMetaZFC.SetTheory.Combinatorics

