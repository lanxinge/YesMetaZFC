import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderStep
import YesMetaZFC.SetTheory.InnerModel.Order.State

/-! # 相对有序微后继的内部语法

见证集合保存普通微后继的证书、谓词交集像和两次追加的关系表。
同一个 Δ₀ 矩阵检查原像是否最小，并验证配对状态。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

private theorem ra_cmp_table_l (K : M.Models KP) {n} (ρ : Env M n) (D P A Y Q : Term n) :
    Formula.satisfies ρ (rw_table_m (rw_fiber_cmp_s ra_cut_s) D P A Y Q) ↔
      Rw_rel_d (Rw_fiber_cmp_d (Ra_cut_d (A.eval ρ)) (D.eval ρ) (P.eval ρ)) (Y.eval ρ) (Q.eval ρ) := by
  rw [rw_table_formula_l K]
  let η : Env M 1 := ⟨fun _ => A.eval ρ, ρ.free⟩
  have e : (⟨fun i => (if i.val = 0 then D else if i.val = 1 then P else A).eval ρ, ρ.free⟩ : Env M 3) =
      (η.push (P.eval ρ)).push (D.eval ρ) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))), rfl⟩
  rw [e]
  have read x y : (rw_fiber_cmp_s ra_cut_s).toBinarySchema.denote
      ((η.push (P.eval ρ)).push (D.eval ρ)) x y ↔
      Rw_fiber_cmp_d (Ra_cut_d (A.eval ρ)) (D.eval ρ) (P.eval ρ) x y :=
    (rw_fiber_cmp_sat_l K ra_cut_s η _ _ x y).trans (rw_fiber_cmp_congr_l fun i _ => ra_cut_schema_l η i)
  apply Iff.intro <;> intro h
  · exact h.congr_l read
  · exact h.congr_l fun x y => (read x y).symm

private set_predicate Ra_cut_image_d / ra_cut_image_m (A D Y) in M :=
  ⟪(∀ y ∈ Y, ∃ x ∈ D, ra_cut_sat_l(A, x, y)) ∧ (∀ x ∈ D, ∃ y ∈ Y, ra_cut_sat_l(A, x, y))⟫

private theorem ra_cut_image_delta_l {n} (A D Y : Term n) : (ra_cut_image_m A D Y).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (ra_cut_delta_l ..))) (.forallMem _ (.existsMem _ (ra_cut_delta_l ..)))

private theorem ra_cut_image_iff_l (K : M.Models KP) {A D Y : M.Domain} :
    Ra_cut_image_d A D Y ↔ ∀ y, M.mem y Y ↔ Ra_value_d A D y := by
  refine ⟨fun h y => ⟨h.1 y, ?_⟩, fun h => ⟨fun y => (h y).mp, ?_⟩⟩
  · rintro ⟨x, hx, hc⟩
    obtain_dep ⟨z, hz, hcz⟩ := h.2 x hx
    exact ra_cut_unique_l K.1 hcz hc ▸ hz
  · intro x hx
    obtain_dep ⟨y, hy⟩ := ra_cut_exists_l K A x
    exact ⟨y, (h y).mpr ⟨x, hx, hy⟩, hy⟩

private noncomputable def ra_plain_matrix_m {n} (U R V S H : Term n) : Formula 1 n :=
  rw_successor_s.matrix_m (Fin.cases R (fun _ => S)) U V H

@[simp] private theorem ra_plain_matrix_closed_l {n} (U R V S H : Term n)
    (hU : U.freeSupport = []) (hR : R.freeSupport = []) (hV : V.freeSupport = [])
    (hS : S.freeSupport = []) (hH : H.freeSupport = []) : (ra_plain_matrix_m U R V S H).FreeClosed :=
  S1_binary.matrix_closed_l _ _ _ _ _ (Fin.cases hR (fun _ => hS)) hU hV hH

private theorem ra_plain_matrix_delta_l {n} (U R V S H : Term n) : (ra_plain_matrix_m U R V S H).IsDelta0 :=
  rw_successor_s.matrix.delta0.bind_l _

private theorem ra_plain_matrix_l (K : M.Models KP) {n} (ρ : Env M n) (U R V S H : Term n) :
    Formula.satisfies ρ (ra_plain_matrix_m U R V S H) ↔
      Rw_successor_cert_d (H.eval ρ) (U.eval ρ) (R.eval ρ) (V.eval ρ) (S.eval ρ) := by
  unfold ra_plain_matrix_m
  rw [rw_successor_matrix_formula_l K]
  rfl

variable (K : M.Models KP) in
set_predicate Ra_order_cert_d / ra_order_cert_m (A U R W T B) in M using K, K.1 :=
  ⟪∃ D ∈ B, ∃ P ∈ B, ∃ V ∈ B, ∃ S ∈ B, ∃ Y ∈ B, ∃ Q ∈ B, ∃ E ∈ B, ∃ J ∈ B, ∃ H ∈ B,
    pair0_sat_l(J, U, U) ∧ (∀ t ∈ E, ⊥) ∧ join0_sat_l(D, U, J) ∧ rw_append_table_sat_l(U, R, E, D, P) ∧
    ra_plain_matrix_l(U, R, V, S, H) ∧
    ra_cut_image_sat_l(A, D, Y) ∧ ra_cmp_table_l(D, P, A, Y, Q) ∧
    join0_sat_l(W, V, Y) ∧ rw_append_table_sat_l(V, S, Q, W, T)⟫

theorem ra_order_cert_delta_l {n} (A U R W T B : Term n) :
    (ra_order_cert_m A U R W T B).IsDelta0 :=
  .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
    .existsMem _ <| .existsMem _ <| .existsMem _ <| .existsMem _ <|
      .conj (pair0_delta_l ..) <| .conj (.forallMem _ .falsum) <| .conj (join0_delta_l ..) <|
        .conj (rw_table_delta_l ..) <| .conj (ra_plain_matrix_delta_l ..) <|
          .conj (ra_cut_image_delta_l ..) <| .conj (rw_table_delta_l ..) <|
            .conj (join0_delta_l ..) (rw_table_delta_l ..)

theorem ra_order_cert_sound_l (K : M.Models KP) {A U R W T B : M.Domain}
    (h : Ra_order_cert_d A U R W T B) : Ra_order_step_d A U R W T := by
  obtain_dep ⟨D, _, P, _, V, _, S, _, Y, _, Q, _, E, _, J, _, H, _, hJ, hE, hD, hP, cert, hY, hQ, hW, hT⟩ := h
  have ad : Rw_adjoin_d U R D P := ⟨J, E, hJ, hE, hD, hP⟩
  obtain_dep ⟨D', P', ad', plain⟩ := rw_successor_cert_sound_l cert
  obtain ⟨rfl, rfl⟩ := rw_adjoin_unique_l K.1 ad ad'
  exact ⟨D, P, V, S, Y, Q, ad, plain, (ra_cut_image_iff_l K).mp hY, hQ, hW, hT⟩

theorem ra_order_cert_exists_l (K : M.Models KP) {A U R W T : M.Domain}
    (h : Ra_order_step_d A U R W T) : ∃ B, Ra_order_cert_d A U R W T B := by
  obtain_dep ⟨D, P, V, S, Y, Q, ad, plain, hY, hQ, hW, hT⟩ := h
  obtain_dep ⟨H, cert⟩ := rw_successor_cert_exists_l K ⟨D, P, ad, plain⟩
  obtain_dep ⟨J, E, hJ, hE, hD, hP⟩ := ad
  obtain_dep ⟨B, hB⟩ := kp_finite_cover_l K [D, P, V, S, Y, Q, E, J, H]
  exact_pack ⟨B, D, (hB D (by simp)).2, P, (hB P (by simp)).2, V, (hB V (by simp)).2,
    S, (hB S (by simp)).2, Y, (hB Y (by simp)).2, Q, (hB Q (by simp)).2, E, (hB E (by simp)).2,
    J, (hB J (by simp)).2, H, (hB H (by simp)).2, hJ, hE, hD, hP, cert,
    (ra_cut_image_iff_l K).mpr hY, hQ, hW, hT⟩

/-- 在同一闭包内构造关系图和整份有界微后继证书。 -/
theorem ra_order_cert_local_l (k : M.Models KP) {A C U R W T : M.Domain}
    (cl : Ra_closed_d A C) (tc : M.TransitiveSet C) (hU : M.mem U C) (hu : M.TransitiveSet U)
    (rBound : ∃ B, M.mem B C ∧ M.TransitiveSet B ∧ M.mem R B)
    (h : Ra_order_step_d A U R W T) :
    ∃ B, M.mem B C ∧ M.TransitiveSet B ∧ M.mem U B ∧ M.mem R B ∧
      M.mem W B ∧ M.mem T B ∧ Ra_order_cert_d A U R W T B := by
  obtain_dep ⟨D, P, V, S, Y, Q, ha, hv, hy, hq, hw, ht⟩ := h
  obtain_dep ⟨hD, td, pBound⟩ := rw_adjoin_local_l k cl.1 tc hU hu rBound ha
  obtain_dep ⟨H, hHC, th, hH, vBound, sBound⟩ := rw_successor_local_l k cl.1 tc hU hu rBound ⟨D, P, ha, hv⟩
  have step : Ra_micro_d A U W := ⟨D, V, rw_adjoin_carrier_l k.1 ha, rw_step_carrier_l k hv,
    (ra_extend_iff_l k).mpr fun v => (hw v).trans (or_congr Iff.rfl (hy v))⟩
  have hW := ra_micro_closed_l k cl hU hu step
  have tw := ra_micro_trans_l k hu step
  obtain_dep ⟨Y', hY, hy'⟩ := ra_cut_family_l k cl hD td
  have e := k.1.eq_of_same_members Y' Y (fun x => (hy' x).trans (hy x).symm)
  subst Y'
  obtain_dep ⟨Y₀, hY₀, ty₀, _, hYY₀⟩ := rd_bounded_enclosed_l k cl.1 hW tw hY
    (fun v hv => (hw v).mpr (Or.inr hv))
  have yBound : ∃ N, M.mem N C ∧ M.TransitiveSet N ∧ M.mem Y N := ⟨Y₀, hY₀, ty₀, hYY₀⟩
  obtain_dep ⟨B, hB⟩ := ra_cut_exists_l k A D
  obtain_dep ⟨B₀, hB₀, tb₀, _, hBB₀⟩ := rd_bounded_enclosed_l k cl.1 hD td
    (cl.2 D hD B hB) (fun x hx => (hB.1 x hx).1)
  have trace i (hi : M.mem i D) v : Ra_cut_d A i v ↔ Ra_cut_d B i v := by
    rw [ra_cut_iff_l, ra_cut_iff_l]
    exact forall_congr' fun t => iff_congr Iff.rfl (and_congr_right fun ht =>
      (((ra_cut_iff_l.mp hB) t).trans (and_iff_right (td i hi t ht))).symm)
  let ρ : Env M 1 := ⟨fun _ => B, fun _ => B⟩
  have dBound := rd_transitive_enclosed_l k cl.1 hD td
  have qBound := rw_rel_enclosed_l k cl.1 tc (rw_fiber_cmp_s ra_cut_s) ((ρ.push P).push D)
    (Fin.cases dBound (Fin.cases pBound (fun _ => ⟨B₀, hB₀, tb₀, hBB₀⟩))) yBound
    (hq.congr_l fun x y => (rw_fiber_cmp_congr_l fun i hi v =>
      (trace i hi v).trans (ra_cut_schema_l ρ i v).symm).trans (rw_fiber_cmp_sat_l k ra_cut_s ρ D P x y).symm)
  have wBound := rd_transitive_enclosed_l k cl.1 hW tw
  let η : Env M 3 := ⟨Fin.cases V (Fin.cases S (fun _ => Q)), fun _ => V⟩
  have tBound := rw_rel_enclosed_l k cl.1 tc rw_append_s η
    (Fin.cases vBound (Fin.cases sBound (fun _ => qBound))) wBound
    (ht.congr_l fun x y => (rw_append_sat_l k.1 η x y).symm)
  obtain_dep ⟨J, E, hJ, hE, hDJ, hP⟩ := ha
  obtain_dep ⟨J₀, hJ₀, tj₀, _, hJJ₀⟩ := rd_bounded_enclosed_l k cl.1 hD td
    (cl.1 .pair U U U hU hU hU J hJ) (fun x hx => (hDJ x).mpr (Or.inr hx))
  have hEC := cl.1 .diff U U U hU hU hU E (fun x => iff_of_false (hE x) (fun h => h.2 h.1))
  have te : M.TransitiveSet E := fun x hx => (hE x hx).elim
  obtain_dep ⟨N, hN, tn, _, put⟩ := rd_finite_enclosed_l k cl.1 hU hu
    [U, R, W, T, D, P, V, S, Y, Q, E, J, H] (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with e | e | e | e | e | e | e | e | e | e | e | e | e
      · exact e ▸ rd_transitive_enclosed_l k cl.1 hU hu
      · exact e ▸ rBound
      · exact e ▸ wBound
      · exact e ▸ tBound
      · exact e ▸ dBound
      · exact e ▸ pBound
      · exact e ▸ vBound
      · exact e ▸ sBound
      · exact e ▸ yBound
      · exact e ▸ qBound
      · exact e ▸ rd_transitive_enclosed_l k cl.1 hEC te
      · exact e ▸ ⟨J₀, hJ₀, tj₀, hJJ₀⟩
      · exact e ▸ rd_transitive_enclosed_l k cl.1 hHC th)
  exact_pack ⟨N, hN, tn, put U (by simp), put R (by simp), put W (by simp), put T (by simp),
    D, put D (by simp), P, put P (by simp), V, put V (by simp), S, put S (by simp), Y, put Y (by simp),
    Q, put Q (by simp), E, put E (by simp), J, put J (by simp), H, put H (by simp),
    hJ, hE, hDJ, hP, hH, (ra_cut_image_iff_l k).mpr hy, hq, hw, ht⟩

theorem ra_order_cert_congr_l {A A' C U R W T H : M.Domain}
    (tc : M.TransitiveSet C) (hH : M.mem H C)
    (same : ∀ x, M.mem x C → (M.mem x A ↔ M.mem x A')) :
    Ra_order_cert_d A U R W T H ↔ Ra_order_cert_d A' U R W T H := by
  have cut D (hD : M.mem D H) i (hi : M.mem i D) v : Ra_cut_d A i v ↔ Ra_cut_d A' i v := by
    rw [ra_cut_iff_l, ra_cut_iff_l]
    exact forall_congr' fun t => iff_congr Iff.rfl (and_congr_right fun ht =>
      same t (tc i (tc D (tc H hH D hD) i hi) t ht))
  unfold Ra_order_cert_d
  refine exists_congr fun D => and_congr_right fun hD => ?_
  have im Y : Ra_cut_image_d A D Y ↔ Ra_cut_image_d A' D Y :=
    and_congr
      (forall_congr' fun y => imp_congr_right fun _ => exists_congr fun i => and_congr_right fun hi => cut D hD i hi y)
      (forall_congr' fun i => imp_congr_right fun hi => exists_congr fun y => and_congr_right fun _ => cut D hD i hi y)
  have ord P Y Q : Rw_rel_d (Rw_fiber_cmp_d (Ra_cut_d A) D P) Y Q ↔
      Rw_rel_d (Rw_fiber_cmp_d (Ra_cut_d A') D P) Y Q :=
    ⟨fun h => h.congr_l fun _ _ => rw_fiber_cmp_congr_l (cut D hD),
      fun h => h.congr_l fun _ _ => (rw_fiber_cmp_congr_l (cut D hD)).symm⟩
  simp only [im, ord]

variable (K : M.Models KP) in
set_predicate Ra_order_native_d / ra_order_step_m (A U R W T) in M using K satisfies ra_order_step_read_l :=
  ⟪∃ B, ra_order_cert_sat_l(A, U, R, W, T, B)⟫

theorem ra_order_step_sat_l (K : M.Models KP) {n} (ρ : Env M n) (A U R W T : Term n) :
    Formula.satisfies ρ (ra_order_step_m A U R W T) ↔
      Ra_order_step_d (A.eval ρ) (U.eval ρ) (R.eval ρ) (W.eval ρ) (T.eval ρ) :=
  (ra_order_step_read_l K ..).trans ⟨fun ⟨_, h⟩ => ra_order_cert_sound_l K h, ra_order_cert_exists_l K⟩

def Ra_order_state_d (A p q : M.Domain) : Prop := ∃ U R W T,
  Rp_proj_d false p U ∧ Rp_proj_d true p R ∧ Ra_order_step_d A U R W T ∧ KPair_d M q W T

noncomputable def ra_order_state_s : S1_binary 1 where
  matrix := {
    code := closedₛ Formula.existsMem .newest <| Formula.existsMem (.bound 1) <| Formula.existsMem (.bound 2) <|
      Formula.existsMem (.bound 3) <| Formula.existsMem (.bound 4) <|
        .conj (rp_proj_m false (.bound 7) (.bound 4)) <|
          .conj (rp_proj_m true (.bound 7) (.bound 3)) <|
            .conj (ra_order_cert_m (.bound 8) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)
              (kpair0_m (.bound 6) (.bound 2) (.bound 1))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (rp_proj_delta_l ..) (.conj (rp_proj_delta_l ..)
        (.conj (ra_order_cert_delta_l ..) (kpair0_delta_l ..)))))))) }

def Ra_order_state_cert_d (A B p q : M.Domain) : Prop :=
  ∃ U, M.mem U B ∧ ∃ R, M.mem R B ∧ ∃ W, M.mem W B ∧ ∃ T, M.mem T B ∧ ∃ H, M.mem H B ∧
    Rp_proj_d false p U ∧ Rp_proj_d true p R ∧ Ra_order_cert_d A U R W T H ∧ KPair_d M q W T

theorem ra_order_state_matrix_l (k : M.Models KP) (ρ : Env M 1) (p q B : M.Domain) :
    ra_order_state_s.matrix.toUnarySchema.denote ((ρ.push p).push q) B ↔
      Ra_order_state_cert_d (ρ.bound 0) B p q := by
  simp only [schema_read, ra_order_state_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    rp_proj_sat_l k.1, kpair0_sat_l k.1, ra_order_cert_sat_l k]
  rfl

theorem ra_order_state_sat_l (K : M.Models KP) (ρ : Env M 1) (p q : M.Domain) :
    ra_order_state_s.schema.denote ρ p q ↔ Ra_order_state_d (ρ.bound 0) p q := by
  rw [S1_binary.sat_l]
  simp only [ra_order_state_matrix_l K]
  constructor
  · rintro ⟨_, U, _, R, _, W, _, T, _, H, _, hu, hr, h, hq⟩
    exact ⟨U, R, W, T, hu, hr, ra_order_cert_sound_l K h, hq⟩
  · rintro ⟨U, R, W, T, hu, hr, h, hq⟩
    obtain_dep ⟨H, hh⟩ := ra_order_cert_exists_l K h
    obtain_dep ⟨B, hB⟩ := kp_finite_cover_l K [U, R, W, T, H]
    exact_pack ⟨B, U, (hB U (by simp)).2, R, (hB R (by simp)).2, W, (hB W (by simp)).2,
      T, (hB T (by simp)).2, H, (hB H (by simp)).2, hu, hr, hh, hq⟩

theorem ra_order_state_total_l (K : M.Models KP) (A p : M.Domain) : ∃ q, Ra_order_state_d A p q := by
  obtain_dep ⟨U, hu⟩ := rp_proj_total_l K false p
  obtain_dep ⟨R, hr⟩ := rp_proj_total_l K true p
  obtain_dep ⟨W, T, h⟩ := ra_order_step_exists_l K A U R
  obtain_dep ⟨q, hq⟩ := (kp_pair_l K).total W T
  exact ⟨q, U, R, W, T, hu, hr, h, hq⟩

theorem ra_order_state_unique_l (K : M.Models KP) {A p q r : M.Domain}
    (h : Ra_order_state_d A p q) (g : Ra_order_state_d A p r) : q = r := by
  obtain_dep ⟨U, R, W, T, hu, hr, h, hq⟩ := h
  obtain_dep ⟨U', R', W', T', hu', hr', g, hq'⟩ := g
  have e := rp_proj_unique_l K.1 hu hu'
  subst U'
  have e := rp_proj_unique_l K.1 hr hr'
  subst R'
  obtain ⟨rfl, rfl⟩ := ra_order_step_unique_l K h g
  balance [kpair_unique_l, K.1]

theorem ra_order_state_pair_l (K : M.Models KP) {A p q U R W T : M.Domain}
    (hp : KPair_d M p U R) (hq : KPair_d M q W T) :
    Ra_order_state_d A p q ↔ Ra_order_step_d A U R W T := by
  constructor
  · rintro ⟨U', R', W', T', hu, hr, h, hq'⟩
    have e := (rp_proj_pair_l K.1 hp false).mp hu
    subst U'
    have e := (rp_proj_pair_l K.1 hp true).mp hr
    subst R'
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hq' hq
    exact h
  · exact fun h => ⟨U, R, W, T, (rp_proj_pair_l K.1 hp false).mpr rfl,
      (rp_proj_pair_l K.1 hp true).mpr rfl, h, hq⟩

theorem ra_order_state_in_l (k : M.Models KP) {C p q U R : M.Domain}
    (ρ : Env M 1) (cl : Ra_closed_d (ρ.bound 0) C) (tc : M.TransitiveSet C)
    (hU : M.mem U C) (hu : M.TransitiveSet U) (hp : KPair_d M p U R)
    (rBound : ∃ B, M.mem B C ∧ M.TransitiveSet B ∧ M.mem R B)
    (h : Ra_order_state_d (ρ.bound 0) p q) : Si_cert_d C ra_order_state_s ρ p q := by
  obtain_dep ⟨U', R', W, T, hU', hR', step, hq⟩ := h
  have e := (rp_proj_pair_l k.1 hp false).mp hU'
  subst U'
  have e := (rp_proj_pair_l k.1 hp true).mp hR'
  subst R'
  obtain_dep ⟨B, hB, tb, hUB, hRB, hWB, hTB, cert⟩ := ra_order_cert_local_l k cl tc hU hu rBound step
  have qBound := rd_fun_enclosed_l k cl.1 ⟨B, hB, tb, hWB⟩ ⟨B, hB, tb, hTB⟩ ⟨B, hB, tb, hWB⟩
    (rd_opair_value_l k.1 hq)
  obtain_dep ⟨N, hN, tn, bn, put⟩ := rd_finite_enclosed_l k cl.1 hB tb [B, q] (by
    intro x hx
    rcases List.mem_cons.mp hx with e | e
    · exact e ▸ rd_transitive_enclosed_l k cl.1 hB tb
    · exact (List.mem_singleton.mp e) ▸ qBound)
  exact ⟨N, hN, tn, put q (by simp), (ra_order_state_matrix_l k ρ p q N).mpr
    ⟨U, bn U hUB, R, bn R hRB, W, bn W hWB, T, bn T hTB, B, put B (by simp), hU', hR', cert, hq⟩⟩

theorem ra_order_state_trace_l (k : M.Models KP) (ρ η : Env M 1) {C p q B : M.Domain}
    (tc : M.TransitiveSet C) (hB : M.mem B C)
    (same : ∀ x, M.mem x C → (M.mem x (ρ.bound 0) ↔ M.mem x (η.bound 0))) :
    ra_order_state_s.matrix.toUnarySchema.denote ((ρ.push p).push q) B ↔
      ra_order_state_s.matrix.toUnarySchema.denote ((η.push p).push q) B := by
  rw [ra_order_state_matrix_l k, ra_order_state_matrix_l k]
  unfold Ra_order_state_cert_d
  refine exists_congr fun U => and_congr_right fun _ => exists_congr fun R => and_congr_right fun _ =>
    exists_congr fun W => and_congr_right fun _ => exists_congr fun T => and_congr_right fun _ =>
    exists_congr fun H => and_congr_right fun hH => ?_
  rw [ra_order_cert_congr_l tc (tc B hB H hH) same]

end YesMetaZFC.SetTheory.InnerModel
