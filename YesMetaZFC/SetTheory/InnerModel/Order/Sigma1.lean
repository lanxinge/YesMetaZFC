import YesMetaZFC.SetTheory.InnerModel.Order.Formula
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.SetImage

section _merged_0_Certificate
/-! # 固定运算菜单的 Δ₀ 构造证书

同一见证集合界住所有中间载体、像集及序关系；菜单仍是固定的十三项原运算。
证书与既有规范追加逐项等价，不把良序性或极小代表的存在放入验证条件。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Rw_add_cert_d (k : Rd_sym) (B U R P V S W T : M.Domain) : Prop :=
  ∃ Y, M.mem Y B ∧ ∃ Q, M.mem Q B ∧ Rw_image_d k U P Y ∧ Rw_rel_d (Rw_cmp_d k U R P) Y Q ∧
    M.IsUnionOfTwo W V Y ∧ Rw_rel_d (Rw_append_d V S Q) W T
private theorem rw_cmp_table_sat_l (hKP : M.Models KP) (k : Rd_sym) {n} (ρ : Env M n)
    (U R P Y Q : Term n) :
    Formula.satisfies ρ (rw_table_m (rw_cmp_s k) U R P Y Q) ↔
      Rw_rel_d (Rw_cmp_d k (U.eval ρ) (R.eval ρ) (P.eval ρ)) (Y.eval ρ) (Q.eval ρ) := by
  rw [rw_table_formula_l hKP]
  simp only [Rw_rel_d, rw_cmp_sat_l hKP] <;> rfl

private theorem rw_append_table_sat_l (hKP : M.Models KP) {n} (ρ : Env M n)
    (V S Q W T : Term n) :
    Formula.satisfies ρ (rw_table_m rw_append_s V S Q W T) ↔
      Rw_rel_d (Rw_append_d (V.eval ρ) (S.eval ρ) (Q.eval ρ)) (W.eval ρ) (T.eval ρ) := by
  rw [rw_table_formula_l hKP]
  simp only [Rw_rel_d, rw_append_sat_l hKP.1] <;> rfl

variable (hKP : M.Models KP) (k : Rd_sym) in
set_predicate Rw_add_bounds_d / rw_add_cert_m (B U R P V S W T) in M using hKP satisfies rw_add_cert_read_l :=
  ⟪∃ Y ∈ B, ∃ Q ∈ B, rw_image_read_l[k] (U, P, Y) ∧ rw_cmp_table_sat_l[k] (U, R, P, Y, Q) ∧
    join0_sat_l(W, V, Y) ∧ rw_append_table_sat_l(V, S, Q, W, T)⟫

theorem rw_add_cert_delta_l {n} (k : Rd_sym) (B U R P V S W T : Term n) :
    (rw_add_cert_m k B U R P V S W T).IsDelta0 := .existsMem _ (.existsMem _
      (.conj (rw_image_delta_l ..) (.conj (rw_table_delta_l ..) (.conj (join0_delta_l ..) (rw_table_delta_l ..)))))
theorem rw_add_cert_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (k : Rd_sym) (B U R P V S W T : Term n)
    (hp : Rw_domain_d (U.eval ρ) (P.eval ρ)) : Formula.satisfies ρ (rw_add_cert_m k B U R P V S W T) ↔
      Rw_add_cert_d k (B.eval ρ) (U.eval ρ) (R.eval ρ) (P.eval ρ) (V.eval ρ) (S.eval ρ) (W.eval ρ) (T.eval ρ) := by
  rw [rw_add_cert_read_l hKP k, Rw_add_bounds_d, Rw_add_cert_d]
  refine exists_congr fun Y => and_congr_right fun _ => exists_congr fun Q => and_congr_right fun _ => ?_
  have hp' : Rw_domain_d (U.weaken.eval (ρ.push Y)) (P.weaken.eval (ρ.push Y)) := by
    simpa only [Definitional.Term.eval_weaken] using hp
  have image := (rw_image_read_l hKP k (ρ.push Y) U.weaken P.weaken .newest).symm.trans
    (rw_image_sat_l hKP (ρ.push Y) k U.weaken P.weaken .newest hp')
  exact and_congr (by simpa only [Definitional.Term.eval_weaken, Definitional.Term.eval_newest] using image) Iff.rfl

noncomputable def Rw_fold_cert_d : List Rd_sym → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → M.Domain → Prop
  | [], _, _, _, _, V, S, W, T => W = V ∧ T = S
  | k :: L, B, U, R, P, V, S, W, T => ∃ A, M.mem A B ∧ ∃ Q, M.mem Q B ∧
      Rw_add_cert_d k B U R P V S A Q ∧ Rw_fold_cert_d L B U R P A Q W T
noncomputable def rw_fold_cert_m {n} (L : List Rd_sym) (B U R P V S W T : Term n) : Formula 1 n :=
  match L with
  | [] => .conj (Formula.extensionalEq W V) (Formula.extensionalEq T S)
  | k :: L => Formula.existsMem B (Formula.existsMem B.weaken
      (.conj (rw_add_cert_m k B.weaken.weaken U.weaken.weaken R.weaken.weaken P.weaken.weaken
        V.weaken.weaken S.weaken.weaken (.bound 1) .newest)
        (rw_fold_cert_m L B.weaken.weaken U.weaken.weaken R.weaken.weaken P.weaken.weaken
          (.bound 1) .newest W.weaken.weaken T.weaken.weaken)))
@[simp] theorem rw_fold_cert_closed_l {n} (L : List Rd_sym) (B U R P V S W T : Term n)
    (hB : B.freeSupport = []) (hU : U.freeSupport = []) (hR : R.freeSupport = []) (hP : P.freeSupport = [])
    (hV : V.freeSupport = []) (hS : S.freeSupport = []) (hW : W.freeSupport = []) (hT : T.freeSupport = []) :
    (rw_fold_cert_m L B U R P V S W T).FreeClosed := by
  induction L generalizing n with
  | nil => simp -implicitDefEqProofs [rw_fold_cert_m, Definitional.Formula.FreeClosed, *]
  | cons k L ih => simp -implicitDefEqProofs [rw_fold_cert_m, Definitional.Formula.FreeClosed, *]
theorem rw_fold_cert_delta_l {n} (L : List Rd_sym) (B U R P V S W T : Term n) :
    (rw_fold_cert_m L B U R P V S W T).IsDelta0 := by
  induction L generalizing n with
  | nil => exact .conj (.atom _ _ _) (.atom _ _ _)
  | cons k L ih => exact .existsMem _ (.existsMem _ (.conj (rw_add_cert_delta_l ..) (ih ..)))
theorem rw_fold_cert_sat_l (hKP : M.Models KP) {n} (ρ : Env M n) (L : List Rd_sym) (B U R P V S W T : Term n)
    (hp : Rw_domain_d (U.eval ρ) (P.eval ρ)) : Formula.satisfies ρ (rw_fold_cert_m L B U R P V S W T) ↔
      Rw_fold_cert_d L (B.eval ρ) (U.eval ρ) (R.eval ρ) (P.eval ρ) (V.eval ρ) (S.eval ρ) (W.eval ρ) (T.eval ρ) := by
  induction L generalizing n with
  | nil => simp only [rw_fold_cert_m, Rw_fold_cert_d, Formula.satisfies_conj_iff, Formula.satisfies_extensionalEq_iff_eq hKP.1]
  | cons k L ih =>
    simp only [rw_fold_cert_m, Rw_fold_cert_d, Formula.satisfies_existsMem_iff, Definitional.Term.eval_weaken]
    apply exists_congr; intro A; apply and_congr_right; intro _
    apply exists_congr; intro Q; apply and_congr_right; intro _
    have hp' : Rw_domain_d (U.weaken.weaken.eval ((ρ.push A).push Q))
        (P.weaken.weaken.eval ((ρ.push A).push Q)) := by simpa only [Definitional.Term.eval_weaken] using hp
    rw [Formula.satisfies_conj_iff, rw_add_cert_sat_l hKP _ _ _ _ _ _ _ _ _ _ hp', ih _ _ _ _ _ _ _ _ _ hp']
    simp only [Definitional.Term.eval_weaken, Definitional.Term.eval_newest]; rfl

theorem rw_fold_cert_mono_l {L B B' U R P V S W T} (h : Rw_fold_cert_d (M := M) L B U R P V S W T)
    (hb : M.MemberSubset B B') : Rw_fold_cert_d L B' U R P V S W T := by
  induction L generalizing V S with
  | nil => exact h
  | cons k L ih =>
    obtain_dep ⟨A, ha, Q, hq, ⟨Y, hy, Z, hz, h⟩, hf⟩ := h
    exact_pack ⟨A, hb A ha, Q, hb Q hq, ⟨Y, hb Y hy, Z, hb Z hz, h⟩, ih hf⟩
theorem rw_fold_cert_sound_l {L B U R P V S W T} (h : Rw_fold_cert_d (M := M) L B U R P V S W T) :
    Rw_fold_d L U R P V S W T := by
  induction L generalizing V S with
  | nil => exact h
  | cons k L ih =>
    obtain_dep ⟨A, _, Q, _, ⟨Y, _, Z, _, h⟩, hf⟩ := h
    exact ⟨A, Q, ⟨Y, Z, h⟩, ih hf⟩
theorem rw_fold_cert_exists_l (hKP : M.Models KP) {L U R P V S W T} (h : Rw_fold_d (M := M) L U R P V S W T) :
    ∃ B, Rw_fold_cert_d L B U R P V S W T := by
  induction L generalizing V S with
  | nil => exact ⟨U, h⟩
  | cons k L ih =>
    obtain_dep ⟨A, Q, ⟨Y, Z, hy⟩, hf⟩ := h
    obtain_dep ⟨D, hd⟩ := ih hf
    obtain_dep ⟨B, hb⟩ := kp_finite_cover_l hKP [A, Q, Y, Z, D]
    exact_pack ⟨B, A, (hb A (by simp)).2, Q, (hb Q (by simp)).2,
      ⟨Y, (hb Y (by simp)).2, Z, (hb Z (by simp)).2, hy⟩, rw_fold_cert_mono_l hd (hb D (by simp)).1⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Certificate

section _merged_1_Sigma1
/-! # Jensen 规范微后继的实际 Σ₁ 图

参数依次为输入序 R、输出序 S；输入、输出槽分别保存载体 U、V。
见证只保存有限构造的中间集合，Δ₀ 矩阵不检查或假定良序性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def rw_successor_s : S1_binary 2 where
  matrix := {
    -- 量词后的槽位：E,Y,P,Q,A,B,V,U,R,S。
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest <| Formula.existsMem (.bound 1) <| Formula.existsMem (.bound 2) <|
      Formula.existsMem (.bound 3) <| Formula.existsMem (.bound 4) <|
        .conj (pair0_m (.bound 1) (.bound 7) (.bound 7)) <|
          .conj (Formula.forallMem .newest .falsum) <|
            .conj (join0_m (.bound 4) (.bound 7) (.bound 1)) <|
              .conj (rw_table_m rw_append_s (.bound 7) (.bound 8) .newest (.bound 4) (.bound 3)) <|
                .conj (rw_domain_m (.bound 4) (.bound 2)) <|
                  rw_fold_cert_m rd_menu_l (.bound 5) (.bound 4) (.bound 3) (.bound 2)
                    (.bound 4) (.bound 3) (.bound 6) (.bound 9)
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.conj (pair0_delta_l ..) (.conj (.forallMem _ .falsum) (.conj (join0_delta_l ..)
        (.conj (rw_table_delta_l ..) (.conj (rw_domain_delta_l ..) (rw_fold_cert_delta_l ..)))))))))) }

noncomputable def Rw_successor_cert_d (B U R V S : M.Domain) : Prop :=
  ∃ A, M.mem A B ∧ ∃ Q, M.mem Q B ∧ ∃ P, M.mem P B ∧ ∃ Y, M.mem Y B ∧ ∃ E, M.mem E B ∧
    Pair_d M Y U U ∧ (∀ x, ¬ M.mem x E) ∧ M.IsUnionOfTwo A U Y ∧ Rw_rel_d (Rw_append_d U R E) A Q ∧
    Rw_domain_d A P ∧ Rw_fold_cert_d rd_menu_l B A Q P A Q V S

theorem rw_successor_matrix_l (hKP : M.Models KP) (ρ : Env M 2) (U V B : M.Domain) :
    rw_successor_s.matrix.toUnarySchema.denote ((ρ.push U).push V) B ↔
      Rw_successor_cert_d B U (ρ.bound 0) V (ρ.bound 1) := by
  let η A Q P Y E := ((((((((ρ.push U).push V).push B).push A).push Q).push P).push Y).push E)
  have fold A Q P Y E (hp : Rw_domain_d A P) :
      Formula.satisfies (η A Q P Y E) (rw_fold_cert_m rd_menu_l (.bound 5) (.bound 4) (.bound 3) (.bound 2)
        (.bound 4) (.bound 3) (.bound 6) (.bound 9)) ↔ Rw_fold_cert_d rd_menu_l B A Q P A Q V (ρ.bound 1) :=
    rw_fold_cert_sat_l hKP _ _ _ _ _ _ _ _ _ _ hp
  simp only [schema_read, rw_successor_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, pair0_sat_l hKP.1,
    Formula.satisfies_forallMem_iff, Formula.satisfies_falsum_iff, join0_sat_l, rw_table_formula_l hKP, rw_domain_sat_l hKP]
  simp only [Rw_rel_d, rw_append_sat_l hKP.1]
  change (∃ A, M.mem A B ∧ ∃ Q, M.mem Q B ∧ ∃ P, M.mem P B ∧ ∃ Y, M.mem Y B ∧ ∃ E, M.mem E B ∧
    Pair_d M Y U U ∧ (∀ x, M.mem x E → False) ∧ M.IsUnionOfTwo A U Y ∧ Rw_rel_d (Rw_append_d U (ρ.bound 0) E) A Q ∧
    Rw_domain_d A P ∧ Formula.satisfies (η A Q P Y E) (rw_fold_cert_m rd_menu_l (.bound 5) (.bound 4) (.bound 3) (.bound 2)
      (.bound 4) (.bound 3) (.bound 6) (.bound 9))) ↔ _
  constructor
  · rintro ⟨A, haB, Q, hqB, P, hpB, Y, hyB, E, heB, hy, he, ha, hq, hp, hf⟩
    exact_pack ⟨A, haB, Q, hqB, P, hpB, Y, hyB, E, heB, hy, he, ha, hq, hp, (fold A Q P Y E hp).mp hf⟩
  · rintro ⟨A, haB, Q, hqB, P, hpB, Y, hyB, E, heB, hy, he, ha, hq, hp, hf⟩
    exact_pack ⟨A, haB, Q, hqB, P, hpB, Y, hyB, E, heB, hy, he, ha, hq, hp, (fold A Q P Y E hp).mpr hf⟩

theorem rw_successor_cert_sound_l {B U R V S : M.Domain} (h : Rw_successor_cert_d B U R V S) :
    Rw_successor_d U R V S := by
  obtain_dep ⟨A, _, Q, _, P, _, Y, _, E, _, hy, he, ha, hq, hp, hf⟩ := h
  exact ⟨A, Q, ⟨Y, E, hy, he, ha, hq⟩, ⟨P, hp, rw_fold_cert_sound_l hf⟩⟩

theorem rw_successor_matrix_formula_l (hKP : M.Models KP) {n} (ρ : Env M n)
    (e : Fin 2 → Term n) (U V B : Term n) : Formula.satisfies ρ (rw_successor_s.matrix_m e U V B) ↔
      Rw_successor_cert_d (B.eval ρ) (U.eval ρ) ((e 0).eval ρ) (V.eval ρ) ((e 1).eval ρ) :=
  (rw_successor_s.matrix_sat_l ρ e U V B).trans (rw_successor_matrix_l hKP
    ⟨fun i => (e i).eval ρ, ρ.free⟩ (U.eval ρ) (V.eval ρ) (B.eval ρ))

theorem rw_successor_cert_exists_l (hKP : M.Models KP) {U R V S : M.Domain} (h : Rw_successor_d U R V S) :
    ∃ B, Rw_successor_cert_d B U R V S := by
  obtain_dep ⟨A, Q, ⟨Y, E, hy, he, ha, hq⟩, ⟨P, hp, hf⟩⟩ := h
  obtain_dep ⟨D, hd⟩ := rw_fold_cert_exists_l hKP hf
  obtain_dep ⟨B, hb⟩ := kp_finite_cover_l hKP [A, Q, P, Y, E, D]
  exact_pack ⟨B, A, (hb A (by simp)).2, Q, (hb Q (by simp)).2, P, (hb P (by simp)).2,
    Y, (hb Y (by simp)).2, E, (hb E (by simp)).2, hy, he, ha, hq, hp,
    rw_fold_cert_mono_l hd (hb D (by simp)).1⟩

theorem rw_successor_sat_l (hKP : M.Models KP) (ρ : Env M 2) (U V : M.Domain) :
    rw_successor_s.schema.denote ρ U V ↔ Rw_successor_d U (ρ.bound 0) V (ρ.bound 1) := by
  rw [S1_binary.sat_l]
  simp only [rw_successor_matrix_l hKP]
  exact ⟨fun ⟨_, h⟩ => rw_successor_cert_sound_l h, rw_successor_cert_exists_l hKP⟩

/-- 同一个 Σ₁ 公式在任意 KP 背景上定义唯一的有序微后继。 -/
theorem rw_successor_defined_l (hKP : M.Models KP) (U R : M.Domain) : ∃ V S,
    rw_successor_s.schema.denote (⟨Fin.cases R (fun _ => S), fun _ => U⟩ : Env M 2) U V ∧
      ∀ V' S', rw_successor_s.schema.denote (⟨Fin.cases R (fun _ => S'), fun _ => U⟩ : Env M 2) U V' → V' = V ∧ S' = S := by
  obtain_dep ⟨V, S, h⟩ := rw_successor_exists_l hKP U R
  exact ⟨V, S, (rw_successor_sat_l hKP _ U V).mpr h, fun V' S' h' =>
    rw_successor_unique_l hKP.1 ((rw_successor_sat_l hKP _ U V').mp h') h⟩

/-- 载体的局部性：微后继集合本身仍属于原有限基闭包。 -/
theorem rw_successor_carrier_closed_l (hKP : M.Models KP) {C U R V S : M.Domain}
    (hC : Rd_closed_d C) (hU : M.mem U C) (hu : M.TransitiveSet U) (h : Rw_successor_d U R V S) : M.mem V C := by
  obtain_dep ⟨A, Q, ha, hv⟩ := h
  have hs := rw_adjoin_carrier_l hKP.1 ha
  obtain_dep ⟨Y, hYC, hy⟩ := hC.exists_l hKP .pair hU hU hU
  obtain_dep ⟨A', hAC, hA⟩ := hC.union_l hKP hU hYC
  have heq : A' = A := hKP.1.eq_of_same_members _ _ fun x => (hA x).trans
    ((or_congr Iff.rfl ((hy x).trans ⟨fun h => (h.elim id id) ▸ (fun _ => Iff.rfl),
      fun h => Or.inl (hKP.1.eq_of_same_members x U h)⟩)).trans (hs x).symm)
  have hAC : M.mem A C := heq ▸ hAC
  apply rd_step_closed_l hKP hC hAC _ (rw_step_carrier_l hKP hv)
  intro x hx y hy
  exact (hs y).mpr (Or.inl (((hs x).mp hx).elim (fun hx => hu x hx y hy)
    (fun he => hKP.1.eq_of_same_members x U he ▸ hy)))

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Sigma1
