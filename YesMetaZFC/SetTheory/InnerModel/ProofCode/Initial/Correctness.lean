import YesMetaZFC.SetTheory.InnerModel.ProofCode.Parser.Names

section _merged_0_Bounding
/-! # 初段计算的统一候选集合与有界切片 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Pi_box_d (a ω C B : M.Domain) : Prop := ∃ S P, M.SuccessorOf S a ∧
  Rd_fun_d .prod ω C ω P ∧ Rd_fun_d .prod S P S B

theorem pi_box_exists_l (hKP : M.Models KP) (a ω C : M.Domain) : ∃ B, Pi_box_d a ω C B := by
  obtain_dep ⟨S, hs⟩ := KP.exists_successor hKP a
  obtain_dep ⟨P, hp⟩ := rd_fun_exists_l hKP .prod ω C ω
  obtain_dep ⟨B, hb⟩ := rd_fun_exists_l hKP .prod S P S
  exact_pack ⟨B, S, P, hs, hp, hb⟩

theorem pi_box_mem_l (hE : Extensional M) {a ω C B : M.Domain} (hb : Pi_box_d a ω C B) (v : M.Domain) :
    M.mem v B ↔ ∃ b, (M.mem b a ∨ b = a) ∧ ∃ n, M.mem n ω ∧ ∃ c, M.mem c C ∧ Rd_triple_d v b n c := by
  obtain_dep ⟨S, P, hs, hp, hb⟩ := hb
  constructor
  · intro hv
    obtain_dep ⟨b, p, hbS, hpP, hv⟩ := (hb v).mp hv
    obtain_dep ⟨n, c, hn, hc, hp⟩ := (hp p).mp hpP
    exact_pack ⟨b, ((hs b).mp hbS).imp_right (hE.eq_of_same_members _ _), n, hn, c, hc, p, hp, hv⟩
  · rintro ⟨b, hbS, n, hn, c, hc, p, hp', hv⟩
    exact (hb v).mpr ⟨b, p, (hs b).mpr (hbS.imp_right (fun (he : b = a) => he ▸ (fun _ => Iff.rfl))),
      (hp p).mpr ⟨n, c, hn, hc, hp'⟩, hv⟩

theorem pi_box_family_l (hE : Extensional M) {a ω C B : M.Domain}
    (ha : M.IsOrdinal a) (hω : Omega0_d ω) (hb : Pi_box_d a ω C B) :
    ∀ v, M.mem v B → ∃ b n c, Rd_triple_d v b n c ∧ M.IsOrdinal b ∧ KP.N0_d n ∧ M.mem c C := by
  intro v hv
  obtain_dep ⟨b, hb, n, hn, c, hc, hv⟩ := (pi_box_mem_l hE hb v).mp hv
  exact_pack ⟨b, n, c, hv, hb.elim ha.mem (fun he => he.symm ▸ ha), hω.2 n hn, hc⟩

theorem pi_box_contains_l (hM : M.Models KPi) {w a h c ω C B : M.Domain}
    (hw : Pn_name_d w a h c) (hω : Omega0_d ω) (hc : Rd_closure_d a C) (hb : Pi_box_d a ω C B) : M.mem w B := by
  obtain_dep ⟨R, hr, hcR⟩ := hw.2.2.2.2
  have he := rd_closure_unique_l hM hr hc; subst R
  exact (pi_box_mem_l (KPi.models_iff_l.mp hM).1.1 hb w).mpr
    ⟨a, Or.inr rfl, h, KPi.n0_in_inductive_l hM hω.1 hw.2.2.1, c, hcR, hw.1⟩

theorem pi_box_predecessor_l (hM : M.Models KPi) {w a h c ω C B v : M.Domain}
    (hw : Pn_name_d w a h c) (hω : Omega0_d ω) (hc : Rd_closure_d a C) (hb : Pi_box_d a ω C B)
    (hv : Pn_valid_d v) (hlt : Pn_lt_d v w) : M.mem v B := by
  obtain_dep ⟨b, n, d, hp, _, hn, _, R, hr, hd⟩ := hv
  have hba : M.mem b a ∨ b = a := ((pn_lt_iff_l hp hw.1).mp hlt).elim Or.inl (fun h => Or.inr h.1)
  have sub : M.MemberSubset b a := fun x hx => hba.elim (fun hb => hw.2.1.transitive b hb x hx) (fun he => he ▸ hx)
  exact (pi_box_mem_l (KPi.models_iff_l.mp hM).1.1 hb v).mpr
    ⟨b, hba, n, KPi.n0_in_inductive_l hM hω.1 hn, d, rd_closure_mono_l hM sub hr hc d hd, hp⟩

noncomputable def pi_test_s (φ : S1_binary 0) : Delta0BinarySchema 1 where
  code := closedₛ[by simp -implicitDefEqProofs] φ.matrix_m Fin.elim0 (.bound 1) (.bound 2) .newest
  delta0 := deltaₛ φ.matrix.delta0.bind_l _
theorem pi_test_sat_l (φ : S1_binary 0) (ρ : Env M 1) (v : M.Domain) :
    (∃ W, (pi_test_s φ).toBinarySchema.denote ρ v W) ↔ φ.schema.denote (jh_env_l v) v (ρ.bound 0) := by
  simp only [schema_read, pi_test_s, po_matrix_env_l φ (jh_env_l v)]
  exact (φ.sat_l (jh_env_l v) v (ρ.bound 0)).symm

noncomputable def pi_slice_s : S1_binary 1 := S1_binary.separate (pi_test_s pn_lt_s) (pi_test_s pn_not_lt_s)
theorem pi_slice_sat_l (hM : M.Models KPi) {w X I : M.Domain} (hw : Pn_valid_d w) (hx : ∀ v, M.mem v X → Pn_valid_d v) :
    pi_slice_s.schema.denote (rd_seed_env_l w) X I ↔ ∀ v, M.mem v I ↔ M.mem v X ∧ Pn_lt_d v w := by
  rw [pi_slice_s, S1_binary.separate_sat_l (KPi.models_iff_l.mp hM).1 _ _ _ _ _ (fun v hv => by
    rw [pi_test_sat_l, pi_test_sat_l]; exact pn_delta1_l hM (hx v hv) hw (jh_env_l v))]
  simp only [pi_test_sat_l, pn_lt_sat_l (KPi.models_iff_l.mp hM).1]; rfl
theorem pi_slice_exists_l (hM : M.Models KPi) {w X : M.Domain} (hw : Pn_valid_d w) (hx : ∀ v, M.mem v X → Pn_valid_d v) :
    ∃ I, pi_slice_s.schema.denote (rd_seed_env_l w) X I := by
  obtain_dep ⟨I, hi⟩ := pn_initial_in_l hM hx hw
  exact ⟨I, (pi_slice_sat_l hM hw hx).mpr hi⟩

noncomputable def Pi_wit_d (φ : S1_binary 1) (a x y W : M.Domain) : Prop := φ.matrix_binary.toBinarySchema.denote ((rd_seed_env_l a).push x) y W
noncomputable def pi_wit_m {n} (φ : S1_binary 1) (a x y W : Term n) : Formula 1 n := φ.matrix_m (fun _ => a) x y W
derive_free_closed pi_wit_m
theorem pi_wit_sat_l (φ : S1_binary 1) {n} (ρ : Env M n) (a x y W : Term n) :
    Formula.satisfies ρ (pi_wit_m φ a x y W) ↔ Pi_wit_d φ (a.eval ρ) (x.eval ρ) (y.eval ρ) (W.eval ρ) := by
  rw [pi_wit_m, S1_binary.matrix_sat_l]
  rfl
theorem pi_wit_value_l (φ : S1_binary 1) (a x y : M.Domain) : (∃ W, Pi_wit_d φ a x y W) ↔ φ.schema.denote (rd_seed_env_l a) x y :=
  (φ.sat_l (rd_seed_env_l a) x y).symm

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Bounding

section _merged_1_Formula
/-! # 精确全局初段的 Σ₁ 构造证书

先构造 (α+1)×ω×rud(α)，用总语法检查器分离全部合法码名，最后按规范码序
取目标之前的切片。证书只保存这些实际计算的中间集合及其有界验证材料。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Pi_build_d (w I : M.Domain) : Prop := ∃ a h c ω C B D,
  Rd_triple_d w a h c ∧ M.IsOrdinal a ∧ Omega0_d ω ∧ Rd_closure_d a C ∧ Pi_box_d a ω C B ∧
    pg_filter_s.schema.denote (rd_seed_env_l C) B D ∧ M.mem w D ∧ pi_slice_s.schema.denote (rd_seed_env_l w) D I

noncomputable def pi_initial_s : S1_binary 0 where
  matrix := {
    -- 量词之后为 Wi,Wd,Wr,D,B,P,S,C,ω,c,h,α,T,I,w。
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest <| Formula.existsMem (.bound 1) <| Formula.existsMem (.bound 2) <|
      Formula.existsMem (.bound 3) <| Formula.existsMem (.bound 4) <| Formula.existsMem (.bound 5) <|
      Formula.existsMem (.bound 6) <| Formula.existsMem (.bound 7) <| Formula.existsMem (.bound 8) <|
      Formula.existsMem (.bound 9) <| Formula.existsMem (.bound 10) <| Formula.existsMem (.bound 11) <|
        .conj (rd_triple0_m (.bound 14) (.bound 11) (.bound 10) (.bound 9)) <|
          .conj (KP.ord0_m (.bound 11)) <| .conj (omega0_m (.bound 8)) <|
            .conj (KP.succ0_m (.bound 6) (.bound 11)) <|
              .conj (rd_graph_m .prod (.bound 8) (.bound 7) (.bound 8) (.bound 5)) <|
                .conj (rd_graph_m .prod (.bound 6) (.bound 5) (.bound 6) (.bound 4)) <|
                  .conj (rd_closure_s.matrix_m Fin.elim0 (.bound 11) (.bound 7) (.bound 2)) <|
                    .conj (pi_wit_m pg_filter_s (.bound 7) (.bound 4) (.bound 3) (.bound 1)) <|
                      .conj (.mem (.bound 14) (.bound 3)) (pi_wit_m pi_slice_s (.bound 14) (.bound 3) (.bound 13) .newest)
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
        (.conj (rd_triple0_delta_l ..) (.conj (KP.ord0_delta_l _) (.conj (omega0_delta_l _)
          (.conj (KP.succ0_delta_l ..) (.conj (rd_graph_delta_l ..) (.conj (rd_graph_delta_l ..)
            (.conj (rd_closure_s.matrix.delta0.bind_l _) (.conj (pg_filter_s.matrix.delta0.bind_l _)
              (.conj (.mem _ _) (pi_slice_s.matrix.delta0.bind_l _))))))))))))))))))))) }

theorem pi_initial_build_l (hKP : M.Models KP) (ρ : Env M 0) (w I : M.Domain) :
    pi_initial_s.schema.denote ρ w I ↔ Pi_build_d w I := by
  rw [S1_binary.sat_l]
  simp only [schema_read, pi_initial_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    rd_triple0_sat_l hKP.1, KP.ord0_sat_l hKP, omega0_sat_l hKP.1, KP.succ0_sat_l hKP.1, rd_graph_sat_l hKP,
    po_matrix_env_l rd_closure_s ρ, pi_wit_sat_l, Formula.satisfies_mem_iff]
  change (∃ T a, M.mem a T ∧ ∃ h, M.mem h T ∧ ∃ c, M.mem c T ∧ ∃ ω, M.mem ω T ∧ ∃ C, M.mem C T ∧
    ∃ S, M.mem S T ∧ ∃ P, M.mem P T ∧ ∃ B, M.mem B T ∧ ∃ D, M.mem D T ∧ ∃ Wr, M.mem Wr T ∧
    ∃ Wd, M.mem Wd T ∧ ∃ Wi, M.mem Wi T ∧ Rd_triple_d w a h c ∧ M.IsOrdinal a ∧ Omega0_d ω ∧
      M.SuccessorOf S a ∧ Rd_fun_d .prod ω C ω P ∧ Rd_fun_d .prod S P S B ∧
        rd_closure_s.matrix_binary.toBinarySchema.denote (ρ.push a) C Wr ∧
          Pi_wit_d pg_filter_s C B D Wd ∧ M.mem w D ∧ Pi_wit_d pi_slice_s w D I Wi) ↔ _
  constructor
  · rintro ⟨T, a, _, h, _, c, _, ω, _, C, _, S, _, P, _, B, _, D, _, Wr, _, Wd, _, Wi, _, hw, ha, hω, hs, hp, hb, hr, hd, hwD, hi⟩
    exact_pack ⟨a, h, c, ω, C, B, D, hw, ha, hω,
      (rd_closure_sat_l hKP.1 ρ a C).mp ((rd_closure_s.sat_l ρ a C).mpr ⟨Wr, hr⟩),
      ⟨S, P, hs, hp, hb⟩, (pi_wit_value_l pg_filter_s C B D).mp ⟨Wd, hd⟩, hwD,
      (pi_wit_value_l pi_slice_s w D I).mp ⟨Wi, hi⟩⟩
  · rintro ⟨a, h, c, ω, C, B, D, hw, ha, hω, hr, ⟨S, P, hs, hp, hb⟩, hd, hwD, hi⟩
    obtain_dep ⟨Wr, hr⟩ := (rd_closure_s.sat_l ρ a C).mp ((rd_closure_sat_l hKP.1 ρ a C).mpr hr)
    obtain_dep ⟨Wd, hd⟩ := (pi_wit_value_l pg_filter_s C B D).mpr hd
    obtain_dep ⟨Wi, hi⟩ := (pi_wit_value_l pi_slice_s w D I).mpr hi
    obtain_dep ⟨T, ht⟩ := kp_finite_cover_l hKP [a, h, c, ω, C, S, P, B, D, Wr, Wd, Wi]
    exact_pack ⟨T, a, (ht a (by simp)).2, h, (ht h (by simp)).2, c, (ht c (by simp)).2, ω, (ht ω (by simp)).2,
      C, (ht C (by simp)).2, S, (ht S (by simp)).2, P, (ht P (by simp)).2, B, (ht B (by simp)).2,
      D, (ht D (by simp)).2, Wr, (ht Wr (by simp)).2, Wd, (ht Wd (by simp)).2, Wi, (ht Wi (by simp)).2,
      hw, ha, hω, hs, hp, hb, hr, hd, hwD, hi⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_Formula

section _merged_2_Correctness
/-! # 精确全局前驱集合的存在、唯一性及 Σ₁ 图 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def Pi_initial_d (w I : M.Domain) : Prop := Pn_valid_d w ∧ ∀ v, M.mem v I ↔ Pn_valid_d v ∧ Pn_lt_d v w

theorem pi_build_correct_l (hM : M.Models KPi) {w I : M.Domain} (hi : Pi_build_d w I) : Pi_initial_d w I := by
  obtain_dep ⟨a, h, c, ω, C, B, D, hw, ha, hω, hc, hb, hd, hwD, hi⟩ := hi
  have ht := rd_closure_transitive_l hM ha.transitive hc
  have family := pi_box_family_l (KPi.models_iff_l.mp hM).1.1 ha hω hb
  have hD := (pg_filter_sat_l hM ht family).mp hd
  have valid v hv := ((hD v).mp hv).2
  have hvw := valid w hwD
  have name : Pn_name_d w a h c := by
    obtain_dep ⟨b, n, d, hp⟩ := hvw
    obtain ⟨rfl, rfl, rfl⟩ := pc_triple_inj_l hw hp.1
    exact hp
  have hI := (pi_slice_sat_l hM hvw valid).mp hi
  refine ⟨hvw, fun v => (hI v).trans ?_⟩
  exact ⟨fun h => ⟨valid v h.1, h.2⟩, fun h => ⟨(hD v).mpr
    ⟨pi_box_predecessor_l hM name hω hc hb h.1 h.2, h.1⟩, h.2⟩⟩

theorem pi_build_exists_l (hM : M.Models KPi) {w : M.Domain} (hw : Pn_valid_d w) : ∃ I, Pi_build_d w I := by
  obtain_dep ⟨a, h, c, hn⟩ := hw
  obtain_dep ⟨C, hc, _⟩ := hn.2.2.2.2
  obtain ⟨ω, hω⟩ := omega0_exists_l hM
  obtain_dep ⟨B, hb⟩ := pi_box_exists_l (KPi.models_iff_l.mp hM).1 a ω C
  have ht := rd_closure_transitive_l hM hn.2.1.transitive hc
  have family := pi_box_family_l (KPi.models_iff_l.mp hM).1.1 hn.2.1 hω hb
  obtain_dep ⟨D, hd⟩ := pg_filter_exists_l hM ht family
  have hD := (pg_filter_sat_l hM ht family).mp hd
  have hwD := (hD w).mpr ⟨pi_box_contains_l hM hn hω hc hb, a, h, c, hn⟩
  obtain_dep ⟨I, hi⟩ := pi_slice_exists_l hM (show Pn_valid_d w from ⟨a, h, c, hn⟩) (fun v hv => ((hD v).mp hv).2)
  exact_pack ⟨I, a, h, c, ω, C, B, D, hn.1, hn.2.1, hω, hc, hb, hd, hwD, hi⟩

theorem pi_initial_unique_l (hE : Extensional M) {w I J : M.Domain} (hi : Pi_initial_d w I) (hj : Pi_initial_d w J) : I = J :=
  hE.eq_of_same_members I J (fun v => (hi.2 v).trans (hj.2 v).symm)

theorem pi_initial_exists_l (hM : M.Models KPi) {w : M.Domain} (hw : Pn_valid_d w) : ∃ I, Pi_initial_d w I :=
  (pi_build_exists_l hM hw).imp (fun _ hi => pi_build_correct_l hM hi)

theorem pi_initial_sat_l (hM : M.Models KPi) (ρ : Env M 0) (w I : M.Domain) :
    pi_initial_s.schema.denote ρ w I ↔ Pi_initial_d w I := by
  rw [pi_initial_build_l (KPi.models_iff_l.mp hM).1]
  refine ⟨pi_build_correct_l hM, fun hi => ?_⟩
  obtain_dep ⟨J, hj⟩ := pi_build_exists_l hM hi.1
  exact pi_initial_unique_l (KPi.models_iff_l.mp hM).1.1 (pi_build_correct_l hM hj) hi ▸ hj

end YesMetaZFC.SetTheory.InnerModel
end _merged_2_Correctness
