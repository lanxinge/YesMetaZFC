import YesMetaZFC.SetTheory.InnerModel.ProofCode.Erasure

section _merged_0_Table
/-! # 合法码集合上的完整 Σ₁ 求值表

表中包含每个输入码的值，且没有额外条目。这个完整性结论使后续最小码
检查可以只遍历已集合化的候选域，而不在全宇宙中否定另一条 Σ₁ 求值关系。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def pc_named_s : S1_binary 0 where
  matrix := {
    code := closedₛ Formula.existsMem .newest (Formula.existsMem (.bound 1) (Formula.existsMem (.bound 2)
      (.conj (pc_cert_m (.bound 1) (.bound 3)) (.conj (pc_at_m (.bound 1) (.bound 2) (.bound 5) .newest)
        (kpair0_m (.bound 4) (.bound 5) .newest)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (pc_cert_delta_l ..)
      (.conj (pc_at_delta_l ..) (kpair0_delta_l ..))))) }

theorem pc_named_sat_l (hKP : M.Models KP) (ρ : Env M 0) (c p : M.Domain) :
    pc_named_s.schema.denote ρ c p ↔ ∃ x, Pc_eval_d c x ∧ KPair_d M p c x := by
  rw [S1_binary.sat_l]
  simp only [schema_read, pc_named_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff,
    pc_cert_sat_l hKP, pc_at_sat_l hKP.1, kpair0_sat_l hKP.1]
  change (∃ T h, M.mem h T ∧ ∃ F, M.mem F T ∧ ∃ x, M.mem x T ∧ Pc_cert_d F T ∧ Pc_at_d F h c x ∧ KPair_d M p c x) ↔ _
  exact ⟨fun ⟨T, h, _, F, _, x, _, hf, hx, hp⟩ => ⟨x, ⟨h, T, F, hf, hx⟩, hp⟩,
    fun ⟨x, ⟨h, T, F, hf, hx⟩, hp⟩ => ⟨T, h, (hf.at_l hx).1, F, hf.graph, x, (hf.at_l hx).2.2.1, hf, hx, hp⟩⟩

noncomputable def Pc_table_d (C F : M.Domain) : Prop :=
  ∀ p, M.mem p F ↔ ∃ c, M.mem c C ∧ ∃ x, Pc_eval_d c x ∧ KPair_d M p c x

noncomputable def pc_table_s : S1_binary 0 := pc_named_s.image

theorem pc_table_sat_l (hM : M.Models KPi) (ρ : Env M 0) (C F : M.Domain)
    (hc : ∀ c, M.mem c C → Ps_valid_d c) : pc_table_s.schema.denote ρ C F ↔ Pc_table_d C F := by
  let hKP := (KPi.models_iff_l.mp hM).1
  rw [pc_table_s, S1_binary.image_sat_l hKP]
  · simp only [pc_named_sat_l hKP]; rfl
  · intro c h
    obtain_dep ⟨x, hx⟩ := ps_eval_total_l hM (hc c h)
    obtain_dep ⟨p, hp⟩ := (kp_pair_l hKP).total c x
    exact ⟨p, (pc_named_sat_l hKP ρ c p).mpr ⟨x, hx, hp⟩⟩
  · intro c _ p q hp hq
    obtain_dep ⟨x, hx, hp⟩ := (pc_named_sat_l hKP ρ c p).mp hp
    obtain_dep ⟨y, hy, hq⟩ := (pc_named_sat_l hKP ρ c q).mp hq
    have he := pc_eval_unique_l hM hx hy; subst y
    exact kpair_unique_l M hKP.1 hp hq

theorem pc_table_exists_l (hM : M.Models KPi) (C : M.Domain) (hc : ∀ c, M.mem c C → Ps_valid_d c) :
    ∃ F, Pc_table_d C F := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let ρ := jh_env_l C
  obtain ⟨F, hf⟩ := KP.s1_image_l hKP pc_named_s ρ C (by
    intro c h
    obtain_dep ⟨x, hx⟩ := ps_eval_total_l hM (hc c h)
    obtain_dep ⟨p, hp⟩ := (kp_pair_l hKP).total c x
    exact ⟨p, (pc_named_sat_l hKP ρ c p).mpr ⟨x, hx, hp⟩⟩) (by
    intro c _ p q hp hq
    obtain_dep ⟨x, hx, hp⟩ := (pc_named_sat_l hKP ρ c p).mp hp
    obtain_dep ⟨y, hy, hq⟩ := (pc_named_sat_l hKP ρ c q).mp hq
    have he := pc_eval_unique_l hM hx hy; subst y
    exact kpair_unique_l M hKP.1 hp hq)
  exact ⟨F, fun p => (hf p).trans (exists_congr fun c => and_congr_right fun _ => pc_named_sat_l hKP ρ c p)⟩

theorem Pc_table_d.entry_l {C F c x : M.Domain} (hf : Pc_table_d C F) :
    Rd_entry_d c x F ↔ M.mem c C ∧ Pc_eval_d c x := by
  constructor
  · rintro ⟨p, hp, hpf⟩
    obtain_dep ⟨d, hd, y, hy, hg⟩ := (hf p).mp hpf
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hg hp
    exact ⟨hd, hy⟩
  · rintro ⟨hc, n, T, G, hg, r, hr, p, hp, hrc⟩
    exact ⟨p, hp, (hf p).mpr ⟨c, hc, x, ⟨n, T, G, hg, r, hr, p, hp, hrc⟩, hp⟩⟩

theorem pc_table_unique_l (hE : Extensional M) {C F G : M.Domain} (hf : Pc_table_d C F) (hg : Pc_table_d C G) : F = G :=
  hE.eq_of_same_members F G (fun p => (hf p).trans (hg p).symm)

end YesMetaZFC.SetTheory.InnerModel
end _merged_0_Table

section _merged_1_SetCover
/-! # 构造集族的集合大小编码域

Σ₁ 收集同时收集码与求值证书，随后只用 Δ₀ 分离筛掉额外对象。
所得实际求值表满射到给定集合，不使用外部选择函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}}

noncomputable def pc_code_s : S1_binary 0 where
  matrix := {
    code := closedₛ[by simp -implicitDefEqProofs [Definitional.Formula.FreeClosed]] Formula.existsMem .newest (Formula.existsMem (.bound 1)
      (.conj (pc_cert_m .newest (.bound 2)) (pc_at_m .newest (.bound 1) (.bound 3) (.bound 4))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (pc_cert_delta_l ..) (pc_at_delta_l ..))) }

theorem pc_code_sat_l (hKP : M.Models KP) (ρ : Env M 0) (x c : M.Domain) :
    pc_code_s.schema.denote ρ x c ↔ Pc_eval_d c x := by
  rw [S1_binary.sat_l]
  simp only [schema_read, pc_code_s, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, pc_cert_sat_l hKP, pc_at_sat_l hKP.1]
  change (∃ T h, M.mem h T ∧ ∃ F, M.mem F T ∧ Pc_cert_d F T ∧ Pc_at_d F h c x) ↔ _
  exact ⟨fun ⟨T, h, _, F, _, hf, hx⟩ => ⟨h, T, F, hf, hx⟩,
    fun ⟨h, T, F, hf, hx⟩ => ⟨T, h, (hf.at_l hx).1, F, hf.graph, hf, hx⟩⟩

theorem pc_set_cover_l (hM : M.Models KPi) (X : M.Domain) (hx : ∀ x, M.mem x X → L_d x) :
    ∃ C F, Pc_table_d C F ∧ Fn0_d C X F ∧ ∀ x, M.mem x X → ∃ c, M.mem c C ∧ Rd_entry_d c x F := by
  let hKP := (KPi.models_iff_l.mp hM).1
  let η := jh_env_l X
  obtain ⟨B, hb⟩ := KP.s1_collection_l hKP pc_code_s η X (by
    intro x h
    obtain_dep ⟨c, hc⟩ := (pc_coded_iff_l hM x).mpr (hx x h)
    exact ⟨c, (pc_code_sat_l hKP η x c).mpr hc⟩)
  let e : Fin 3 → Fin 5 := Fin.cases 0 (Fin.cases 2 (fun _ => 1))
  let ρ := (η.push X).push B
  let δ : Delta0UnarySchema 2 := {
    code := closedₛ[by simp -implicitDefEqProofs [pc_code_s.matrix.code.closed]] Formula.existsMem (.bound 2) (Formula.existsMem (.bound 2) (pc_code_s.matrix.code.erase.rename e))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (pc_code_s.matrix.delta0.rename_l e)) }
  have he c x w : (((ρ.push c).push x).push w).reindex e = ((η.push x).push c).push w := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => Fin.elim0 i)))), rfl⟩
  have hδ c : δ.toUnarySchema.denote ρ c ↔ ∃ x, M.mem x X ∧ ∃ w, M.mem w B ∧
      pc_code_s.matrix.toUnarySchema.denote ((η.push x).push c) w := by
    simp only [schema_eval, δ, Formula.satisfies_existsMem_iff, Formula.satisfies_rename, he]
    rfl
  obtain_dep ⟨C, hC⟩ := KP.separation_exists_d hKP δ ρ B
  have source c (hc : M.mem c C) : ∃ x, M.mem x X ∧ Pc_eval_d c x := by
    obtain_dep ⟨x, hx, w, _, hw⟩ := (hδ c).mp ((hC c).mp hc).2
    exact ⟨x, hx, (pc_code_sat_l hKP η x c).mp ((pc_code_s.sat_l η x c).mpr ⟨w, hw⟩)⟩
  have onto x (hx : M.mem x X) : ∃ c, M.mem c C ∧ Pc_eval_d c x := by
    obtain_dep ⟨c, hc, w, hwB, hw⟩ := hb x hx
    exact ⟨c, (hC c).mpr ⟨hc, (hδ c).mpr ⟨x, hx, w, hwB, hw⟩⟩,
      (pc_code_sat_l hKP η x c).mp ((pc_code_s.sat_l η x c).mpr ⟨w, hw⟩)⟩
  obtain_dep ⟨F, hf⟩ := pc_table_exists_l hM C (fun c hc => (source c hc).elim fun _ h => pc_eval_valid_l hKP h.2)
  have bound {c x} (hc : M.mem c C) (he : Pc_eval_d c x) : M.mem x X := by
    obtain_dep ⟨y, hy, h⟩ := source c hc
    exact pc_eval_unique_l hM h he ▸ hy
  refine ⟨C, F, hf, ⟨?_, ?_, ?_⟩, fun x hx => ?_⟩
  · intro p hp
    obtain_dep ⟨c, hc, x, hx, hp⟩ := (hf p).mp hp
    exact ⟨c, hc, x, bound hc hx, hp⟩
  · intro c hc
    obtain_dep ⟨x, hx, h⟩ := source c hc
    exact ⟨x, hx, hf.entry_l.mpr ⟨hc, h⟩⟩
  · intro c _ x _ y _ hx hy
    exact pc_eval_unique_l hM (hf.entry_l.mp hx).2 (hf.entry_l.mp hy).2
  · obtain_dep ⟨c, hc, he⟩ := onto x hx
    exact ⟨c, hc, hf.entry_l.mpr ⟨hc, he⟩⟩

end YesMetaZFC.SetTheory.InnerModel
end _merged_1_SetCover
