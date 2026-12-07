import YesMetaZFC.Model.SetTheory.Internal.Theory

/-! # 每个内部有限程序都有内部有限坐标界

固定程序，对其前缀长度作实际原公式的 ω 归纳。后继步只加入当前行的两个
坐标，故已有界与新坐标可由另一个内部自然数同时界住。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem scoord_unique_l {F r i j k l} (hF : M.IsSetFunction I F)
    (h : Scoord_d I F r i j) (g : Scoord_d I F r k l) : i = k ∧ j = l := by
  obtain_dep ⟨c, o, a, hc, ho, ha⟩ := h
  obtain_dep ⟨d, p, b, hd, hp, hb⟩ := g
  have he := hF.2 r c d hc hd
  subst d
  obtain ⟨_, rfl⟩ := I.injective ho hp
  exact I.injective ha hb

theorem sbound_exists_l (hZF : M.Models ZF) {ω n F} (hω : M.IsOmega ω) (hF : Sfm_d I ω n F) :
    ∃ b, M.mem b ω ∧ Sbound_d I F b := by
  classical
  have upper {a b} (ha : M.mem a ω) (hb : M.mem b ω) : ∃ d, M.mem d ω ∧ M.mem a d ∧ M.mem b d := by
    rcases (hω.isOrdinal (ZF.modelsKP hZF)).wellOrder.linear.compare a ha b hb with he | hab | hba
    · have he := hZF.1.eq_of_same_members a b he
      subst a
      obtain_dep ⟨d, hd, hdω⟩ := hω.1.2 b hb
      exact ⟨d, hdω, hd.predecessor_mem, hd.predecessor_mem⟩
    · obtain_dep ⟨d, hd, hdω⟩ := hω.1.2 b hb
      exact ⟨d, hdω, (hd a).mpr (Or.inl hab), hd.predecessor_mem⟩
    · obtain_dep ⟨d, hd, hdω⟩ := hω.1.2 a ha
      exact ⟨d, hdω, hd.predecessor_mem, (hd b).mpr (Or.inl hba)⟩
  have enlarge {b i j} (hb : M.mem b ω) (hi : M.mem i ω) (hj : M.mem j ω) :
      ∃ d, M.mem d ω ∧ M.MemberSubset b d ∧ M.mem i d ∧ M.mem j d := by
    obtain_dep ⟨e, he, hbe, hie⟩ := upper hb hi
    obtain_dep ⟨d, hd, hed, hjd⟩ := upper he hj
    have heD := (hω.members_areOrdinals (ZF.modelsKP hZF) d hd).transitive e hed
    exact ⟨d, hd, fun x hx => heD x ((hω.members_areOrdinals (ZF.modelsKP hZF) e he).transitive b hbe x hx), heD i hie, hjd⟩
  have row {r c} (hr : M.mem r ω) (hc : M.PairMember I r c F) :
      ∃ i j, Scoord_d I F r i j ∧ M.mem i ω ∧ M.mem j ω := by
    have op {k i j} (hs : Sop_d I k c i j) (hi : M.mem i ω) (hj : M.mem j ω) :
        ∃ i j, Scoord_d I F r i j ∧ M.mem i ω ∧ M.mem j ω := by
      obtain_dep ⟨a, o, _, ha, ho⟩ := hs
      exact ⟨i, j, ⟨c, o, a, hc, ho, ha⟩, hi, hj⟩
    rcases hF.2.2 r c hc with ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩
    · exact op hs hi hj
    · exact op hs hi hj
    · exact op hs (hω.transitive (ZF.modelsKP hZF) r hr i hi) (hω.transitive (ZF.modelsKP hZF) r hr j hj)
    · exact op hs hi (hω.transitive (ZF.modelsKP hZF) r hr j hj)
  let ρ : Env M 2 := (⟨fun _ => ω, fun _ => ω⟩ : Env M 1).push F
  let φ : UnarySchema 2 := {
    code := closedₛ .existsE (.conj (.mem .newest (.bound 3)) (.forallE (.forallE (.forallE
      (.imp (.mem (.bound 2) (.bound 4)) (.imp (scoord_m (𝒞 := 𝒞) (.bound 5) (.bound 2) (.bound 1) .newest)
        (.conj (.mem (.bound 1) (.bound 3)) (.mem .newest (.bound 3))))))))) }
  have hφ m : φ.denote ρ m ↔ ∃ b, M.mem b ω ∧
      ∀ r i j, M.mem r m → Scoord_d I F r i j → M.mem i b ∧ M.mem j b := by
    simp only [schema_eval, φ, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      Formula.satisfies_forall_iff, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, scoord_sat_l I]
    rfl
  have bound : ∀ m, M.mem m ω → ∃ b, M.mem b ω ∧
      ∀ r i j, M.mem r m → Scoord_d I F r i j → M.mem i b ∧ M.mem j b := by
    apply hω.induction (fun m => ∃ b, M.mem b ω ∧
      ∀ r i j, M.mem r m → Scoord_d I F r i j → M.mem i b ∧ M.mem j b)
    · obtain_dep ⟨D, hD⟩ := ZF.separation_exists_d hZF φ ρ ω
      exact ⟨D, fun m => (hD m).trans (and_congr_right fun _ => hφ m)⟩
    · intro e he
      obtain_dep ⟨b, _, hb⟩ := hω.1.1
      exact ⟨b, hb, fun r _ _ hr _ => (he r hr).elim⟩
    · rintro m hm ⟨b, hb, hbound⟩ s hs
      by_cases hx : ∃ c, M.PairMember I m c F
      · obtain_dep ⟨c, hc⟩ := hx
        obtain_dep ⟨i, j, hij, hi, hj⟩ := row hm hc
        obtain_dep ⟨d, hd, hbd, hid, hjd⟩ := enlarge hb hi hj
        refine ⟨d, hd, fun r a b hr hab => ?_⟩
        rcases (hs r).mp hr with hr | hr
        · exact ⟨hbd a (hbound r a b hr hab).1, hbd b (hbound r a b hr hab).2⟩
        · have he := hZF.1.eq_of_same_members r m hr
          subst r
          obtain ⟨rfl, rfl⟩ := scoord_unique_l I hF.2.1.2.1 hab hij
          exact ⟨hid, hjd⟩
      · refine ⟨b, hb, fun r i j hr hc => ?_⟩
        rcases (hs r).mp hr with hr | hr
        · exact hbound r i j hr hc
        · have he := hZF.1.eq_of_same_members r m hr
          subst r
          obtain_dep ⟨c, _, _, hc, _⟩ := hc
          exact (hx ⟨c, hc⟩).elim
  obtain_dep ⟨b, hb, hh⟩ := bound n hF.1
  refine ⟨b, hb, fun r i j hr => hh r i j ?_ hr⟩
  obtain_dep ⟨c, _, _, hc, _⟩ := hr
  exact (hF.2.1.2.2 r).mpr ⟨c, hc⟩

end YesMetaZFC.SetTheory.Internal

/-! ## 内部有限支撑上的真值一致性

两份完整赋值若在程序坐标界内相同，则每一行真值相同。量词步对两份赋值
更新同一变量、同一见证；归纳性质是实际满足公式，覆盖全部内部有限程序。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ssat_agree_l (hZF : M.Models ZF) {ω X R E F n b r f g}
    (hF : Sfm_d I ω n F) (hb : Sbound_d I F b) (hE : M.IsFunctionSpace I E ω X)
    (hr : M.mem r n) (hf : M.mem f E) (hg : M.mem g E) (ha : Senv_agree_d I b f g) :
    Ssat_d I X R E F n r f ↔ Ssat_d I X R E F n r g := by
  obtain_dep ⟨H, hH⟩ := seval_exists_l I hZF X R E F hF.2.1.1
  let ρ : Env M 6 := (((((⟨fun _ => X, fun _ => X⟩ : Env M 1).push R).push E).push F).push n).push b
  let φ : UnarySchema 6 := {
    code := closedₛ Formula.forallMem (.bound 4) (Formula.forallMem (.bound 5)
      (.imp (senv_agree_m (𝒞 := 𝒞) (.bound 3) (.bound 1) .newest)
        (.iff (ssat_m (𝒞 := 𝒞) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 2) (.bound 1))
          (ssat_m (𝒞 := 𝒞) (.bound 8) (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 2) .newest)))) }
  have hφ k : φ.denote ρ k ↔ ∀ f, M.mem f E → ∀ g, M.mem g E → Senv_agree_d I b f g →
      (Ssat_d I X R E F n k f ↔ Ssat_d I X R E F n k g) := by
    simp only [schema_eval, φ, Formula.satisfies_forallMem_iff, Formula.satisfies_imp_iff,
      Formula.satisfies_iff_iff, senv_agree_sat_l I, ssat_sat_l I hZF.1]
    rfl
  suffices hh : φ.denote ρ r from (hφ r).mp hh f hf g hg ha
  apply sfm_induction_l I hZF hF φ ρ ?_ hr
  intro r hr ih
  apply (hφ r).mpr
  intro f hf g hg ha
  obtain_dep ⟨c, hc⟩ := (hF.2.1.2.2 r).mp hr
  rcases hF.2.2 r c hc with ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩ | ⟨i, j, hs, hi, hj⟩
  · obtain_dep ⟨hib, hjb⟩ := hb.operands_l I hc hs
    obtain_dep ⟨x, _, hx⟩ := ((hE f).mp hf).2.2 i hi
    obtain_dep ⟨y, _, hy⟩ := ((hE f).mp hf).2.2 j hj
    exact (ssat_rel_l I hZF hF hH hc hs hE hf hx hy).trans
      (ssat_rel_l I hZF hF hH hc hs hE hg ((ha i x hib).mp hx) ((ha j y hjb).mp hy)).symm
  · obtain_dep ⟨hib, hjb⟩ := hb.operands_l I hc hs
    obtain_dep ⟨x, _, hx⟩ := ((hE f).mp hf).2.2 i hi
    obtain_dep ⟨y, _, hy⟩ := ((hE f).mp hf).2.2 j hj
    exact (ssat_eq_l I hZF hF hH hc hs hE hf hx hy).trans
      (ssat_eq_l I hZF hF hH hc hs hE hg ((ha i x hib).mp hx) ((ha j y hjb).mp hy)).symm
  · rw [ssat_nor_l I hZF hF hH hc hs hf, ssat_nor_l I hZF hF hH hc hs hg]
    exact not_congr (or_congr ((hφ i).mp (ih i hi) f hf g hg ha) ((hφ j).mp (ih j hj) f hf g hg ha))
  · have transfer {f g} (hf : M.mem f E) (hg : M.mem g E) (ha : Senv_agree_d I b f g) :
        (∃ x h, M.mem x X ∧ Senv_update_d I f i x h ∧ Ssat_d I X R E F n j h) →
          ∃ x k, M.mem x X ∧ Senv_update_d I g i x k ∧ Ssat_d I X R E F n j k := by
      rintro ⟨x, h, hx, hh, ht⟩
      obtain_dep ⟨k, hk, hK⟩ := senv_update_exists_l I hZF ((hE g).mp hg) hi hx
      have hhE := (hE h).mpr (hh.function_l I ((hE f).mp hf) hi hx)
      exact ⟨x, k, hx, hk, ((hφ j).mp (ih j hj) h hhE k ((hE k).mpr hK) (ha.update_l I hh hk)).mp ht⟩
    rw [ssat_exists_l I hZF hF hH hc hs hf, ssat_exists_l I hZF hF hH hc hs hg]
    exact ⟨transfer hf hg ha, transfer hg hf (ha.symm_l I)⟩

end YesMetaZFC.SetTheory.Internal
