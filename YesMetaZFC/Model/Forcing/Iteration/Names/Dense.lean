import YesMetaZFC.Model.Forcing.Proper.Elementary.FirstPreimage
import YesMetaZFC.Model.Forcing.Reflection.Transitive
import YesMetaZFC.Model.Forcing.Proper.Master.Basic
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.Model.Forcing.Iteration.Names.Quotient

section _merged_0_DenseProjection
/-! # 稠密集向前段的投影及内部见证

以所有前段上界刻画投影下界，公式只量化实际条件载体。这样在 H(χ) 中
反射投影集和稠密见证只需传递绝对性，不要求 H(χ) 满足 ZF。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}}

set_predicate Prj_wit_d[M] / prj_wit_m (B R D V E r a s) in M :=
  ⟪s ∈ D ∧ s ∈ E ∧ entry_sat_l(s, r, V) ∧ (∀ b ∈ B, entry_sat_l(s, b, V) → entry_sat_l(a, b, R))⟫


set_predicate Prj_case_d / prj_case_m (B R D V E r a) in M :=
  ⟪¬ Formula.satisfies_extensionalEq_iff_eq(a, B) ∧
    (¬ cmp_sat_l(D, V, D, a, r) ∨ ∃ s, prj_wit_sat_l(B, R, D, V, E, r, a, s))⟫

set_predicate Prj_set_d[M] / prj_set_m (B R D V E r Z) in M :=
  ⟪Z ⊆ B ∧ ∀ a ∈ B, a ∈ Z ↔ Prj_case_d(B, R, D, V, E, r, a)⟫

theorem prj_set_exists_l (hZF : M.Models ZF) (B R D V E r : M.Domain) : ∃ Z, Prj_set_d M B R D V E r Z := by
  let ρ₀ : Env M 3 := ((⟨fun _ => B, fun _ => B⟩ : Env M 1).push R).push D
  let ρ : Env M 6 := ((ρ₀.push V).push E).push r
  let φ : UnarySchema 6 := { code := closedₛ prj_case_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  obtain_dep ⟨Z, hZ⟩ := ZF.separation_exists_d hZF φ ρ B
  exact ⟨Z, (fun a ha => ((hZ a).mp ha).1), fun a ha =>
    (hZ a).trans ((and_iff_right ha).trans (readₛ prj_case_sat_l hZF.1 _ _ _ _ _ _ _ _))⟩

section Absolute
variable {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) {c H J}
  (hM : Smdl_d I c H J) (hJ : ∀ x y, M.PairMember I x y J ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
  (hH : M.TransitiveSet H)
local_alias "L" => smdl_structure_l I (R := J) (And.left (And.right hM))
include hJ hH

theorem smem_cmp_l (B R z p q : (L).Domain) : Cmp_d L B R z p q ↔ Cmp_d M B.val R.val z.val p.val q.val := by
  constructor
  · rintro ⟨a, ha, haq⟩
    exact ⟨a.val, (smem_below_l I hM hJ hH B R z a p).mp ha, (smem_entry_l I hM hJ hH a q R).mp haq⟩
  · rintro ⟨a, ha, haq⟩
    let a' : (L).Domain := ⟨a, hH B.val B.property a ha.1⟩
    exact ⟨a', (smem_below_l I hM hJ hH B R z a' p).mpr ha, (smem_entry_l I hM hJ hH a' q R).mpr haq⟩

theorem smem_prj_wit_l (B R D V E r a s : (L).Domain) :
    Prj_wit_d L B R D V E r a s ↔ Prj_wit_d M B.val R.val D.val V.val E.val r.val a.val s.val := by
  unfold Prj_wit_d
  apply and_congr (smem_member_l I hM hJ s D)
  apply and_congr (smem_member_l I hM hJ s E)
  apply and_congr (smem_entry_l I hM hJ hH s r V)
  constructor
  · intro hh b hb hsb
    let b' : (L).Domain := ⟨b, hH B.val B.property b hb⟩
    exact (smem_entry_l I hM hJ hH a b' R).mp (hh b' ((smem_member_l I hM hJ b' B).mpr hb)
      ((smem_entry_l I hM hJ hH s b' V).mpr hsb))
  · intro hh b hb hsb
    exact (smem_entry_l I hM hJ hH a b R).mpr (hh b.val ((smem_member_l I hM hJ b B).mp hb)
      ((smem_entry_l I hM hJ hH s b V).mp hsb))

theorem smem_prj_case_l (B R D V E r a : (L).Domain) :
    (a ≠ B ∧ (¬ Cmp_d L D V D a r ∨ ∃ s, Prj_wit_d L B R D V E r a s)) ↔
    (a.val ≠ B.val ∧ (¬ Cmp_d M D.val V.val D.val a.val r.val ∨
      ∃ s, Prj_wit_d M B.val R.val D.val V.val E.val r.val a.val s)) := by
  apply and_congr (not_congr ⟨congrArg Subtype.val, fun h => Subtype.ext h⟩)
  apply or_congr (not_congr (smem_cmp_l I hM hJ hH D V D a r))
  constructor
  · rintro ⟨s, hs⟩
    exact ⟨s.val, (smem_prj_wit_l I hM hJ hH B R D V E r a s).mp hs⟩
  · rintro ⟨s, hs⟩
    let s' : (L).Domain := ⟨s, hH D.val D.property s hs.1⟩
    exact ⟨s', (smem_prj_wit_l I hM hJ hH B R D V E r a s').mpr hs⟩

theorem smem_prj_set_l (B R D V E r Z : (L).Domain) :
    Prj_set_d L B R D V E r Z ↔ Prj_set_d M B.val R.val D.val V.val E.val r.val Z.val := by
  have hh (a : (L).Domain) := smem_prj_case_l I hM hJ hH B R D V E r a
  constructor
  · rintro ⟨hz, hf⟩
    refine ⟨(smem_subset_l I hM hJ hH Z B).mp hz, fun a ha => ?_⟩
    let a' : (L).Domain := ⟨a, hH B.val B.property a ha⟩
    exact (smem_member_l I hM hJ a' Z).symm.trans
      ((hf a' ((smem_member_l I hM hJ a' B).mpr ha)).trans (hh a'))
  · rintro ⟨hz, hf⟩
    exact ⟨(smem_subset_l I hM hJ hH Z B).mpr hz, fun a ha => (smem_member_l I hM hJ a Z).trans
      ((hf a.val ((smem_member_l I hM hJ a B).mp ha)).trans (hh a).symm)⟩
end Absolute

variable (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

/-- 投影稠密集和其中的旧条件见证均在同一个 N 内取得。 -/
theorem selem_prj_set_l {ω χ H c J d N S B R D V E r}
    (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (hJ : ∀ x y, M.PairMember I x y J ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d I c d H J N S) (hElem : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hD : M.mem D N) (hV : M.mem V N) (hE : M.mem E N) (hr : M.mem r N) :
    (∃ Z, M.mem Z N ∧ Prj_set_d M B R D V E r Z) ∧
    ∀ a, M.mem a N → (∃ s, Prj_wit_d M B R D V E r a s) → ∃ s, M.mem s N ∧ Prj_wit_d M B R D V E r a s := by
  let L := smdl_structure_l I (R := J) hSub.source.2.1
  let Q := smdl_structure_l I (R := S) hSub.target.2.1
  let f : Fin 6 → M.Domain := Fin.cases r (Fin.cases E (Fin.cases V (Fin.cases D (Fin.cases R (fun _ => B)))))
  have hf : ∀ i, M.mem (f i) N := Fin.cases hr (Fin.cases hE (Fin.cases hV (Fin.cases hD (Fin.cases hR (fun _ => hB)))))
  let ρ : Env L 6 := ⟨fun i => ⟨f i, hSub.subset _ (hf i)⟩, fun _ => ⟨B, hSub.subset _ hB⟩⟩
  let η : Env Q 6 := ⟨fun i => ⟨f i, hf i⟩, fun _ => ⟨B, hB⟩⟩
  have htr := ZF.h_transitive_l I hZF hH
  have hLE := smem_ext_l I hSub.source hJ htr hZF.1
  constructor
  · let φ : UnarySchema 6 := { code := closedₛ prj_set_m (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    have hφ (Z : L.Domain) : φ.denote ρ Z ↔ Prj_set_d M B R D V E r Z.val := by
      apply (UnarySchema.read_open _ _ ρ Z).trans
      exact (prj_set_sat_l hLE _ _ _ _ _ _ _ _).trans (smem_prj_set_l I hSub.source hJ htr _ _ _ _ _ _ Z)
    obtain_dep ⟨Z, hZ⟩ := prj_set_exists_l hZF B R D V E r
    have hZH := ZF.h_subsets_l I hZF hχ hH (hSub.subset B hB) Z hZ.1
    obtain_dep ⟨Z', hZ'⟩ := selem_witness_l I hZF hω hSub hElem φ ρ η (fun _ => rfl)
      ⟨⟨Z, hZH⟩, (hφ _).mpr hZ⟩
    exact ⟨Z'.val, Z'.property, (hφ _).mp hZ'⟩
  · intro a ha ⟨s, hs⟩
    let φ : UnarySchema 7 := { code := closedₛ prj_wit_m (.bound 7) (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
    let a' : L.Domain := ⟨a, hSub.subset a ha⟩
    have hφ (s : L.Domain) : φ.denote (ρ.push a') s ↔ Prj_wit_d M B R D V E r a s.val := by
      apply (UnarySchema.read_open _ _ (ρ.push a') s).trans
      exact (prj_wit_sat_l hLE _ _ _ _ _ _ _ _ _).trans (smem_prj_wit_l I hSub.source hJ htr _ _ _ _ _ _ a' s)
    have hsH := htr D (hSub.subset D hD) s hs.1
    obtain_dep ⟨s', hs'⟩ := selem_witness_l I hZF hω hSub hElem φ (ρ.push a') (η.push ⟨a, ha⟩) (Fin.cases rfl (fun _ => rfl))
      ⟨⟨s, hsH⟩, (hφ _).mpr hs⟩
    exact ⟨s'.val, s'.property, (hφ _).mp hs'⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_0_DenseProjection

section _merged_1_Dense
/-! # 同一内部模型中的稠密前缀见证

先把上层稠密集投影到前段，不相容分支补成全局稠密集。前段主条件在 N
中遇到此集合；初等性再把上层见证取回 N，拼接排除不相容分支。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.Internal
universe u
variable {M : SetTheory.Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

/-- 任意实际阶段链接把上层稠密集投影为前段的真实稠密集。 -/
theorem row_prj_dense_l {α B R e D V E r Z} (h : Row_stage_d M α B R e)
    (L : Cond_order_d M D V D) (k : Row_link_d I α B R D V)
    (hE : Dense_set_d M D V D E) (hr : M.mem r D) (hZ : Prj_set_d M B R D V E r Z) :
    Dense_set_d M B R B Z := by
  have self a (ha : M.mem a B) : M.IsRestrictionOf I a a α :=
    ⟨(h.rows a ha).graph, fun i s => ⟨fun hs => ⟨(h.rows a ha).domain i s hs, hs⟩, And.right⟩⟩
  refine ⟨fun a ha => ⟨hZ.1 a ha, ((hZ.2 a (hZ.1 a ha)).mp ha).1⟩, fun p hp hpz => ?_⟩
  classical
  by_cases hc : Cmp_d M D V D p r
  · obtain_dep ⟨v, hvp, hvr⟩ := hc
    obtain_dep ⟨s, hsv, hsE⟩ := hE.2 v hvp.1 hvp.2.1
    obtain_dep ⟨a, ha, has⟩ := k.restrict s hsv.1
    have hsp := L.trans s v p hsv.1 hvp.1 (k.mem p hp) hsv.2.2 hvp.2.2
    have hap := k.mono s p a p hsv.1 (k.mem p hp) has (self p hp) hsp
    have haz : a ≠ B := fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) B (he ▸ ha)
    refine ⟨a, ⟨ha, haz, hap⟩, (hZ.2 a ha).mpr ⟨haz, Or.inr ⟨s, hsv.1, hsE,
      L.trans s v r hsv.1 hvp.1 hr hsv.2.2 hvr, ?_⟩⟩⟩
    intro b hb hsb
    exact k.mono s b a b hsv.1 (k.mem b hb) has (self b hb) hsb
  · exact ⟨p, below_refl_l h.order hp hpz, (hZ.2 p hp).mpr ⟨hpz, Or.inl hc⟩⟩

/-- 决定分支上的任意旧条件，都能在同一个 N 中加强进入指定稠密集。 -/
theorem row_dense_prefix_l {ω χ H c J d N S α B R e D V E r a p q}
    (hω : M.IsOmega ω) (hχ : M.IsLimitOrdinal χ) (hH : H_d I χ H)
    (hJ : ∀ x y, M.PairMember I x y J ↔ M.mem x H ∧ M.mem y H ∧ M.mem x y)
    (hSub : Ssub_d I c d H J N S) (hElem : Selem_d I ω c d)
    (hB : M.mem B N) (hR : M.mem R N) (hD : M.mem D N) (hV : M.mem V N)
    (hE : M.mem E N) (hrN : M.mem r N) (h : Row_stage_d M α B R e)
    (L : Cond_order_d M D V D) (k : Row_link_d I α B R D V)
    (hd : Dense_set_d M D V D E) (hr : M.mem r D) (ha : M.mem a B) (har : M.IsRestrictionOf I a r α)
    (hm : Mstr_d M B R B N p) (hqp : Below_d M B R B q p) (hqa : Entry_d M q a R) :
    ∃ b s v, Below_d M B R B b q ∧ M.mem s N ∧ M.mem s D ∧ M.mem s E ∧ Entry_d M s r V ∧
      M.mem v B ∧ M.IsRestrictionOf I v s α ∧ Entry_d M b v R := by
  obtain_dep ⟨⟨Z, hZN, hZ⟩, chooseN⟩ := selem_prj_set_l hZF hω hχ hH hJ hSub hElem hB hR hD hV hE hrN
  have hdZ := row_prj_dense_l hZF h L k hd hr hZ
  obtain_dep ⟨u, huZ, huN, b, hbq, hbu⟩ := hm.2.2 Z hZN hdZ q hqp
  have huB := hZ.1 u huZ
  rcases ((hZ.2 u huB).mp huZ).2 with hn | hw
  · have hba := h.order.trans b q a hbq.1 hqp.1 ha hbq.2.2 hqa
    obtain_dep ⟨w, hw⟩ := row_splice_exists_l M hZF α b r
    obtain_dep ⟨hwD, hwr, hwb⟩ := k.splice r a b w hr har hbq.1 hba hw
    have hwu := L.trans w b u hwD (k.mem b hbq.1) (k.mem u huB) hwb ((k.order b u hbq.1 huB).mpr hbu)
    exact False.elim (hn ⟨w, ⟨hwD, (fun he => KP.mem_irrefl_d (ZF.modelsKP hZF) D (he ▸ hwD)), hwu⟩, hwr⟩)
  · obtain_dep ⟨s, hsN, hsD, hsE, hsr, hub⟩ := chooseN u huN hw
    obtain_dep ⟨v, hv, hvs⟩ := k.restrict s hsD
    exact_pack ⟨b, s, v, hbq, hsN, hsD, hsE, hsr, hv, hvs,
      h.order.trans b u v hbq.1 huB hv hbu (hub v hv (k.below s v hsD hvs))⟩

end YesMetaZFC.Model.Forcing.Internal
end _merged_1_Dense
