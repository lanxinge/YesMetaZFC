import YesMetaZFC.SetTheory.Descriptive.Topology.Continuous
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate

/-! # 任意内部坐标重编号诱导连续实数映射 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ omega_fn_bound_l (hZF : M.Models ZF) {ω E} (hω : M.IsOmega ω)
    (he : M.IsSetFunctionFromTo I E ω ω) : ∀ n, M.mem n ω →
      ∃ m, M.mem m ω ∧ ∀ i k, M.mem i n → M.PairMember I i k E → M.mem k m := by
  apply hω.induction
  · obtainₛ C, hC := ⟪n ∈ ω | ∃ m ∈ ω, ∀ i k, i ∈ n → ⟨i, k⟩[_] ∈ E → k ∈ m⟫ using I
    exact ⟨C, hC⟩
  · intro z hz
    obtain_dep ⟨m, _, hm⟩ := hω.1.1
    exact ⟨m, hm, fun i _ hi _ => (hz i hi).elim⟩
  · rintro n hn ⟨m, hm, bound⟩ l hl
    obtain_dep ⟨a, ha, hna⟩ := he.2.2 n hn
    have upper : ∃ u, M.mem u ω ∧ M.MemberSubset m u ∧ M.mem a u := by
      rcases (hω.isOrdinal (ZF.modelsKP hZF)).compare_eq_l hZF.1 ha hm with e | e | e
      · obtain_dep ⟨u, hu, huω⟩ := hω.1.2 m hm
        exact ⟨u, huω, fun i hi => (hu i).mpr (Or.inl hi), e.symm ▸ hu.predecessor_mem⟩
      · exact ⟨m, hm, fun _ => id, e⟩
      · obtain_dep ⟨u, hu, huω⟩ := hω.1.2 a ha
        exact ⟨u, huω, fun i hi => (hu i).mpr (Or.inl (((hω.isOrdinal (ZF.modelsKP hZF)).mem ha).transitive m e i hi)), hu.predecessor_mem⟩
    obtain_dep ⟨u, hu, hmu, hau⟩ := upper
    exact ⟨u, hu, fun i k hi hik => ((hl i).mp hi).elim (fun hi => hmu k (bound i k hi hik))
      (fun e => (he.1.2 n a k hna (hZF.1.eq_of_same_members i n e ▸ hik)) ▸ hau)⟩

set_predicate Re_d / re_m (E x y) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(y) ∧ (∀ i v, Formula.satisfies_orderedPairMem_iff(i, v, y) ↔ (∃ j,
    Formula.satisfies_orderedPairMem_iff(i, j, E) ∧ Formula.satisfies_orderedPairMem_iff(j, v, x)))⟫

theoremₛ re_unique_l (hE : Extensional M) {E x y z} (h : Re_d I E x y) (k : Re_d I E x z) : y = z :=
  h.1.eq_of_pairMember_iff hE k.1 (fun i v => (h.2 i v).trans (k.2 i v).symm)

theoremₛ re_exists_l (hZF) {ω E x} (he)
    (hx : M.IsSetFunctionFromTo I x ω ω) : ∃ y, M.IsSetFunctionFromTo I y ω ω ∧ Re_d I E x y := by
  obtainₛ y, hy, ey := ⟪x ∘ E⟫ via he, hx
  exact ⟨y, hy, hy.1.1, fun i v => (ey i v).trans
    ⟨And.right, fun ⟨j, hij, hjv⟩ => ⟨he.input_mem_of_pairMember hij, j, hij, hjv⟩⟩⟩

set_predicate Rg_d / rg_m (B E f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, B, B) ∧ (∀ x y, Formula.satisfies_orderedPairMem_iff(x, y, f)
    ↔ x ∈ B ∧ Re_d(E, x, y))⟫

theoremₛ rg_unique_l (hE) {B E f g} (h : Rg_d I B E f) (k : Rg_d I B E g) : f = g :=
  h.1.1.1.eq_of_pairMember_iff hE k.1.1.1 (fun x y => (h.2 x y).trans (k.2 x y).symm)

theoremₛ rg_exists_l (hZF) {ω B E} (hB : Baire_d I ω B)
    (he) : ∃ f, Rg_d I B E f := by
  obtainₛ f, hf, ef := ⟪x ∈ B ↦ y ∈ B | Re_d(E, x, y)⟫ using I
  case total => exact fun x hx => (re_exists_l I hZF he ((hB.2 x).mp hx)).imp fun y h => h.2
  case unique => exact fun _ _ _ _ h k => re_unique_l I hZF.1 h k
  case bound =>
    intro x y hx hy
    obtain_dep ⟨z, hz, hz'⟩ := re_exists_l I hZF he ((hB.2 x).mp hx)
    exact re_unique_l I hZF.1 hz' hy ▸ (hB.2 z).mpr hz
  exact ⟨f, hf, ef⟩

theoremₛ rg_cont_l (hZF) {ω A B E f} (hB)
    (hA : Fseq_space_d I ω ω A) (he) (hf : Rg_d I B E f) : Cont_d I A B f := by
  refine ⟨hf.1, fun x y s hxy hs hsy => ?_⟩
  have hx := (hB.2 x).mp (hf.1.input_mem_of_pairMember hxy)
  obtain_dep ⟨n, hn, hsf⟩ := (hA s).mp hs
  obtain_dep ⟨m, hm, bound⟩ := omega_fn_bound_l I hZF hB.1 he n hn
  obtain_dep ⟨t, ht, hr, _⟩ := ds_prefix_l I hZF hB.1 hx hm
  refine ⟨t, (hA t).mpr ⟨m, hm, ht⟩, (ds_restrict_iff_l I ht hx.1).mp hr, fun x' y' hxy' htx' p hp => ?_⟩
  obtain_dep ⟨i, v, hi⟩ := hsf.1.1 p hp
  obtain_dep ⟨j, hij, hjv⟩ := (((hf.2 x y).mp hxy).2.2 i v).mp ⟨p, hi, hsy p hp⟩
  have hj := bound i j (hsf.input_mem_of_pairMember ⟨p, hi, hp⟩) hij
  obtain_dep ⟨q, hq, hqt⟩ := (hr.2 j v).mpr ⟨hj, hjv⟩
  obtain_dep ⟨r, hr', hry⟩ := (((hf.2 x' y').mp hxy').2.2 i v).mpr ⟨j, hij, q, hq, htx' q hqt⟩
  exact (I.unique hi hr').symm ▸ hry

end YesMetaZFC.SetTheory.Descriptive

/-! ## 一个内部实数编码可数列实数

第 i 行的第 j 项读取自然数配对 J(i,j) 处的值。逐坐标实数配对与取行交换。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Row_d / row_m (J i w x) in M using I :=
  ⟪Formula.satisfies_isRelation_iff(x) ∧ (∀ j v, Formula.satisfies_orderedPairMem_iff(j, v, x) ↔ (∃ k,
    np_sat_l(J, i, j, k) ∧ Formula.satisfies_orderedPairMem_iff(k, v, w)))⟫

theoremₛ row_unique_l (hE : Extensional M) {J i w x y} (h : Row_d I J i w x) (k : Row_d I J i w y) : x = y :=
  h.1.eq_of_pairMember_iff hE k.1 (fun j v => (h.2 j v).trans (k.2 j v).symm)

theoremₛ row_index_l (hZF : M.Models ZF) {ω J i} (hJ : Npair_d I ω J) (hi : M.mem i ω) :
    ∃ E, M.IsSetFunctionFromTo I E ω ω ∧ ∀ j k, M.PairMember I j k E ↔ Np_d I J i j k := by
  obtainₛ E, he, eqn := ⟪j ∈ ω ↦ k ∈ ω | Np_d(J, i, j, k)⟫ using I
  case total => exact fun j hj => (np_total_l I hJ hi hj).imp fun k h => h.2
  case unique => exact fun _ _ _ _ h k => np_unique_l I hJ h k
  case bound => exact fun _ _ _ h => (np_type_l I hJ h).2.2
  exact ⟨E, he, fun j k => (eqn j k).trans
    ⟨And.right, fun h => ⟨(np_type_l I hJ h).2.1, h⟩⟩⟩

theoremₛ row_exists_l (hZF) {ω J i w} (hJ hi)
    (hw : M.IsSetFunctionFromTo I w ω ω) : ∃ x, M.IsSetFunctionFromTo I x ω ω ∧ Row_d I J i w x := by
  obtain_dep ⟨E, he, eqn⟩ := row_index_l I hZF hJ hi
  obtain_dep ⟨x, hx, hr⟩ := re_exists_l I hZF he hw
  exact ⟨x, hx, hr.1, fun j v => (hr.2 j v).trans (exists_congr fun k => and_congr_left fun _ => eqn j k)⟩

set_predicate Rmap_d / rmap_m (B J i f) in M using I :=
  ⟪Formula.satisfies_isFunctionFromTo_iff(f, B, B) ∧ (∀ w x, Formula.satisfies_orderedPairMem_iff(w, x, f)
    ↔ w ∈ B ∧ Row_d(J, i, w, x))⟫

theoremₛ rmap_unique_l (hE) {B J i f g} (h : Rmap_d I B J i f) (k : Rmap_d I B J i g) : f = g :=
  h.1.1.1.eq_of_pairMember_iff hE k.1.1.1 (fun x y => (h.2 x y).trans (k.2 x y).symm)

theoremₛ rmap_exists_l (hZF) {ω A B J i} (hB : Baire_d I ω B)
    (hA : Fseq_space_d I ω ω A) (hJ hi) :
    ∃ f, Rmap_d I B J i f ∧ Cont_d I A B f := by
  obtain_dep ⟨E, he, eqn⟩ := row_index_l I hZF hJ hi
  obtain_dep ⟨f, hf⟩ := rg_exists_l I hZF hB he
  have eqv w x : Re_d I E w x ↔ Row_d I J i w x := and_congr_right fun _ =>
    forall_congr' fun j => forall_congr' fun v => iff_congr Iff.rfl (exists_congr fun k => and_congr_left fun _ => eqn j k)
  exact ⟨f, ⟨hf.1, fun w x => (hf.2 w x).trans (and_congr_right fun _ => eqv w x)⟩, by balance [rg_cont_l]⟩

/-- 取行与逐坐标配对交换，量词运算因此不需要额外的实数重括号。 -/
theoremₛ row_pair_l {ω J i w v p x y z} (hJ)
    (hx : Row_d I J i w x) (hy : Row_d I J i v y) (hp : Rp_d I J w v p)
    (hz : Rp_d I J x y z) : Row_d I J i p z := by
  refine ⟨hz.1, fun j a => ⟨?_, ?_⟩⟩
  · intro h
    obtain_dep ⟨b, c, hb, hc, hbc⟩ := (hz.2 j a).mp h
    obtain_dep ⟨k, hk, hkb⟩ := (hx.2 j b).mp hb
    obtain_dep ⟨l, hl, hlc⟩ := (hy.2 j c).mp hc
    exact ⟨k, hk, (hp.2 k a).mpr ⟨b, c, hkb, np_unique_l I hJ hl hk ▸ hlc, hbc⟩⟩
  · rintro ⟨k, hk, hka⟩
    obtain_dep ⟨b, c, hb, hc, hbc⟩ := (hp.2 k a).mp hka
    exact (hz.2 j a).mpr ⟨b, c, (hx.2 j b).mpr ⟨k, hk, hb⟩, (hy.2 j c).mpr ⟨k, hk, hc⟩, hbc⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 实数行列的内部编码与常行对角映射 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theoremₛ array_encode_l (hZF : M.Models ZF) {ω B J D H} (hB : Baire_d I ω B) (hJ : Npair_d I ω J)
    (hD : M.MemberSubset D ω) (hH : M.IsSetFunctionFromTo I H D B) :
    ∃ w, M.mem w B ∧ ∀ i x, M.PairMember I i x H → Row_d I J i w x := by
  classical
  obtain_dep ⟨z, _, hz⟩ := hB.1.1.1
  obtainₛ w, hw, ew := ⟪k ∈ ω ↦ v ∈ ω |
    ∃ i j, Np_d(J, i, j, k) ∧ ((∃ x, ⟨i, x⟩[_] ∈ H ∧ ⟨j, v⟩[_] ∈ x) ∨ (i ∉ D ∧ v = z))⟫ using I
  case total =>
    intro k hk
    obtain_dep ⟨i, j, _, hj, hij⟩ := np_surj_l I hJ hk
    by_cases hi : M.mem i D
    · obtain_dep ⟨x, hx, hix⟩ := hH.2.2 i hi
      obtain_dep ⟨v, _, hjv⟩ := ((hB.2 x).mp hx).2.2 j hj
      exact ⟨v, ⟨i, j, hij, Or.inl ⟨x, hix, hjv⟩⟩⟩
    · exact ⟨z, ⟨i, j, hij, Or.inr ⟨hi, rfl⟩⟩⟩
  case unique =>
    intro k _ v u hv hu
    obtain_dep ⟨i, j, hij, hv⟩ := hv
    obtain_dep ⟨i', j', hij', hu⟩ := hu
    obtain_dep ⟨ei, ej⟩ := np_injective_l I hJ hij' hij
    subst i' j'
    rcases hv with ⟨x, hx, hjv⟩ | ⟨hi, rfl⟩ <;> rcases hu with ⟨y, hy, hju⟩ | ⟨hi', rfl⟩
    · exact ((hB.2 x).mp (hH.output_mem_of_pairMember hx)).1.2 j v u hjv (hH.1.2 i y x hy hx ▸ hju)
    · exact (hi' (hH.input_mem_of_pairMember hx)).elim
    · exact (hi (hH.input_mem_of_pairMember hy)).elim
    · rfl
  case bound =>
    intro k v _ hv
    obtain_dep ⟨i, j, _, hv⟩ := hv
    exact hv.elim (fun ⟨x, hx, hjv⟩ => ((hB.2 x).mp (hH.output_mem_of_pairMember hx)).output_mem_of_pairMember hjv)
      (fun h => h.2.symm ▸ hz)
  refine ⟨w, (hB.2 w).mpr hw, fun i x hix => ⟨((hB.2 x).mp (hH.output_mem_of_pairMember hix)).1.1, fun j v => ⟨?_, ?_⟩⟩⟩
  · intro hjv
    obtain_dep ⟨k, hk, hik⟩ := np_total_l I hJ (hD i (hH.input_mem_of_pairMember hix))
      (((hB.2 x).mp (hH.output_mem_of_pairMember hix)).input_mem_of_pairMember hjv)
    exact ⟨k, hik, (ew k v).mpr ⟨hk, ⟨i, j, hik, Or.inl ⟨x, hix, hjv⟩⟩⟩⟩
  · rintro ⟨k, hik, hkv⟩
    obtain_dep ⟨i', j', hij', hv⟩ := ((ew k v).mp hkv).2
    obtain_dep ⟨ei, ej⟩ := np_injective_l I hJ hij' hik
    subst i' j'
    exact hv.elim (fun ⟨y, hiy, hjv⟩ => hH.1.2 i y x hiy hix ▸ hjv)
      (fun h => (h.1 (hH.input_mem_of_pairMember hix)).elim)

/-- 常行对角 x↦(x,x,…) 是实际连续函数，无需选择公理。 -/
theoremₛ array_diag_l (hZF) {ω A B J} (hB)
    (hA : Fseq_space_d I ω ω A) (hJ) : ∃ f, Cont_d I A B f ∧
      ∀ x w, M.PairMember I x w f → ∀ i, M.mem i ω → Row_d I J i w x := by
  obtainₛ E, he, ee := ⟪k ∈ ω ↦ j ∈ ω | ∃ i, Np_d(J, i, j, k)⟫ using I
  case total => exact fun k hk => (np_surj_l I hJ hk).elim fun i h => h.elim fun j h => ⟨j, ⟨i, h.2.2⟩⟩
  case unique => exact fun _ _ _ _ h k => h.elim fun _ h => k.elim fun _ k => (np_injective_l I hJ h k).2
  case bound => exact fun _ _ _ h => h.elim fun _ h => (np_type_l I hJ h).2.1
  obtain_dep ⟨f, hf⟩ := rg_exists_l I hZF hB he
  refine ⟨f, by balance [rg_cont_l] , fun x w hxw i hi => ?_⟩
  have hx := (hB.2 x).mp (hf.1.input_mem_of_pairMember hxw)
  have hr := ((hf.2 x w).mp hxw).2
  refine ⟨hx.1.1, fun j v => ⟨?_, ?_⟩⟩
  · intro hjv
    obtain_dep ⟨k, hk, hik⟩ := np_total_l I hJ hi (hx.input_mem_of_pairMember hjv)
    exact ⟨k, hik, (hr.2 k v).mpr ⟨j, (ee k j).mpr ⟨hk, ⟨i, hik⟩⟩, hjv⟩⟩
  · rintro ⟨k, hik, hkv⟩
    obtain_dep ⟨j', hkj, hjv⟩ := (hr.2 k v).mp hkv
    obtain_dep ⟨i', hij'⟩ := ((ee k j').mp hkj).2
    exact (np_injective_l I hJ hij' hik).2 ▸ hjv

theoremₛ row_mem_l (hZF) {ω B J i w x} (hB hJ)
    (hi : M.mem i ω) (hw : M.mem w B) (h : Row_d I J i w x) : M.mem x B := by
  obtain_dep ⟨y, hy, hr⟩ := row_exists_l I hZF hJ hi ((hB.2 w).mp hw)
  exact row_unique_l I hZF.1 hr h ▸ (hB.2 y).mpr hy

theoremₛ row_surj_l (hZF) {ω B J x} (hB hJ)
    (hx : M.mem x B) : ∃ w, M.mem w B ∧ ∀ i, M.mem i ω → Row_d I J i w x := by
  obtainₛ H, hH, eh := ⟪ω ↦ x⟫ using I via hx
  obtain_dep ⟨w, hw, hr⟩ := array_encode_l I hZF hB hJ (fun _ => id) hH
  exact ⟨w, hw, fun i hi => hr i x ((eh i x).mpr ⟨hi, rfl⟩)⟩

end YesMetaZFC.SetTheory.Descriptive

/-! ## 仅对内部实数使用的可数选择

可数交的见证交换只需要 AC_ω(B)，并不要求模型满足整个选择公理。
下方从已有 ZFC 集合关系单值化给出实际实例，所有输出仍是模型内函数图。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 仅在当前指标集上选择实数；有限指标实例由 ZF 直接构造。 -/
set_predicate Cc_d / cc_m (D B) in M using I :=
  ⟪∀ R, (∀ i ∈ D, ∃ x ∈ B, Formula.satisfies_orderedPairMem_iff(i, x, R)) → (∃ F,
    Formula.satisfies_isFunctionFromTo_iff(F, D, B) ∧ (∀ i x, Formula.satisfies_orderedPairMem_iff(i, x, F)
    → Formula.satisfies_orderedPairMem_iff(i, x, R)))⟫
set_predicate Fcc_d / fcc_m (B H) in M using I :=
  ⟪∀ D, Formula.satisfies_isDomain_iff(D, H) → Cc_d(D, B)⟫

set_predicate Rcc_d / rcc_m (ω B) in M using I :=
  ⟪∀ D R, D ⊆ ω → (∀ i ∈ D, ∃ x ∈ B, Formula.satisfies_orderedPairMem_iff(i, x, R)) →
    ∃ F, Formula.satisfies_isFunctionFromTo_iff(F, D, B) ∧
      (∀ i x, Formula.satisfies_orderedPairMem_iff(i, x, F) → Formula.satisfies_orderedPairMem_iff(i, x, R))⟫

theoremₛ rcc_zfc_l (hZFC : M.Models ZFC) (ω B : M.Domain) : Rcc_d I ω B :=
  fun _ _ _ ht => ZFC.uniformize_l I hZFC ht

theoremₛ cc_schema_l (hZF : M.Models ZF) {B D} (h : Cc_d I D B)
    {d} (φ : BinarySchema d) (ρ : Env M d)
    (ht : ∀ i, M.mem i D → ∃ x, M.mem x B ∧ φ.denote ρ i x) :
    ∃ F, M.IsSetFunctionFromTo I F D B ∧ ∀ i x, M.PairMember I i x F → φ.denote ρ i x := by
  obtainₛ W, hW := ⟪D ∪ B⟫
  obtain_dep ⟨R, _, hr⟩ := ZF.exists_setRelationOn_of_denote hZF I φ ρ W
  obtain_dep ⟨F, hf, he⟩ := h R (fun i hi => (ht i hi).elim fun x hx =>
    ⟨x, hx.1, (hr i x).mpr ⟨(hW i).mpr (Or.inl hi), (hW x).mpr (Or.inr hx.1), hx.2⟩⟩)
  exact ⟨F, hf, fun i x hx => ((hr i x).mp (he i x hx)).2.2⟩

theoremₛ fcc_real_l {ω B H} (h : Rcc_d I ω B) (hH : ∀ i p, M.PairMember I i p H → M.mem i ω) : Fcc_d I B H :=
  fun D hd R ht => h D R (fun i hi => ((hd i).mp hi).elim fun p hp => hH i p hp) ht

end YesMetaZFC.SetTheory.Descriptive
