import YesMetaZFC.SetTheory.FlatPairing.Tag
import YesMetaZFC.SetTheory.Notation.Predicate
import YesMetaZFC.SetTheory.CumulativeFunction

section _merged_0_Pair
/-! # 原平坦有序对约定的实际解释

有序对是左集合成员的左标签像与右集合成员的右标签像之并。
两类标签的不交性及单射性恢复两个坐标；由此直接实现原约定的解释实例。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

noncomputable def Fp_pair_d (ω x y p : M.Domain) : Prop := ∀ z,
  M.mem z p ↔ (∃ a, M.mem a x ∧ Fp_tag_d false ω a z) ∨ ∃ b, M.mem b y ∧ Fp_tag_d true ω b z

set_predicate fp_pair0_native_d / fp_pair0_m (ω x y p) in M satisfies fp_pair0_native_sat_l :=
  ⟪(∀ x4 ∈ p, (∃ x5 ∈ x, fp_tag_shape_l[false] (ω, x5, x4)) ∨ ∃ x6 ∈ y, fp_tag_shape_l[true] (ω, x6, x4)) ∧
    (∀ x7 ∈ x,  ∃ x8 ∈ p, fp_tag_shape_l[false] (ω, x7, x8)) ∧ ∀ x9 ∈ y, 
    ∃ x10 ∈ p, fp_tag_shape_l[true] (ω, x9, x10)⟫


theorem fp_pair0_delta_l {d} (ω x y p : Term d) : Formula.IsDelta0 (fp_pair0_m ω x y p) :=
  .conj (.forallMem _ (.disj (.existsMem _ (fp_tag0_delta_l ..)) (.existsMem _ (fp_tag0_delta_l ..))))
    (.conj (.forallMem _ (.existsMem _ (fp_tag0_delta_l ..))) (.forallMem _ (.existsMem _ (fp_tag0_delta_l ..))))

theorem fp_pair_sat_l (hE : Extensional M) {d} (ρ : Env M d) (ω x y p : Term d) :
    Formula.satisfies ρ (FlatPairing.codeOver p x y ω) ↔ Fp_pair_d (ω.eval ρ) (x.eval ρ) (y.eval ρ) (p.eval ρ) := by
  have left {k} (η : Env M k) (W a z : Term k) := fp_tag_sat_l hE η false W a z
  have right {k} (η : Env M k) (W a z : Term k) := fp_tag_sat_l hE η true W a z
  simp only [Bool.false_eq_true, ↓reduceIte] at left right
  simp only [FlatPairing.codeOver, Fp_pair_d, Formula.satisfies_forall_iff, Formula.satisfies_iff_iff,
    Formula.satisfies_mem_iff, Formula.satisfies_disj_iff, Formula.satisfies_existsMem_iff, left, right,
    Definitional.Term.eval_weaken, Definitional.Term.eval_newest]
  rfl

theorem Fp_pair_d.unique_l (hE : Extensional M) {ω x y p q : M.Domain}
    (h : Fp_pair_d ω x y p) (k : Fp_pair_d ω x y q) : p = q :=
  hE.eq_of_same_members p q (fun z => (h z).trans (k z).symm)

theorem fp_pair_exists_l (hKP : M.Models KP) {ω : M.Domain} (hω : M.IsInductive ω) (x y : M.Domain) :
    ∃ p, Fp_pair_d ω x y p := by
  have image (b : Bool) (X : M.Domain) : ∃ Y, ∀ z, M.mem z Y ↔ ∃ a, M.mem a X ∧ Fp_tag_d b ω a z := by
    let φ : Delta0BinarySchema 1 := { code := closedₛ fp_tag0_m b (.bound 2) (.bound 1) .newest, delta0 := deltaₛ fp_tag0_delta_l .. }
    let ρ : Env M 1 := ⟨fun _ => ω, fun _ => ω⟩
    have sat a z : φ.toBinarySchema.denote ρ a z ↔ Fp_tag_d b ω a z := readₛ fp_tag0_sat_l hKP.1 _ _ _ _ _ hω
    obtain_dep ⟨Y, spec⟩ := KP.d0_image_l hKP φ ρ X
      (fun a _ => (fp_tag_exists_l hKP hω b a).imp fun z hz => (sat a z).mpr hz)
      (fun _ _ z w hz hw => ((sat _ z).mp hz).unique_l hKP.1 ((sat _ w).mp hw))
    exact ⟨Y, fun z => (spec z).trans (exists_congr fun a => and_congr_right fun _ => sat a z)⟩
  obtain_dep ⟨X, hx⟩ := image false x
  obtain_dep ⟨Y, hy⟩ := image true y
  obtain_dep ⟨p, hp⟩ := KP.exists_unionOfTwo hKP X Y
  exact ⟨p, fun z => (hp z).trans (or_congr (hx z) (hy z))⟩

theorem fp_pair0_sat_l (hKP : M.Models KP) {d} (ρ : Env M d) (ω x y p : Term d)
    (hω : M.IsInductive (ω.eval ρ)) :
    Formula.satisfies ρ (fp_pair0_m ω x y p) ↔ Fp_pair_d (ω.eval ρ) (x.eval ρ) (y.eval ρ) (p.eval ρ) := by
  have read (a z : M.Domain) (b : Bool) (t u : Term (d+2)) :=
    fp_tag0_sat_l hKP.1 ((ρ.push a).push z) b ω.weaken.weaken t u
      (by simpa only [Definitional.Term.eval_weaken] using hω)
  simp only [fp_pair0_m, Formula.satisfies_conj_iff, Formula.satisfies_forallMem_iff, Formula.satisfies_disj_iff,
    Formula.satisfies_existsMem_iff, read, Definitional.Term.eval_weaken]
  constructor
  · rintro ⟨bound, left, right⟩ z
    refine ⟨bound z, ?_⟩
    rintro (⟨a, ha, tag⟩ | ⟨b, hb, tag⟩)
    · obtain_dep ⟨z', hz', tag'⟩ := left a ha
      exact tag'.unique_l hKP.1 tag ▸ hz'
    · obtain_dep ⟨z', hz', tag'⟩ := right b hb
      exact tag'.unique_l hKP.1 tag ▸ hz'
  · intro pair
    refine ⟨fun z => (pair z).mp, fun a ha => ?_, fun b hb => ?_⟩
    · obtain_dep ⟨z, tag⟩ := fp_tag_exists_l hKP hω false a
      exact ⟨z, (pair z).mpr (Or.inl ⟨a, ha, tag⟩), tag⟩
    · obtain_dep ⟨z, tag⟩ := fp_tag_exists_l hKP hω true b
      exact ⟨z, (pair z).mpr (Or.inr ⟨b, hb, tag⟩), tag⟩

theorem Fp_pair_d.injective_l (hKP : M.Models KP) {ω x y u v p : M.Domain}
    (hω : M.IsInductive ω) (ordinals : ∀ n, M.mem n ω → M.IsOrdinal n)
    (h : Fp_pair_d ω x y p) (k : Fp_pair_d ω u v p) : x = u ∧ y = v := by
  have recover (b : Bool) (a z : M.Domain) (tag : Fp_tag_d b ω a z)
      {x y : M.Domain} (pair : Fp_pair_d ω x y p) (hz : M.mem z p) : M.mem a (if b then y else x) := by
    rcases (pair z).mp hz with ⟨r, hr, ht⟩ | ⟨r, hr, ht⟩
    · obtain ⟨rfl, rfl⟩ := tag.injective_l hKP.1 hω ordinals ht
      exact hr
    · obtain ⟨rfl, rfl⟩ := tag.injective_l hKP.1 hω ordinals ht
      exact hr
  have sub (b : Bool) {x y u v : M.Domain} (pair : Fp_pair_d ω x y p) (pair' : Fp_pair_d ω u v p) :
      M.MemberSubset (if b then y else x) (if b then v else u) := by
    intro a ha
    obtain_dep ⟨z, tag⟩ := fp_tag_exists_l hKP hω b a
    apply recover b a z tag pair'
    apply (pair z).mpr
    cases b
    · exact Or.inl ⟨a, ha, tag⟩
    · exact Or.inr ⟨a, ha, tag⟩
  exact ⟨hKP.1.eq_of_same_members x u (fun a => ⟨sub false h k a, sub false k h a⟩),
    hKP.1.eq_of_same_members y v (fun a => ⟨sub true h k a, sub true k h a⟩)⟩

noncomputable def Fp_d (p x y : M.Domain) : Prop := ∃ ω, M.IsOmega ω ∧ Fp_pair_d ω x y p

theorem fp_fixed_l (hE : Extensional M) {ω p x y : M.Domain} (hω : M.IsOmega ω) :
    Fp_d p x y ↔ Fp_pair_d ω x y p := by
  refine ⟨?_, fun h => ⟨ω, hω, h⟩⟩
  rintro ⟨Ω, hΩ, h⟩
  have eq := hE.eq_of_same_members Ω ω (fun z => ⟨hΩ.2 ω hω.1 z, hω.2 Ω hΩ.1 z⟩)
  exact eq ▸ h

theorem fp_code_sat_l (hE : Extensional M) {d} (ρ : Env M d) (p x y : Term d) :
    Formula.satisfies ρ (FlatPairing.code p x y) ↔ Fp_d (p.eval ρ) (x.eval ρ) (y.eval ρ) := by
  simp only [FlatPairing.code, Fp_d, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
    Formula.satisfies_isOmega_iff, fp_pair_sat_l hE, Definitional.Term.eval_weaken, Definitional.Term.eval_newest]

/-- 原默认配对约定的实际实例；ω 只在存在命题内取见证。 -/
noncomputable def fp_interpretation_l (hM : M.Models KPi) : FlatPairing.convention.Interpretation M where
  Codes := Fp_d
  realizes := fp_code_sat_l (KPi.models_iff_l.mp hM).1.1
  total x y := by
    obtain_dep ⟨ω, hω, _⟩ := KPi.exists_omega_l hM
    obtain_dep ⟨p, hp⟩ := fp_pair_exists_l (KPi.models_iff_l.mp hM).1 hω.1 x y
    exact ⟨p, ω, hω, hp⟩
  unique := by
    rintro p q x y ⟨ω, hω, hp⟩ ⟨Ω, hΩ, hq⟩
    have eq := (KPi.models_iff_l.mp hM).1.1.eq_of_same_members Ω ω
      (fun z => ⟨hΩ.2 ω hω.1 z, hω.2 Ω hΩ.1 z⟩)
    subst Ω
    exact hp.unique_l (KPi.models_iff_l.mp hM).1.1 hq
  injective := by
    rintro p x y u v ⟨ω, hω, hp⟩ ⟨Ω, hΩ, hq⟩
    have eq := (KPi.models_iff_l.mp hM).1.1.eq_of_same_members Ω ω
      (fun z => ⟨hΩ.2 ω hω.1 z, hω.2 Ω hΩ.1 z⟩)
    subst Ω
    have hn := ((omega0_iff_l hM hω).mpr rfl).2
    exact hp.injective_l (KPi.models_iff_l.mp hM).1 hω.1 (fun n h => KPi.n0_ordinal_l hM (hn n h)) hq

end YesMetaZFC.SetTheory
end _merged_0_Pair

section _merged_1_Rank
/-! # 平坦配对不越出任何无限秩层

标签至多把有限层提高一次；ω 以上的层保持不变。对一对输入先取得共同的
较早秩界，再分别处理有限界与无限界，得到所有 ν≥ω 上的配对闭包。
后继秩层同样适用，不添加极限性或正则性假设。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M) (hZF : M.Models ZF)
include hZF

private theorem fp_omega_le_l {ω α : M.Domain} (hω : M.IsOmega ω) (hα : M.IsOrdinal α)
    (hn : ¬ M.mem α ω) : M.MemberSubset ω α := by
  rcases Structure.IsOrdinal.trichotomy hZF.1 (hω.isOrdinal (ZF.modelsKP hZF)) hα
      (KP.difference_exists_d (ZF.modelsKP hZF)) (KP.intersection_exists_d (ZF.modelsKP hZF) ω α) with eq | lt | gt
  · exact fun x hx => (eq x).mp hx
  · exact hα.transitive ω lt
  · exact (hn gt).elim

/-- 输入属于 Vν 时，标签的每个成员仍属于 Vν。 -/
theorem Fp_tag_d.subset_rank_l {b : Bool} {ω ν V x y : M.Domain} (hω : M.IsOmega ω)
    (hV : V_d I ν V) (hx : M.mem x V) (h : Fp_tag_d b ω x y) : M.MemberSubset y V := by
  obtain_dep ⟨α, W, hα, hW, bound⟩ := (ZF.v_unfold_l I hZF hV x).mp hx
  intro z hz
  rcases (h z).mp hz with ⟨_, empty⟩ | ⟨a, ha, shift⟩
  · exact (ZF.v_unfold_l I hZF hV z).mpr ⟨α, W, hα, hW, fun t ht => (empty t ht).elim⟩
  · rcases shift with ⟨haω, succ⟩ | ⟨_, rfl⟩
    · have oa := hω.members_areOrdinals (ZF.modelsKP hZF) a haω
      have haα := ZF.v_ordinal_height_l hZF hW oa (bound a ha)
      have sub : M.MemberSubset z α := fun t ht => ((succ t).mp ht).elim
        ((v_ordinal_l I hW).transitive a haα t) (fun eq => (hZF.1.eq_of_same_members t a eq).symm ▸ haα)
      have hzν := ordinal_down_l (ZF.modelsKP hZF) (KP.successor_isOrdinal (ZF.modelsKP hZF) oa succ)
        (v_ordinal_l I hV) sub hα
      exact ZF.v_ordinal_mem_l I hZF hV hzν
    · exact ZF.v_mono_l I hZF hW hV ((v_ordinal_l I hV).transitive α hα) _ (bound _ ha)

/-- 任意无限秩层都对两类标签封闭，包括 Vω 和后继秩层。 -/
theorem Fp_tag_d.rank_mem_l {b : Bool} {ω ν V x y : M.Domain} (hω : M.IsOmega ω)
    (hV : V_d I ν V) (hων : M.MemberSubset ω ν) (hx : M.mem x V) (h : Fp_tag_d b ω x y) : M.mem y V := by
  classical
  obtain_dep ⟨α, W, hα, hW, bound⟩ := (ZF.v_unfold_l I hZF hV x).mp hx
  by_cases finite : M.mem α ω
  · obtain_dep ⟨β, succ, hβω⟩ := hω.1.2 α finite
    obtain_dep ⟨T, hT⟩ := ZF.v_exists_l I hZF (hω.members_areOrdinals (ZF.modelsKP hZF) β hβω)
    have hxT := (ZF.v_unfold_l I hZF hT x).mpr ⟨α, W, succ.predecessor_mem, hW, bound⟩
    exact (ZF.v_unfold_l I hZF hV y).mpr ⟨β, T, hων β hβω, hT, h.subset_rank_l I hZF hω hT hxT⟩
  · have hωα := fp_omega_le_l hZF hω (v_ordinal_l I hW) finite
    apply (ZF.v_unfold_l I hZF hV y).mpr
    refine ⟨α, W, hα, hW, fun z hz => ?_⟩
    rcases (h z).mp hz with ⟨_, empty⟩ | ⟨a, ha, shift⟩
    · obtain_dep ⟨e, he, heω⟩ := hω.1.1
      have hzω := hZF.1.eq_of_same_members e z (fun t => iff_of_false (he t) (empty t)) ▸ heω
      exact ZF.v_ordinal_mem_l I hZF hW (hωα z hzω)
    · have natural := shift.natural_l hZF.1 hω.1
      rcases shift with ⟨haω, _⟩ | ⟨_, rfl⟩
      · exact ZF.v_ordinal_mem_l I hZF hW (hωα z (natural.mpr haω))
      · exact bound _ ha

/-- ν≥ω 时，平坦有序对保持 Vν；两个坐标可以有任意高的相对秩。 -/
theorem Fp_pair_d.rank_mem_l {ω ν V x y p : M.Domain} (hω : M.IsOmega ω)
    (hV : V_d I ν V) (hων : M.MemberSubset ω ν) (hx : M.mem x V) (hy : M.mem y V)
    (h : Fp_pair_d ω x y p) : M.mem p V := by
  classical
  obtain_dep ⟨R, hR, hxR, hyR⟩ := v_joint_bound_l I hV hx hy
  obtain_dep ⟨α, W, hα, hW, bound⟩ := (ZF.v_unfold_l I hZF hV R).mp hR
  have tags : ∃ β T, M.mem β ν ∧ V_d I β T ∧
      ∀ b a z, M.mem a W → Fp_tag_d b ω a z → M.mem z T := by
    by_cases finite : M.mem α ω
    · obtain_dep ⟨β, succ, hβω⟩ := hω.1.2 α finite
      obtain_dep ⟨T, hT⟩ := ZF.v_exists_l I hZF (hω.members_areOrdinals (ZF.modelsKP hZF) β hβω)
      exact ⟨β, T, hων β hβω, hT, fun _ _ z ha tag => (ZF.v_unfold_l I hZF hT z).mpr
        ⟨α, W, succ.predecessor_mem, hW, tag.subset_rank_l I hZF hω hW ha⟩⟩
    · exact ⟨α, W, hα, hW, fun _ _ _ ha tag =>
        tag.rank_mem_l I hZF hω hW (fp_omega_le_l hZF hω (v_ordinal_l I hW) finite) ha⟩
  obtain_dep ⟨β, T, hβ, hT, tags⟩ := tags
  apply (ZF.v_unfold_l I hZF hV p).mpr
  refine ⟨β, T, hβ, hT, fun z hz => ?_⟩
  rcases (h z).mp hz with ⟨a, ha, tag⟩ | ⟨a, ha, tag⟩
  · exact tags false a z (bound a (hxR a ha)) tag
  · exact tags true a z (bound a (hyR a ha)) tag

/-- 在同一个秩层内自动构造原平坦约定的编码，不从存在性选择全局数据。 -/
theorem fp_rank_pair_l {ω ν V x y : M.Domain} (hω : M.IsOmega ω)
    (hV : V_d I ν V) (hων : M.MemberSubset ω ν) (hx : M.mem x V) (hy : M.mem y V) :
    ∃ p, M.mem p V ∧ (fp_interpretation_l (ZF.models_kpi_l hZF)).Codes p x y := by
  obtain_dep ⟨p, hp⟩ := fp_pair_exists_l (ZF.modelsKP hZF) hω.1 x y
  exact ⟨p, hp.rank_mem_l I hZF hω hV hων hx hy, ω, hω, hp⟩

/-- 标签的反解不提高秩，亦适用于有限秩层。 -/
theorem Fp_tag_d.inverse_rank_l {b : Bool} {ω ν V x y : M.Domain} (hω : M.IsInductive ω)
    (hV : V_d I ν V) (hy : M.mem y V) (h : Fp_tag_d b ω x y) : M.mem x V := by
  obtain_dep ⟨α, W, hα, hW, bound⟩ := (ZF.v_unfold_l I hZF hV y).mp hy
  refine (ZF.v_unfold_l I hZF hV x).mpr ⟨α, W, hα, hW, fun a ha => ?_⟩
  obtain_dep ⟨z, shift⟩ := fp_shift_exists_l hω a
  exact shift.mem_l (v_transitive_l I hW) (bound z ((h z).mpr (Or.inr ⟨a, ha, shift⟩)))

/-- 已属于秩层的平坦对，其两个坐标也实际属于该层。 -/
theorem Fp_pair_d.inverse_rank_l {ω ν V x y p : M.Domain} (hω : M.IsInductive ω)
    (hV : V_d I ν V) (hp : M.mem p V) (h : Fp_pair_d ω x y p) : M.mem x V ∧ M.mem y V := by
  obtain_dep ⟨α, W, hα, hW, bound⟩ := (ZF.v_unfold_l I hZF hV p).mp hp
  have sub (b : Bool) : M.MemberSubset (if b then y else x) W := by
    intro a ha
    obtain_dep ⟨z, tag⟩ := fp_tag_exists_l (ZF.modelsKP hZF) hω b a
    apply tag.inverse_rank_l I hZF hω hW (bound z ?_)
    apply (h z).mpr
    cases b
    · exact Or.inl ⟨a, ha, tag⟩
    · exact Or.inr ⟨a, ha, tag⟩
  exact ⟨(ZF.v_unfold_l I hZF hV x).mpr ⟨α, W, hα, hW, sub false⟩,
    (ZF.v_unfold_l I hZF hV y).mpr ⟨α, W, hα, hW, sub true⟩⟩

end YesMetaZFC.SetTheory
end _merged_1_Rank
