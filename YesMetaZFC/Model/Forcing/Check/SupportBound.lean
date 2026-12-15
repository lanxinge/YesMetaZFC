import YesMetaZFC.Model.Forcing.Check.BoundedOperations
import YesMetaZFC.Model.Forcing.Names.Realization
import YesMetaZFC.SetTheory.MembershipInduction
import YesMetaZFC.Model.Forcing.Ground.Graph
import YesMetaZFC.Model.Forcing.Truth.Truth
import YesMetaZFC.Model.Forcing.Maximum.UniqueRules
import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.Card.PowerBound
import YesMetaZFC.SetTheory.Card.OrdinalImage
import YesMetaZFC.Tactic.DSL.SetTheory.Predicate
import YesMetaZFC.Tactic.Witness.Let

/-! # 规范名称递归的存在性与唯一性

先用内部成员归纳证明所有部分递归图相容，再收集前驱图、取并并添加新值。
本层不使用外部良基性、布尔代数律或条件泛型性，标签只需是一个模型对象。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable (M : SetTheory.Structure.{u})

section
variable {M : YesMetaZFC.SetTheory.Structure}

private set_predicate Ck_unique_d / ck_unique_m (b x) in M :=
  ⟪∀ y z, check_sat_l(b, x, y) → check_sat_l(b, x, z) → Formula.satisfies_extensionalEq_iff_eq(y, z)⟫

private set_predicate Ck_exists_d / ck_exists_m (b x) in M :=
  ⟪∃ t, check_sat_l(b, x, t)⟫

private set_predicate Ck_injective_d / ck_injective_m (b x) in M :=
  ⟪∀ y z, check_sat_l(b, x, z) → check_sat_l(b, y, z) → Formula.satisfies_extensionalEq_iff_eq(x, y)⟫

end

/-- 唯一性只使用实际公式的成员归纳与外延性。 -/
theoremₛ check_unique_l (hE : Extensional M) (hI : Mem_ind_d M) (b x : M.Domain) :
    ∀ s t, Check_d M b x s → Check_d M b x t → s = t := by
  let ρ : Env M 1 := ⟨fun _ => b, fun _ => b⟩
  let φ : UnarySchema 1 := { code := closedₛ ck_unique_m (.bound 1) .newest }
  have hφ x : φ.denote ρ x ↔ Ck_unique_d b x := readₛ ck_unique_sat_l hE ..
  apply (hφ x).mp
  apply hI φ ρ
  intro y ih
  apply (hφ y).mpr
  rintro s t ⟨F, hF, hs⟩ ⟨G, hG, ht⟩
  have hf {F G s t} (hF : Check_graph_d M b F) (hG : Check_graph_d M b G)
      (hs : Entry_d M y s F) (ht : Entry_d M y t G) : ∀ p, M.mem p s → M.mem p t := by
    intro p hp
    obtain_dep ⟨z, a, hz, ha, hp⟩ := ((hF.2 y s hs).2 p).mp hp
    obtain_dep ⟨c, hc⟩ := (hG.2 y t ht).1 z hz
    have he := (hφ z).mp (ih z hz) a c ⟨F, hF, ha⟩ ⟨G, hG, hc⟩
    exact ((hG.2 y t ht).2 p).mpr ⟨z, c, hz, hc, he ▸ hp⟩
  exact hE.eq_of_same_members s t (fun p => ⟨hf hF hG hs ht p, hf hG hF ht hs p⟩)

/-- 规范名称的成员递归式，不再向调用者暴露部分递归图。 -/
theoremₛ check_mem_l (hE hI)
    {b x t} (h : Check_d M b x t) (p : M.Domain) :
    M.mem p t ↔ ∃ y s, M.mem y x ∧ Check_d M b y s ∧ KPair_d M p s b := by
  obtain_dep ⟨F, hF, ht⟩ := h
  constructor
  · intro hp
    balance via [((hF.2 x t ht).2 p).mp hp]
  · rintro ⟨y, s, hy, hs, hp⟩
    obtain_dep ⟨a, ha⟩ := (hF.2 x t ht).1 y hy
    have he := check_unique_l M hE hI b y s a hs ⟨F, hF, ha⟩
    exact ((hF.2 x t ht).2 p).mpr ⟨y, a, hy, ha, he ▸ hp⟩

/-- 相容性由唯一性定理给出，因此任意内部集合族的递归图可以直接取并。 -/
theoremₛ check_union_l (hE hI)
    {b C F} (hC : ∀ G, M.mem G C → Check_graph_d M b G) (hF : M.IsUnionOf F C) :
    Check_graph_d M b F := by
  constructor
  · intro p hp
    obtain_dep ⟨G, hG, hp⟩ := (hF p).mp hp
    exact (hC G hG).1 p hp
  · intro x t ht
    obtain_dep ⟨G, hG, ht⟩ := (entry_union_l M hF x t).mp ht
    have hg := hC G hG
    constructor
    · intro y hy
      obtain_dep ⟨s, hs⟩ := (hg.2 x t ht).1 y hy
      exact ⟨s, (entry_union_l M hF y s).mpr ⟨G, hG, hs⟩⟩
    · intro p
      constructor
      · intro hp
        obtain_dep ⟨y, s, hy, hs, hp⟩ := ((hg.2 x t ht).2 p).mp hp
        exact ⟨y, s, hy, (entry_union_l M hF y s).mpr ⟨G, hG, hs⟩, hp⟩
      · rintro ⟨y, s, hy, hs, hp⟩
        obtain_dep ⟨H, hH, hs⟩ := (entry_union_l M hF y s).mp hs
        obtain_dep ⟨a, ha⟩ := (hg.2 x t ht).1 y hy
        have he := check_unique_l M hE hI b y s a ⟨H, hC H hH, hs⟩ ⟨G, hg, ha⟩
        exact ((hg.2 x t ht).2 p).mpr ⟨y, a, hy, ha, he ▸ hp⟩

/-- 向部分解加入下一递归值；即使输入已在旧定义域中，也由外延性保证相容。 -/
theoremₛ check_adjoin_l (hE hI)
    (hP : ∀ a b, ∃ p, Pair_d M p a b) (hU : ∀ F, ∃ S, M.IsUnionOf S F)
    {b F x t} (hF : Check_graph_d M b F) (ht : Check_step_d M b F x t) : Check_d M b x t := by
  obtain_dep ⟨p, hp⟩ := (kpair_interpretation_l M hE hP).total x t
  obtain_dep ⟨G, hG⟩ := set_insert_l M hP hU F p
  have he y s : Entry_d M y s G ↔ Entry_d M y s F ∨ (y = x ∧ s = t) := by
    constructor
    · rintro ⟨q, hq, hqG⟩
      rcases (hG q).mp hqG with hf | rfl
      · exact Or.inl ⟨q, hq, hf⟩
      · exact Or.inr (kpair_injective_l M hq hp)
    · rintro (⟨q, hq, hf⟩ | ⟨rfl, rfl⟩)
      · exact ⟨q, hq, (hG q).mpr (Or.inl hf)⟩
      · exact ⟨p, hp, (hG p).mpr (Or.inr rfl)⟩
  have hc {y s a} (hs : Entry_d M y s G) (ha : Entry_d M y a F) : s = a := by
    rcases (he y s).mp hs with hs | ⟨rfl, rfl⟩
    · exact check_unique_l M hE hI b y s a ⟨F, hF, hs⟩ ⟨F, hF, ha⟩
    · exact hE.eq_of_same_members _ _ (fun q => (ht.2 q).trans ((hF.2 y a ha).2 q).symm)
  have hstep {y s} (hs : Check_step_d M b F y s) : Check_step_d M b G y s := by
    constructor
    · intro z hz
      obtain_dep ⟨a, ha⟩ := hs.1 z hz
      exact ⟨a, (he z a).mpr (Or.inl ha)⟩
    · intro q
      constructor
      · intro hq
        obtain_dep ⟨z, a, hz, ha, hq⟩ := (hs.2 q).mp hq
        exact ⟨z, a, hz, (he z a).mpr (Or.inl ha), hq⟩
      · rintro ⟨z, a, hz, ha, hq⟩
        obtain_dep ⟨c, hc'⟩ := hs.1 z hz
        exact (hs.2 q).mpr ⟨z, c, hz, hc', hc ha hc' ▸ hq⟩
  refine ⟨G, ⟨?_, ?_⟩, (he x t).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · intro q hq
    rcases (hG q).mp hq with hq | rfl
    · balance [hF.1]
    · exact ⟨x, t, hp⟩
  · intro y s hs
    rcases (he y s).mp hs with hs | ⟨rfl, rfl⟩
    · balance [hstep, hF.2]
    · exact hstep ht

/-- 模型内收集前驱图并添加新根；不存在外部递归结果的隐式回填。 -/
theoremₛ check_exists_l (hE hI)
    (O : Check_ops_d M) (b x) : ∃ t, Check_d M b x t := by
  let ρ : Env M 1 := ⟨fun _ => b, fun _ => b⟩
  let φ : UnarySchema 1 := { code := closedₛ ck_exists_m (.bound 1) .newest }
  have hφ x : φ.denote ρ x ↔ Ck_exists_d b x := readₛ ck_exists_sat_l hE ..
  apply (hφ x).mp
  apply hI φ ρ
  intro y ih
  apply (hφ y).mpr
  obtain_dep ⟨C, hC, hc⟩ := O.collect b y (fun z hz => by
    obtain_dep ⟨t, F, hF, ht⟩ := (hφ z).mp (ih z hz)
    exact ⟨F, hF, t, ht⟩)
  obtain_dep ⟨F, hF⟩ := O.union C
  haveₛ hf := check_union_l via [hC, hF]
  have hd z (hz : M.mem z y) : ∃ s, Entry_d M z s F := by
    obtain_dep ⟨G, s, hG, hs⟩ := hc z hz
    exact ⟨s, (entry_union_l M hF z s).mpr ⟨G, hG, hs⟩⟩
  obtain_dep ⟨t, ht⟩ := O.image b F y hd (fun z _ s t hs ht =>
    check_unique_l M hE hI b z s t ⟨F, hf, hs⟩ ⟨F, hf, ht⟩)
  exact ⟨t, check_adjoin_l M hE hI O.pair O.union hf ⟨hd, ht⟩⟩

/-- 部分递归图的值域就是内部名称支撑，无需再次进行递归或收集。 -/
theoremₛ check_name_l (hR : ∀ F, ∃ S, ∀ t, M.mem t S ↔ ∃ x, Entry_d M x t F)
    {B b x t} (hb : M.mem b B) (h) : Name_d M B t := by
  obtain_dep ⟨F, hF, ht⟩ := h
  obtain_dep ⟨S, hS⟩ := hR F
  refine ⟨S, (hS t).mpr ⟨x, ht⟩, ?_⟩
  intro s hs p hp
  obtain_dep ⟨y, hy⟩ := (hS s).mp hs
  obtain_dep ⟨z, a, _, ha, hp⟩ := ((hF.2 y s hy).2 p).mp hp
  exact ⟨a, b, hp, (hS a).mpr ⟨z, ha⟩, hb⟩

theoremₛ check_entry_l (hE hI hP) .. (h) (s c : M.Domain) :
    Entry_d M s c t ↔ c = b ∧ ∃ y, M.mem y x ∧ Check_d M b y s := by
  constructor
  · rintro ⟨p, hp, hpt⟩
    obtain_dep ⟨y, a, hy, ha, hpa⟩ := (check_mem_l M hE hI h p).mp hpt
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M hp hpa
    exact ⟨rfl, y, hy, ha⟩
  · rintro ⟨rfl, y, hy, hs⟩
    obtain_dep ⟨p, hp⟩ := (kpair_interpretation_l M hE hP).total s c
    exact ⟨p, hp, (check_mem_l M hE hI h p).mpr ⟨y, s, hy, hs, hp⟩⟩

/-- 规范名称忠实区分地模型对象；仍只消费内部公式归纳。 -/
theoremₛ check_injective_l (hE hI hP b x) :
    ∀ y t, Check_d M b x t → Check_d M b y t → x = y := by
  let ρ : Env M 1 := ⟨fun _ => b, fun _ => b⟩
  let φ : UnarySchema 1 := { code := closedₛ ck_injective_m (.bound 1) .newest }
  have hφ x : φ.denote ρ x ↔ Ck_injective_d b x := readₛ ck_injective_sat_l hE ..
  apply (hφ x).mp
  apply hI φ ρ
  intro a ih
  apply (hφ a).mpr
  intro y t ha hy
  have sub {u v} (hu : Check_d M b u t) (hv : Check_d M b v t)
      (heq : ∀ z w s, M.mem z u → M.mem w v → Check_d M b z s → Check_d M b w s → z = w) :
      M.MemberSubset u v := by
    intro z hz
    obtain_dep ⟨s, hs⟩ := check_child_l M hu hz
    obtain_dep ⟨_, w, hw, hs'⟩ := (check_entry_l M hE hI hP hv s b).mp
      ((check_entry_l M hE hI hP hu s b).mpr ⟨rfl, z, hz, hs⟩)
    exact (heq z w s hz hw hs hs').symm ▸ hw
  exact hE.eq_of_same_members a y (fun z => ⟨
    sub ha hy (fun z w s hz _ hs hs' => (hφ z).mp (ih z hz) w s hs hs') z,
    sub hy ha (fun z w s _ hw hs hs' => ((hφ w).mp (ih w hw) z s hs' hs).symm) z⟩)

/-- 地模型隶属恰好对应规范名称中的带权成员。 -/
theoremₛ check_mem_iff_l (hE hI hP) {b x y s t}
    (hs : Check_d M b x s) (ht : Check_d M b y t) : Entry_d M s b t ↔ M.mem x y := by
  constructor
  · intro h
    obtain_dep ⟨_, z, hz, hs'⟩ := (check_entry_l M hE hI hP ht s b).mp h
    exact (check_injective_l M hE hI hP b x z s hs hs').symm ▸ hz
  · exact fun h => (check_entry_l M hE hI hP ht s b).mpr ⟨rfl, x, h, hs⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 规范名称解释还原地模型对象

将规范名称递归图直接作为名称图与地模型成员图之间的双模拟。只需标签 b
被接受，不需要超滤子、完备性或泛型性；取布尔顶值即得到通常的 check 定理。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SmallGraph Boolean
universe u v
variable (M : SetTheory.Structure.{u})

theoremₛ check_val_l (hE : Extensional M) (hI : Mem_ind_d M)
    (hP : ∀ a b, ∃ p, Pair_d M p a b) {B b x t : M.Domain}
    {G : WF_graph.{v}} {H : BV_graph.{v, u} M.Domain}
    (hx : Ground_rep_d M x G) (ht : Check_d M b x t) (hH : Rep_d M B t H)
    {U : M.Domain → Prop} (hb : U b) : Forcing.val_l U H = SG_set.mk G := by
  obtain_dep ⟨c, hc, hf, hk⟩ := hx
  obtain_dep ⟨_, d, hd, hh, hj⟩ := hH
  apply SG_set.mk_eq.mpr
  refine ⟨fun a z => Check_d M b (c z) (d a), ?_, by
    change Check_d M b (c G.root) (d H.root)
    rw [hc, hd]; exact ht⟩
  intro a z haz
  constructor
  · rintro a' ⟨ha, _⟩
    obtain_dep ⟨_, y, hy, hs⟩ := (check_entry_l M hE hI hP haz _ _).mp (hh a' a ha)
    obtain_dep ⟨z', hz, he⟩ := hk z y hy
    exact ⟨z', hz, show Check_d M b (c z') (d a') from he.symm ▸ hs⟩
  · intro z' hz
    obtain_dep ⟨s, hs⟩ := check_child_l M haz (hf z' z hz)
    have he := (check_entry_l M hE hI hP haz s b).mpr ⟨rfl, c z', hf z' z hz, hs⟩
    obtain_dep ⟨a', ha, had, hav⟩ := hj a s b he
    exact ⟨a', ⟨ha, hav.symm ▸ hb⟩, show Check_d M b (c z') (d a') from had.symm ▸ hs⟩

/-- 同一内部规范名称对所有接受 b 的条件谓词都还原同一个地模型对象。 -/
theoremₛ check_val_exists_l (hE hI hP)
    (hR : ∀ F, ∃ S, ∀ t, M.mem t S ↔ ∃ x, Entry_d M x t F)
    (hM : _root_.WellFounded M.mem) (hL : Setlike_d.{u, v} M)
    {B b x t : M.Domain} (hb : M.mem b B) (ht)
    {y : SG_set.{v}} (hy : Ground_d M x y) :
    ∀ U : M.Domain → Prop, U b → Val_d M B U t y := by
  obtain ⟨G, hG, rfl⟩ := hy
  obtain_dep ⟨H, hH⟩ := decode_exists_l M hM hL (check_name_l M hR hb ht)
  exact fun U hU => ⟨H, hH, by balance [check_val_l]⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 从原模式取得规范名称递归 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u v
variable (M : SetTheory.Structure.{u})

theoremₛ check_ops_l (hZF : M.Models ZF) : Check_ops_d M :=
  ck_ops_weak_l (ZF.modelsKP hZF) (ZF.separates_l hZF)

private theoremₛ check_range_finish_l {M : SetTheory.Structure.{u}} {F A D S : M.Domain}
    (hA : M.IsUnionOf A F) (hD : M.IsUnionOf D A)
    (hS : ∀ t, M.mem t S ↔ M.mem t D ∧ ∃ x, Entry_d M x t F) :
    ∃ S, ∀ t, M.mem t S ↔ ∃ x, Entry_d M x t F := by
  refine ⟨S, fun t => (hS t).trans ⟨And.right, ?_⟩⟩
  rintro ⟨x, p, hp, hpf⟩
  obtain_dep ⟨v, hv, htv⟩ := (kpair_union_l M hp t).mpr (Or.inr rfl)
  exact ⟨(hD t).mpr ⟨v, (hA v).mpr ⟨p, hpf, hv⟩, htv⟩, x, p, hp, hpf⟩

/-- 有序对右坐标在二重并集中，以实际值域公式分离即可。 -/
theoremₛ check_range_sep_l (kp : M.Models KP) (sep : Sep_schema_d M) (F : M.Domain) :
    ∃ S, ∀ t, M.mem t S ↔ ∃ x, Entry_d M x t F := by
  letₛ D := ⟪⋃(⋃F as A)⟫
  letₛ S := ⟪t ∈ D | ∃ x, entry_sat_l(x, t, F)⟫ via sep
  exact check_range_finish_l hA hD hS

theoremₛ check_range_l (hZF F) :
    ∃ S, ∀ t, M.mem t S ↔ ∃ x, Entry_d M x t F := by
  balance [check_range_sep_l, ZF.modelsKP, ZF.separates_l]

theoremₛ check_ind_l (hZF) : Mem_ind_d M := by
  balance [ZF.mem_ind_l, kpair_interpretation_l, hZF.1, KP.exists_pair, ZF.modelsKP]

/-- 一次调用取得实际规范名称、闭支撑和唯一性。 -/
theoremₛ check_weak_l (kp sep) (ind : Mem_ind_d M)
    {B b} (hb : M.mem b B) (x : M.Domain) :
    ∃ t, Check_d M b x t ∧ Name_d M B t ∧ ∀ s, Check_d M b x s → s = t := by
  obtain_dep ⟨t, ht⟩ := check_exists_l M kp.1 ind (ck_ops_weak_l kp sep) b x
  exact ⟨t, ht, by balance [check_name_l, check_range_sep_l] ,
    fun s hs => check_unique_l M kp.1 ind b x s t hs ht⟩

theoremₛ check_ground_val_l (kp sep) (wf : _root_.WellFounded M.mem)
    {B b a s} {U} (hb) (gb : U b) (h : Check_d M b a s) :
    Val_d M B U s (ground_map_l M wf a) := by
  have ind : Mem_ind_d M := fun _ _ step a => wf.induction a step
  balance [check_val_exists_l, kp.1, KP.exists_pair, check_range_sep_l, ground_setlike_l, ground_map_rep_l]

theoremₛ zf_check_l (hZF) .. (hb x) :
    ∃ t, Check_d M b x t ∧ Name_d M B t ∧ ∀ s, Check_d M b x s → s = t := by
  balance [check_weak_l, ZF.modelsKP, ZF.separates_l, check_ind_l]

/-- 同时构造地模型对象的实际小图解释和内部规范名称，并核验求值还原。 -/
theoremₛ zf_check_val_l (hZF) (hM : _root_.WellFounded M.mem)
    (hL : Setlike_d.{u, v} M) .. (hb x) :
    ∃ t, Check_d M b x t ∧ Name_d M B t ∧ ∃ y : SmallGraph.SG_set.{v},
      Ground_d M x y ∧ ∀ U : M.Domain → Prop, U b → Val_d M B U t y := by
  obtain_dep ⟨t, ht, hn, _⟩ := zf_check_l M hZF hb x
  have hP := (check_ops_l M hZF).pair
  obtain_dep ⟨S, hx, hS⟩ := ZF.mem_hull_l M hZF (kpair_interpretation_l M hZF.1 hP) x
  obtain_dep ⟨G, hG⟩ := ground_decode_l M hM hL hx hS
  exact_pack ⟨t, ht, hn, SmallGraph.SG_set.mk G, ⟨G, hG, rfl⟩,
    check_val_exists_l M hZF.1 (check_ind_l M hZF) hP
      (check_range_l M hZF) hM hL hb ht ⟨G, hG, rfl⟩⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 规范名称在泛型商中的忠实性

对地模型对象使用实际公式的内部成员归纳。等号力迫的双向匹配给出原对象的
相同成员，故规范名称嵌入在非标准及外部非良基模型上仍为单射。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : SetTheory.Structure.{u}} {B R z : M.Domain}

private theoremₛ check_ground_name_l (hZF : M.Models ZF) {b x s}
    (hb : M.mem b B) (hs : Check_d M b x s) : Name_d M B s :=
  check_name_l M (check_range_l M hZF) hb hs

private theoremₛ check_entry_zf_l (hZF : M.Models ZF) {b y t s c} (ht : Check_d M b y t) :
    Entry_d M s c t ↔ c = b ∧ ∃ x, M.mem x y ∧ Check_d M b x s :=
  check_entry_l M hZF.1 (check_ind_l M hZF) (KP.exists_pair (ZF.modelsKP hZF)) ht s c

private set_predicate Check_bases_match_d / check_bases_match_m (B R b c s t p) in M :=
  ⟪∃ x, check_sat_l(b, x, s) ∧ check_sat_l(c, x, t) ∧ entry_sat_l(p, b, R) ∧ entry_sat_l(p, c, R)⟫

private set_predicate Check_reflect_ind_d / check_reflect_ind_m (B R z b a) in M :=
  ⟪∀ c s t p, check_sat_l(b, a, s) → check_sat_l(b, c, t) →
    below_sat_l(B, R, z, p, b) → eq_force_sat_l(B, R, z, p, s, t) →
    Formula.satisfies_extensionalEq_iff_eq(a, c)⟫

/-- 两个基点下的规范名称在共同加强处相等；证书是共享闭支撑内的实际双模拟。 -/
theoremₛ check_force_bases_l (O : Cond_order_d M B R z) (hZF : M.Models ZF)
    {b c x s t p} (hb : M.mem b B) (hc : M.mem c B)
    (hs : Check_d M b x s) (ht : Check_d M c x t) (hp : M.mem p B)
    (hpb : Entry_d M p b R) (hpc : Entry_d M p c R) : Eq_force_d M B R z p s t := by
  obtain_dep ⟨S, hsS, htS, hS⟩ := name_support_l M (KP.exists_pair (ZF.modelsKP hZF))
    (KP.exists_union (ZF.modelsKP hZF)) (check_ground_name_l hZF hb hs)
      (check_ground_name_l hZF hc ht)
  let ρ : Env M 5 := ⟨fun i => [B, R, z, b, c].get i, fun _ => B⟩
  let φ : BinarySchema 6 := {
    code := closedₛ check_bases_match_m (.bound 3) (.bound 4) (.bound 6) (.bound 7) (.bound 1) .newest (.bound 2) }
  obtain_dep ⟨F, hF⟩ := rel_separation_l hZF φ ρ B S
  have read p s t : φ.denote (ρ.push p) s t ↔ Check_bases_match_d B R b c s t p :=
    readₛ check_bases_match_sat_l hZF.1 ..
  have he p s t : Rel_d M F p s t ↔ M.mem p B ∧ M.mem s S ∧ M.mem t S ∧
      Check_bases_match_d B R b c s t p := by
    balance via [hF p s t, read p s t]
  refine ⟨hp, F, ?_, (he p s t).mpr ⟨hp, hsS, htS, x, hs, ht, hpb, hpc⟩⟩
  intro p s t hf
  obtain_dep ⟨hp, hsS, htS, x, hs, ht, hpb, hpc⟩ := (he p s t).mp hf
  have step {b₁ c₁ s₁ t₁} (hb₁ : M.mem b₁ B) (hc₁ : M.mem c₁ B)
      (hsS₁ : M.mem s₁ S) (htS₁ : M.mem t₁ S)
      (hs₁ : Check_d M b₁ x s₁) (ht₁ : Check_d M c₁ x t₁)
      (hpb₁ : Entry_d M p b₁ R) (hpc₁ : Entry_d M p c₁ R)
      (R' : M.Domain → M.Domain → M.Domain → Prop)
      (mk : ∀ q a a', M.mem q B → M.mem a S → M.mem a' S → ∀ y,
        Check_d M b₁ y a → Check_d M c₁ y a' → Entry_d M q b₁ R → Entry_d M q c₁ R → R' q a a')
      {a d} (had : Entry_d M a d s₁) {q} (hq : Below_d M B R z q p) (_ : Entry_d M q d R) :
      ∃ q' a' c₂, Below_d M B R z q' q ∧ Entry_d M a' c₂ t₁ ∧ Entry_d M q' c₂ R ∧ R' q' a a' := by
    obtain_dep ⟨_, y, hy, ha⟩ := (check_entry_zf_l hZF hs₁).mp had
    obtain_dep ⟨a', ha'⟩ := check_child_l M ht₁ hy
    have ha't := (check_entry_zf_l hZF ht₁).mpr ⟨rfl, y, hy, ha'⟩
    exact_pack ⟨q, a', c₁, below_refl_l O hq.1 hq.2.1, ha't,
      O.trans q p c₁ hq.1 hp hc₁ hq.2.2 hpc₁,
      mk q a a' hq.1 (supp_entry_l M hS hsS₁ had).1 (supp_entry_l M hS htS₁ ha't).1 y
        ha ha' (O.trans q p b₁ hq.1 hp hb₁ hq.2.2 hpb₁) (O.trans q p c₁ hq.1 hp hc₁ hq.2.2 hpc₁)⟩
  exact ⟨fun _ _ had _ hq => step hb hc hsS htS hs ht hpb hpc (Rel_d M F)
      (fun q a a' hq haS ha'S y ha ha' hqb hqc => (he q a a').mpr ⟨hq, haS, ha'S, y, ha, ha', hqb, hqc⟩) had hq,
    fun _ _ had _ hq => step hc hb htS hsS ht hs hpc hpb (fun q a a' => Rel_d M F q a' a)
      (fun q a a' hq haS ha'S y ha ha' hqb hqc => (he q a' a).mpr ⟨hq, ha'S, haS, y, ha', ha, hqc, hqb⟩) had hq⟩

theoremₛ check_force_reflect_l (O hZF)
    {b p x y s t} (hb hs) (ht : Check_d M b y t)
    (hp : Below_d M B R z p b) (he : Eq_force_d M B R z p s t) : x = y := by
  let ρ : Env M 4 := ⟨fun i => [B, R, z, b].get i, fun _ => B⟩
  let φ : UnarySchema 4 := {
    code := closedₛ check_reflect_ind_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  have hφ a : φ.denote ρ a ↔ Check_reflect_ind_d B R z b a :=
    readₛ check_reflect_ind_sat_l hZF.1 ..
  have hall := check_ind_l M hZF φ ρ (fun a ih => (hφ a).mpr (fun c s t p hs ht hp he => by
    obtain_dep ⟨_, hl, hr⟩ := (eq_force_unfold_l M hZF
      (check_ground_name_l hZF hb hs) (check_ground_name_l hZF hb ht)).mp he
    have sub {u₁ u₂ v₁ v₂} (k : Bool) (hu₁ : Check_d M b u₁ v₁) (hu₂ : Check_d M b u₂ v₂)
        (hdir : Eq_match_d M k B R z p v₁ v₂)
        (heq : ∀ d f v w r, M.mem d u₁ → M.mem f u₂ →
          Check_d M b d v → Check_d M b f w → Below_d M B R z r b →
          (if k = true then Eq_force_d M B R z r w v else Eq_force_d M B R z r v w) → d = f) :
        M.MemberSubset u₁ u₂ := by
      intro d hd
      obtain_dep ⟨v, hv⟩ := check_child_l M hu₁ hd
      have hdv := (check_entry_zf_l hZF hu₁).mpr ⟨rfl, d, hd, hv⟩
      obtain_dep ⟨r, w, e, hpr, hw, _, hvw⟩ := hdir v b hdv p (below_refl_l O hp.1 hp.2.1) hp.2.2
      obtain_dep ⟨_, f, hfu, hfw⟩ := (check_entry_zf_l hZF hu₂).mp hw
      exact (heq d f v w r hd hfu hv hfw (below_trans_l O hb hpr hp) hvw).symm ▸ hfu
    exact hZF.1.eq_of_same_members a c (fun d => ⟨
      sub false hs ht hl (fun d f v w r hd _ hv hfw hr hvw => (hφ d).mp (ih d hd) f v w r hv hfw hr hvw) d,
      sub true ht hs hr (fun d f v w r _ hf hv hfw hr hwv => ((hφ f).mp (ih f hf) d w v r hfw hv hr hwv).symm) d⟩)))
  exact (hφ x).mp (hall x) y s t p hs ht hp he

end YesMetaZFC.Model.Forcing.Internal

/-! ## 规范名称递归的小图地模型实例

使用实际小图集合操作实现递归所需片段，再调用同一通用递归定理。
构造证书的选择只留在 Prop 存在证明中，不导出不可计算的名称选择函数。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SmallGraph
universe u
attribute [local implicit_reducible] sg_model Definitional.Project.FirstOrderSemantics.reduct

theoremₛ sg_mem_ind_l : Mem_ind_d sg_structure.{u} := by
  intro n φ ρ h x
  exact SG_set.mem_wf.induction x h

/-- 所有操作直接由小图并合、收集与分离证明，无额外递归假设。 -/
theoremₛ sg_check_ops_l : Check_ops_d sg_structure.{u} where
  pair := SG_set.pair
  union := SG_set.union
  collect b x h := by
    obtain_dep ⟨T, hT⟩ := SG_set.collection x
      (fun y F => Check_graph_d sg_structure b F ∧ ∃ t, Entry_d sg_structure y t F) h
    obtain_dep ⟨C, hC⟩ := SG_set.separation T (Check_graph_d sg_structure b)
    refine ⟨C, fun F hF => ((hC F).mp hF).2, ?_⟩
    intro y hy
    obtain_dep ⟨F, hF, hf, t, ht⟩ := hT y hy
    exact ⟨F, t, (hC F).mpr ⟨hF, hf⟩, ht⟩
  image b F x h hu := by
    let R (y p : SG_set.{u}) := ∃ s, Entry_d sg_structure y s F ∧ KPair_d sg_structure p s b
    obtain ⟨T, hT⟩ := SG_set.collection x R (fun y hy => by
      obtain_dep ⟨s, hs⟩ := h y hy
      obtain_dep ⟨p, hp⟩ := sg_kpair_l.total s b
      exact ⟨p, s, hs, hp⟩)
    obtain_dep ⟨t, ht⟩ := SG_set.separation T (fun p => ∃ y, sg_structure.mem y x ∧ R y p)
    refine ⟨t, fun p => (ht p).trans ?_⟩
    constructor
    · rintro ⟨_, y, hy, s, hs, hp⟩
      exact ⟨y, s, hy, hs, hp⟩
    · rintro ⟨y, s, hy, hs, hp⟩
      obtain_dep ⟨q, hq, a, ha, hqa⟩ := hT y hy
      have he := kpair_unique_l sg_structure sg_extensional ((hu y hy s a hs ha) ▸ hp) hqa
      exact_pack ⟨he.symm ▸ hq, y, hy, s, hs, hp⟩

theoremₛ sg_check_range_l (F : SG_set.{u}) :
    ∃ S, ∀ t, sg_structure.mem t S ↔ ∃ x, Entry_d sg_structure x t F := by
  obtain_dep ⟨A, hA⟩ := SG_set.union F
  obtain_dep ⟨D, hD⟩ := SG_set.union A
  obtain_dep ⟨S, hS⟩ := SG_set.separation D (fun t => ∃ x, Entry_d sg_structure x t F)
  exact check_range_finish_l (show sg_structure.IsUnionOf A F from hA)
    (show sg_structure.IsUnionOf D A from hD)
    (show ∀ t, sg_structure.mem t S ↔ sg_structure.mem t D ∧ ∃ x, Entry_d sg_structure x t F from hS)

/-- 小图地模型的无权呈现解释为原对象本身。 -/
theoremₛ sg_ground_l (x : SG_set.{u}) : Ground_d sg_structure x x := by
  induction x using Quotient.inductionOn with
  | _ G =>
    refine ⟨G, ⟨fun a => SG_set.mk (G.at_node a), rfl, ?_, ?_⟩, rfl⟩
    · intro a d h
      exact (SG_set.mem_mk (G.at_node d) _).mpr ⟨a, h, rfl⟩
    · intro d y hy
      obtain_dep ⟨a, ha, he⟩ := (SG_set.mem_mk (G.at_node d) y).mp hy
      exact ⟨a, ha, he.symm⟩

theoremₛ sg_check_val_l {B b x t : SG_set.{u}} (hb : b ∈ B)
    (ht : Check_d sg_structure b x t) (U : SG_set.{u} → Prop) (hU : U b) :
    Val_d sg_structure B U t x :=
  check_val_exists_l sg_structure sg_extensional sg_mem_ind_l SG_set.pair sg_check_range_l
    SG_set.mem_wf sg_setlike_l (B := B) (b := b) hb ht (sg_ground_l x) U hU

/-- 原小图规范名称入口现在也走通用内部递归，并同时返回规范性与唯一性。 -/
theoremₛ sg_check_exists_l .. (hb x) :
    ∃ t, Check_d sg_structure b x t ∧ Name_d sg_structure B t ∧
      (∀ s, Check_d sg_structure b x s → s = t) ∧
      ∀ U : SG_set.{u} → Prop, U b → Val_d sg_structure B U t x := by
  obtain_dep ⟨t, ht⟩ := check_exists_l sg_structure sg_extensional sg_mem_ind_l sg_check_ops_l b x
  exact ⟨t, ht, check_name_l sg_structure sg_check_range_l (B := B) (b := b) hb ht,
    fun s hs => check_unique_l sg_structure sg_extensional sg_mem_ind_l b x s t hs ht,
    sg_check_val_l hb ht⟩

/-- 每个旧对象通过其实际内部规范名称进入解释扩张。 -/
theoremₛ sg_check_ext_l .. (hb U hU x) : Ext_l (sg_name_domain_l B) U x := by
  obtain_dep ⟨t, _, _, _, hv⟩ := sg_check_exists_l hb x
  obtain_dep ⟨G, hG, he⟩ := hv U hU
  exact ⟨G, ⟨t, hG⟩, he⟩

end YesMetaZFC.Model.Forcing.Internal

/-! ## 规范名称的最小闭支撑及混合库编码

在一个实际传递容器上一次构造规范名称图。其值域是闭名称支撑，故最小支撑
不比原容器大；混合库再沿支撑与条件的积单射进入同一序数的幂集。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kpair_interpretation_l M (And.left hZF) (KP.exists_pair (ZF.modelsKP hZF))

theoremₛ Name_hull_d.check_bound_l {B b x a C S δ}
    (hull : Name_hull_d M B a a S) (check : Check_d M b x a) (hb : M.mem b B)
    (trans : M.TransitiveSet C) (hx : M.mem x C) (hδ : M.IsOrdinal δ)
    (small : M.CardinalLessOrEqual I C δ) : M.CardinalLessOrEqual I S δ := by
  have ind : Mem_ind_d M := check_ind_l M hZF
  letₛ (via [zf_check_l M hZF hb, check_unique_l M hZF.1 ind b]) D :=
    ⟪y ∈ C ↦ t | Check_d(b, y, t)⟫ using I with members
  letₛ (point) f :=
    ⟪y ∈ C ↦ t ∈ D | Check_d(b, y, t)⟫ using I with fn, values
  case value =>
    intro y hy
    obtain_dep ⟨t, ht, _, _⟩ := zf_check_l M hZF hb y
    exact ⟨t, (members t).mpr ⟨y, hy, ht⟩, ht, fun z hz => check_unique_l M hZF.1 ind b y t z ht hz⟩
  have onto : M.IsSetSurjectiveOnto I f C D := by
    intro t ht
    obtain_dep ⟨y, hy, yt⟩ := (members t).mp ht
    exact ⟨y, hy, (values y t).mpr ⟨hy, yt⟩⟩
  have closed : Supp_d M B D := by
    intro t ht p hp
    obtain_dep ⟨y, hy, yt⟩ := (members t).mp ht
    obtain_dep ⟨z, s, hz, zs, ps⟩ := (check_mem_l M hZF.1 ind yt p).mp hp
    exact ⟨s, b, ps, (members s).mpr ⟨z, trans y hy z hz, zs⟩, hb⟩
  have ha := (members a).mpr ⟨x, hx, check⟩
  letₛ g := ⟪S ↪ D⟫ using I via (hull.least D ha ha closed) with fg
  obtain_dep ⟨k, fk⟩ := ZF.ordinal_image_bound_l I hZF hδ small fn onto
  balance [ZF.exists_compositionInjection]

theoremₛ Name_pool_d.check_code_l {ω δ B b x a C W P}
    (pool : Name_pool_d M B a a W) (check hb)
    (hw : M.IsOmega ω) (hδ : M.IsInfiniteCardinal I ω δ)
    (trans hx small) (conditions : M.CardinalLessOrEqual I B δ)
    (power : M.IsPowerSetOf P δ) : M.CardinalLessOrEqual I W P := by
  obtain_dep ⟨S, hull, members⟩ := pool
  have support := hull.check_bound_l hZF check hb trans hx hδ.1.1 small
  letₛ Q := ⟪S × B⟫ using I with product
  obtain_dep ⟨f,fn⟩ := ZF.infinite_product_l I hZF hw hδ support conditions product
  have library : M.IsPowerSetOf W Q := by
    intro t
    apply (members t).trans
    constructor
    · intro bound p hp
      balance via [bound p hp, product]
    · intro sub p hp
      balance via [(product p).mp (sub p hp)]
  balance [ZF.power_injection_l]

end YesMetaZFC.Model.Forcing.Internal
