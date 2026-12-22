import YesMetaZFC.SetTheory.Stationary.FullTower
import YesMetaZFC.SetTheory.Stationary.SupportProjection

/-! # 全塔泛型上的原始类商

代表是地模型中的条件及函数图，值域不限制在某个内部集合 Y 内。宿主载体只
记录这些实际对象；相等与成员在共同泛型加强上的交迹处逐点比较。商及其关系
不要求良基性，不借用完整背景截面空间，也不输入细性、正规性或种子满性。
-/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 代表的图属于地模型；不要求有一个内部集合容纳全部代表值。 -/
structure Ft_rep_m (G : M.Domain → Prop) where
  condition : M.Domain
  support : M.Domain
  union : M.IsUnionOf support condition
  graph : M.Domain
  function : M.IsSetFunction I graph
  domain : M.IsDomainOf I condition graph
  generic : G condition

noncomputable defₛ Ft_eval_d {G} (r : Ft_rep_m I G) (z x : M.Domain) : Prop :=
  ∃ t, Sp_inter_d r.support z t ∧ M.PairMember I t x r.graph

theoremₛ Ft_rep_m.eval_unique_l (hE : Extensional M) ..
    (r) {z x y} (hx : Ft_eval_d I r z x) (hy : Ft_eval_d I r z y) : x = y := by
  obtain_dep ⟨s, hs, hx⟩ := hx
  obtain_dep ⟨t, ht, hy⟩ := hy
  have eq := hs.unique_l hE ht
  balance [r.function.2]

theoremₛ Ft_rep_m.eval_trace_l .. (r) {X z t x}
    (sub : M.MemberSubset r.support X) (cap : Sp_inter_d X z t) :
    Ft_eval_d I r z x ↔ Ft_eval_d I r t x :=
  ⟨fun ⟨s, hs, h⟩ => ⟨s, cap.restrict_l sub hs, h⟩,
    fun ⟨s, hs, h⟩ => ⟨s, cap.comp_l sub hs, h⟩⟩

theoremₛ Ft_rep_m.eval_total_l (hE) ..
    (r) {a z} (h : Ft_le_d (M := M) a r.condition) (hz : M.mem z a) :
    ∃ x, Ft_eval_d I r z x := by
  obtain_dep ⟨X, Y, _, hY, _, trace⟩ := h
  have eq := hY.eq hE r.union
  subst Y
  obtain_dep ⟨t, ht, cap⟩ := trace z hz
  balance via [r.domain]

theoremₛ Ft_rep_m.eval_at_l (hE) ..
    (r) {z x} (hz : M.mem z r.condition) :
    Ft_eval_d I r z x ↔ M.PairMember I z x r.graph := by
  have cap : Sp_inter_d r.support z z := fun t =>
    ⟨fun ht => ⟨ht, (r.union t).mpr ⟨z, hz, ht⟩⟩, And.left⟩
  exact ⟨fun ⟨t, ht, h⟩ => ht.unique_l hE cap ▸ h, fun h => ⟨z, cap, h⟩⟩

/-- 共同加强上的逐点比较；关系参数随后只实例化为 = 与原 ∈。 -/
noncomputable defₛ Ft_at_d {G} (rel : M.Domain → M.Domain → Prop)
    (a : M.Domain) (r s : Ft_rep_m I G) : Prop := ∀ z, M.mem z a →
  ∃ x y, Ft_eval_d I r z x ∧ Ft_eval_d I s z y ∧ rel x y

noncomputable defₛ Ft_atom_d .. (rel r s) : Prop := ∃ a, G a ∧ Ft_le_d (M := M) a r.condition ∧
  Ft_le_d (M := M) a s.condition ∧ Ft_at_d I rel a r s

noncomputable abbrev Ft_eq_d {G : M.Domain → Prop} (r s : Ft_rep_m I G) := Ft_atom_d I Eq r s
noncomputable abbrev Ft_mem_d {G : M.Domain → Prop} (r s : Ft_rep_m I G) := Ft_atom_d I M.mem r s

/-- 交迹复合把比较证书下移到任意更强条件。 -/
theoremₛ Ft_at_d.pull_l (hE) {G : M.Domain → Prop} {rel : M.Domain → M.Domain → Prop}
    {a b : M.Domain} {r s : Ft_rep_m I G} (h : Ft_at_d I rel a r s)
    (hb : Ft_le_d (M := M) b a) (hr : Ft_le_d (M := M) a r.condition)
    (hs : Ft_le_d (M := M) a s.condition) : Ft_at_d I rel b r s := by
  obtain_dep ⟨X, Y, _, hY, _, trace⟩ := hb
  have rY := (ft_le_read_l hE hY r.union hr).1
  have sY := (ft_le_read_l hE hY s.union hs).1
  intro z hz
  obtain_dep ⟨t, ht, cap⟩ := trace z hz
  obtain_dep ⟨x, y, hx, hy, rel⟩ := h t ht
  exact ⟨x, y, (r.eval_trace_l I rY cap).mpr hx, (s.eval_trace_l I sY cap).mpr hy, rel⟩

theoremₛ Ft_atom_d.flip_l {G : M.Domain → Prop} {rel : M.Domain → M.Domain → Prop}
    {r s : Ft_rep_m I G} (h : Ft_atom_d I rel r s) : Ft_atom_d I (fun x y => rel y x) s r := by
  obtain_dep ⟨a, ha, hr, hs, h⟩ := h
  exact ⟨a, ha, hs, hr, fun z hz => (h z hz).elim fun x hx => hx.elim fun y hy => ⟨y, x, hy.2.1, hy.1, hy.2.2⟩⟩

noncomputable defₛ Ft_const_d .. (x r) : Prop :=
  ∀ t, M.mem t r.condition → M.PairMember I t x r.graph

end YesMetaZFC.SetTheory.Stationary

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
variable {ω V P R : M.Domain} {G : M.Domain → Prop}
  (carrier : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V P)
  (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
  (generic : Generic_d M P R P G)

include order generic in
theoremₛ ft_generic_common_l {a b} (ha : G a) (hb : G b) :
    ∃ c, G c ∧ Ft_le_d (M := M) c a ∧ Ft_le_d (M := M) c b := by
  obtain_dep ⟨c, hc, hca, hcb⟩ := generic.directed a b ha hb
  balance via []

theoremₛ ft_eq_refl_l (r : Ft_rep_m I G) : Ft_eq_d I r r := by
  have hr := ft_le_refl_l r.union
  refine ⟨r.condition, r.generic, hr, hr, fun z hz => ?_⟩
  balance via [r.eval_total_l I hZF.1 hr hz]

theoremₛ Ft_eq_d.symm_l {r s : Ft_rep_m I G} (h : Ft_eq_d I r s) : Ft_eq_d I s r := by
  obtain_dep ⟨a, ha, hr, hs, h⟩ := h
  exact ⟨a, ha, hs, hr, fun z hz => (h z hz).elim fun x hx => hx.elim fun y hy => ⟨y, x, hy.2.1, hy.1, hy.2.2.symm⟩⟩

include order generic

theoremₛ Ft_eq_d.trans_l {r s t} (h) (g : Ft_eq_d I s t) : Ft_eq_d I r t := by
  obtain_dep ⟨a, ha, har, has, h⟩ := h
  obtain_dep ⟨b, hb, hbs, hbt, g⟩ := g
  obtain_dep ⟨c, hc, hca, hcb⟩ := ft_generic_common_l order generic ha hb
  haveₛ h' := h.pull_l via [hZF.1]
  haveₛ g' := g.pull_l via [hZF.1]
  refine ⟨c, hc, ft_le_trans_l hZF.1 hca har, ft_le_trans_l hZF.1 hcb hbt, fun z hz => ?_⟩
  obtain_dep ⟨x, y, hx, hy, hxy⟩ := h' z hz
  obtain_dep ⟨y', w, hy', hw, hyw⟩ := g' z hz
  balance [hxy.trans, s.eval_unique_l, hZF.1]

theoremₛ Ft_atom_d.left_l {rel : M.Domain → M.Domain → Prop} {r r' s : Ft_rep_m I G}
    (h : Ft_atom_d I rel r s) (g : Ft_eq_d I r r') : Ft_atom_d I rel r' s := by
  obtain_dep ⟨a, ha, har, has, h⟩ := h
  obtain_dep ⟨b, hb, hbr, hbr', g⟩ := g
  obtain_dep ⟨c, hc, hca, hcb⟩ := ft_generic_common_l order generic ha hb
  haveₛ h' := h.pull_l via [hZF.1]
  haveₛ g' := g.pull_l via [hZF.1]
  refine ⟨c, hc, ft_le_trans_l hZF.1 hcb hbr', ft_le_trans_l hZF.1 hca has, fun z hz => ?_⟩
  obtain_dep ⟨x, y, hx, hy, hxy⟩ := h' z hz
  obtain_dep ⟨x', w, hx', hw, hxw⟩ := g' z hz
  balance [r.eval_unique_l, hZF.1]

theoremₛ Ft_atom_d.right_l {rel : M.Domain → M.Domain → Prop} {r s s' : Ft_rep_m I G}
    (h : Ft_atom_d I rel r s) (g : Ft_eq_d I s s') : Ft_atom_d I rel r s' :=
  ((h.flip_l I).left_l hZF order generic g).flip_l I

theoremₛ ft_atom_congr_l {rel : M.Domain → M.Domain → Prop} {r s r' s' : Ft_rep_m I G}
    (hr : Ft_eq_d I r r') (hs : Ft_eq_d I s s') : Ft_atom_d I rel r s ↔ Ft_atom_d I rel r' s' :=
  ⟨fun h => (h.left_l hZF order generic hr).right_l hZF order generic hs,
    fun h => (h.left_l hZF order generic (hr.symm_l hZF)).right_l hZF order generic (hs.symm_l hZF)⟩

/-- 等价关系取共同泛型加强上的相等，未预先坍塌任何元素。 -/
noncomputable def ft_setoid_l : Setoid (Ft_rep_m I G) where
  r := Ft_eq_d I
  iseqv := ⟨ft_eq_refl_l hZF, fun h => h.symm_l hZF, fun h g => h.trans_l hZF order generic g⟩

noncomputable abbrev Ft_raw_m := Quotient (ft_setoid_l hZF order generic)

noncomputable defₛ ft_class_l (r) : Ft_raw_m hZF order generic := Quotient.mk _ r

noncomputable defₛ ft_member_d (q r : Ft_raw_m hZF order generic) : Prop :=
  Quotient.liftOn₂ q r (Ft_mem_d I) (fun _ _ _ _ h g => propext (ft_atom_congr_l hZF order generic h g))

theoremₛ ft_class_eq_l (r s : Ft_rep_m I G) :
    ft_class_l hZF order generic r = ft_class_l hZF order generic s ↔ Ft_eq_d I r s :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := ft_setoid_l hZF order generic) h⟩

theoremₛ ft_class_member_l (r s) :
    ft_member_d hZF order generic (ft_class_l hZF order generic r) (ft_class_l hZF order generic s) ↔ Ft_mem_d I r s := Iff.rfl

omit order generic in
/-- 指定泛型条件上的实际常值代表，条件与支撑均保持原给定对象。 -/
theoremₛ ft_const_on_rep_l {a X} (ha) (hX : M.IsUnionOf X a) (x : M.Domain) :
    ∃ r : Ft_rep_m I G, r.condition = a ∧ Ft_const_d I x r := by
  letₛ B := ⟪{x}⟫
  obtainₛ f, hf, graph := ⟪a ↦ x⟫ using I via ((hB x).mpr rfl)
  exact ⟨⟨a, X, hX, f, hf.1, hf.2.1, ha⟩, rfl, fun t ht => (graph t x).mpr ⟨ht, rfl⟩⟩

omit order in
/-- 任意地面元素有一个实际常值函数代表，构造留在存在命题中。 -/
theoremₛ ft_const_rep_l (x) : ∃ r : Ft_rep_m I G, Ft_const_d I x r := by
  obtainₛ a from generic.inhabited
  letₛ X := ⟪⋃a⟫
  balance via [ft_const_on_rep_l hZF ha hX x]

omit order generic in
/-- 常值代表在每个更强条件的交迹处仍取同一个地面值。 -/
theoremₛ Ft_const_d.eval_l {x a z : M.Domain} {r : Ft_rep_m I G}
    (h : Ft_const_d I x r) (ha : Ft_le_d (M := M) a r.condition) (hz : M.mem z a) :
    Ft_eval_d I r z x := by
  obtain_dep ⟨y, t, cap, hty⟩ := r.eval_total_l I hZF.1 ha hz
  exact ⟨t, cap, h t ((r.domain t).mpr ⟨y, hty⟩)⟩

omit order in
include carrier in
/-- 泛型条件的实际非空性来自全平稳条件的非空条款。 -/
theoremₛ ft_generic_point_l {a} (ha) : ∃ z, M.mem z a := by
  balance via [(carrier a).mp (generic.proper a ha).1]

/-- 常值代表的全部原子直接反映地面原子，不使用 Łoś 或良基性。 -/
theoremₛ ft_const_atom_l (points : ∀ a, G a → ∃ z, M.mem z a)
    {rel : M.Domain → M.Domain → Prop} {x y : M.Domain} {r s : Ft_rep_m I G}
    (hr : Ft_const_d I x r) (hs : Ft_const_d I y s) : Ft_atom_d I rel r s ↔ rel x y := by
  constructor
  · rintro ⟨a, ha, har, has, truth⟩
    obtainₛ z from points a ha
    obtain_dep ⟨v, w, hv, hw, hvw⟩ := truth z hz
    have ex := r.eval_unique_l I hZF.1 hv (hr.eval_l hZF har hz)
    have ey := s.eval_unique_l I hZF.1 hw (hs.eval_l hZF has hz)
    balance [ex]
  · intro hxy
    obtain_dep ⟨a, ha, har, has⟩ := ft_generic_common_l order generic r.generic s.generic
    exact ⟨a, ha, har, has, fun z hz => ⟨x, y, hr.eval_l hZF har hz, hs.eval_l hZF has hz, hxy⟩⟩

/-- J 以唯一商像关系呈现，不从常值图的存在性抽取宿主函数。 -/
noncomputable defₛ Ft_image_d (x q) : Prop :=
  ∃ r : Ft_rep_m I G, Ft_const_d I x r ∧ ft_class_l hZF order generic r = q

theoremₛ ft_image_total_l (x) : ∃ q, Ft_image_d hZF order generic x q := by
  obtainₛ r from ft_const_rep_l hZF generic x
  exact ⟨(fillₛ ft_class_l via [r]), r, hr, rfl⟩

theoremₛ ft_image_eq_l (points)
    {x y} {q r}
    (hx : Ft_image_d hZF order generic x q) (hy : Ft_image_d hZF order generic y r) : q = r ↔ x = y := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  exact (ft_class_eq_l hZF order generic s t).trans (ft_const_atom_l hZF order generic points hs ht)

theoremₛ ft_image_member_l (points)
    ..
    (hx hy) :
    ft_member_d hZF order generic q r ↔ M.mem x y := by
  obtain ⟨s, hs, rfl⟩ := hx
  obtain ⟨t, ht, rfl⟩ := hy
  balance [ft_const_atom_l]

/-- 原始全塔商的实际宿主结构，尚不作任何良基断言。 -/
noncomputable def ft_structure_l : Structure.{u} where
  Domain := Ft_raw_m hZF order generic
  nonempty := by
    obtain ⟨x⟩ := M.nonempty
    obtain_dep ⟨q, _⟩ := ft_image_total_l hZF order generic x
    exact ⟨q⟩
  mem := ft_member_d hZF order generic

end YesMetaZFC.SetTheory.Stationary
