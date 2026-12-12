import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreNesting
import YesMetaZFC.Model.Forcing.Ground.FiniteSetImage

/-! # 含全体序数的传递 ZF 类与背景识别同一鼠模型

完整历史和不良基停点判断可迭代性。临界点以下的种子界、有限参数及规范
Skolem 壳在两边共同读取，因而鼠模型的生成条件也保持并反射。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Model.Forcing.Internal
universe u v

theorem Ra_cut_d.image_l {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {U X A : M.Domain} (cut : Ra_cut_d U X A) : Ra_cut_d (e U) (e X) (e A) := by
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  refine ⟨?_, ?_⟩
  · intro x hx
    obtain_dep ⟨y, hy, rfl⟩ := (full A x).mp hx
    exact ⟨mem.mpr (cut.1 y hy).1, mem.mpr (cut.1 y hy).2⟩
  · intro x hx hu
    obtain_dep ⟨y, hy, rfl⟩ := (full X x).mp hx
    exact mem.mpr (cut.2 y hy (mem.mp hu))

theorem Dj_gen1_d.image_l {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {ω D X U ρ p : M.Domain} (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω))
    (h : Dj_gen1_d (ZF.modelsKP Z) ω D X U ρ p) :
    Dj_gen1_d (ZF.modelsKP W) (e ω) (e D) (e X) (e U) (e ρ) (e p) := by
  let k := ZF.modelsKP Z
  let l := ZF.modelsKP W
  have mem {x y : M.Domain} := image_member_l e ei full (a := x) (b := y)
  obtain_dep ⟨hr, fin, op, A, β, R, T, cut, ob, ord, seed, hull⟩ := h
  refine ⟨mem.mpr hr, (image_finite_set_iff_l Z W e ei full hw hw').mp fin, ?_, e A, e β, e R, e T,
    cut.image_l e ei full, (KP.kp_ord_image_l k l e ei full).mp ob, ord.image_l e ei full, ?_,
    hull.transitive_image_l Z W e ei full hw hw' ob ord⟩
  · intro x hx
    obtain_dep ⟨y, hy, rfl⟩ := (full p x).mp hx
    exact (KP.kp_ord_image_l k l e ei full).mp (op y hy)
  · intro x
    constructor
    · intro hx
      obtain_dep ⟨y, hy, rfl⟩ := (full T x).mp hx
      exact ((seed y).mp hy).imp mem.mpr (congrArg e)
    · rintro (hx | rfl)
      · obtain_dep ⟨y, hy, rfl⟩ := (full ρ x).mp hx
        exact mem.mpr ((seed y).mpr (.inl hy))
      · exact mem.mpr ((seed p).mpr (.inr rfl))

namespace Im_d
variable {M : Structure.{u}} {N : Structure.{v}} {e : N.Domain → M.Domain}
  (inner : Im_d (M := M) (N := N) e) (W : N.Models ZF) (Z : M.Models ZF)
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "K₁" => ZF.models_kpi_l W
local_alias "l" => ZF.modelsKP W
include inner W Z

/-- 规范壳的生成性对含全体序数的传递 ZF 类向下绝对。 -/
theorem generated_l {o x u r p : N.Domain} (ho : N.IsOmega o) (hw : M.IsOmega (e o))
    (h : Ra_generated_d k (e o) (e u) (e x) (e r) (e p)) : Ra_generated_d l o u x r p := by
  have ei := inner.inj
  have full := inner.full
  obtain_dep ⟨A, β, R, T, cut, ob, ord, seed, hull⟩ := h
  obtain_dep ⟨a, ca⟩ := ra_cut_exists_l l u x
  obtain rfl := ra_cut_unique_l Z.1 (ca.image_l e ei full) cut
  obtain_dep ⟨b, rfl⟩ := inner.ord β ob
  obtain_dep ⟨t, add⟩ := KP.exists_insert l r p
  have et := Z.1.eq_of_same_members (e t) T fun y => (inner.insert_l add y).trans (seed y).symm
  subst T
  have ob₀ := (KP.kp_ord_image_l l k e ei full).mpr ob
  obtain_dep ⟨Y, R₀, ord₀⟩ := ra_order_value_exists_l K₁ a b
  obtain ⟨eqX, eqR⟩ := ra_order_value_unique_l K₀ (ord₀.image_l e ei full) ord
  have yx : Y = x := ei eqX
  subst Y
  subst R
  have sub : N.MemberSubset t x := fun y hy =>
    inner.mem_l.mp (hull.1 (e y) (inner.mem_l.mpr hy))
  obtain_dep ⟨H, hH⟩ := ra_sw_hull_order_l W ho ob₀ ord₀ sub
  have out := hH.transitive_image_l W Z e ei full ho hw ob₀ ord₀
  have eqH : H = x := ei (out.unique_l k hull)
  exact ⟨a, b, R₀, t, ca, ob₀, ord₀, add, eqH ▸ hH⟩

/-- 低序数与有限参数一旦给出，生成壳可在任意含全体序数的传递 ZF 类中重作。 -/
theorem dj_gen_l {o d x u r p : N.Domain} (ho : N.IsOmega o) (hw : M.IsOmega (e o))
    (h : Dj_gen1_d k (e o) (e d) (e x) (e u) (e r) (e p)) : Dj_gen1_d l o d x u r p := by
  exact ⟨inner.mem_l.mp h.1, (image_finite_set_iff_l W Z e inner.inj inner.full ho hw).mpr h.2.1,
    fun y hy => (KP.kp_ord_image_l l k e inner.inj inner.full).mpr (h.2.2.1 (e y) (inner.mem_l.mpr hy)),
    inner.generated_l W Z ho hw h.2.2.2⟩

theorem dj_mouse1_l {o d x u : N.Domain} (ho : N.IsOmega o) (hw : M.IsOmega (e o)) :
    Dj_mouse1_d l o d x u ↔ Dj_mouse1_d k (e o) (e d) (e x) (e u) := by
  have ei := inner.inj
  have full := inner.full
  constructor
  · rintro ⟨stage, it, sub, r, p, gen⟩
    have base := dj_stage0_iff_l.mp stage
    obtain_dep ⟨β, ob, hβ⟩ := base.level
    refine ⟨dj_stage0_iff_l.mpr ((dj_stage_image_iff_l l k e ei full ob hβ).mp base), ?_,
      KP.kp_sub_image_l e full sub, e r, e p, gen.image_l W Z e ei full ho hw⟩
    intro a oa
    obtain_dep ⟨a₀, rfl⟩ := inner.ord a oa
    have o₀ := (KP.kp_ord_image_l l k e ei full).mpr oa
    obtain_dep ⟨L, Q, G, K, V, h⟩ := it a₀ o₀
    exact ⟨e L, e Q, e G, e K, e V, (dj_history0_iff_l k).mpr (((dj_history0_iff_l l).mp h).image_l l k e ei full)⟩
  · rintro ⟨stage, it, sub, r, p, gen⟩
    have base := inner.dj_stage_l K₁ K₀ (dj_stage0_iff_l.mp stage)
    obtain_dep ⟨r₀, rfl⟩ := inner.under_l gen.1
    obtain_dep ⟨p₀, rfl⟩ := inner.under_l gen.parameter_mem_l
    exact ⟨dj_stage0_iff_l.mpr base, Dj_iterable_d.reflect_l e ei full W Z base it,
      fun y hy => inner.mem_l.mp (sub (e y) (inner.mem_l.mpr hy)), r₀, p₀, inner.dj_gen_l W Z ho hw gen⟩

theorem dj_mouse_l {o s : N.Domain} (ho : N.IsOmega o) (hw : M.IsOmega (e o)) :
    Dj_mouse_code_d l o s ↔ Dj_mouse_code_d k (e o) (e s) := by
  have ei := inner.inj
  have full := inner.full
  constructor
  · rintro ⟨d, x, u, ⟨p, hp, hs⟩, m⟩
    exact ⟨e d, e x, e u, ⟨e p, image_kpair_l e full hp, image_kpair_l e full hs⟩,
      (inner.dj_mouse1_l W Z ho hw).mp m⟩
  · rintro ⟨D, X, U, ⟨P, hp, hs⟩, m⟩
    obtain_dep ⟨d, p, hs₀, rfl, rfl⟩ := image_kpair_pull_l l k.1 e ei full hs
    obtain_dep ⟨x, u, hp₀, rfl, rfl⟩ := image_kpair_pull_l l k.1 e ei full hp
    exact ⟨d, x, u, ⟨p, hp₀, hs₀⟩, (inner.dj_mouse1_l W Z ho hw).mpr m⟩

end Im_d

theorem Op_lt_d.image_iff_l {M : Structure.{u}} {N : Structure.{v}}
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y) {p q : M.Domain} :
    Op_lt_d (e p) (e q) ↔ Op_lt_d p q := by
  have mem {a b : M.Domain} := image_member_l e ei full (a := a) (b := b)
  constructor
  · rintro ⟨y, hy, ny, h⟩
    obtain_dep ⟨b, bq, rfl⟩ := (full q y).mp hy
    exact ⟨b, bq, fun bp => ny (mem.mpr bp), fun a ap aq => mem.mp (h (e a) (mem.mpr ap) (fun h => aq (mem.mp h)))⟩
  · rintro ⟨b, bq, bp, h⟩
    refine ⟨e b, mem.mpr bq, fun hy => bp (mem.mp hy), ?_⟩
    intro x xp xq
    obtain_dep ⟨a, ap, rfl⟩ := (full p x).mp xp
    exact mem.mpr (h a ap (fun h => xq (mem.mpr h)))

namespace Im_d
variable {M : Structure.{u}} {N : Structure.{v}} {e : N.Domain → M.Domain}
  (inner : Im_d (M := M) (N := N) e) (W : N.Models ZF) (Z : M.Models ZF)
local_alias "K₀" => ZF.models_kpi_l Z
local_alias "k" => ZF.modelsKP Z
local_alias "l" => ZF.modelsKP W
include inner W Z

/-- 外部的任何更小生成参数已经在原载体中。 -/
theorem dj_std_l {o d x u r p : N.Domain} (ho : N.IsOmega o) (hw : M.IsOmega (e o))
    (h : Dj_std1_d l o d x u r p) : Dj_std1_d k (e o) (e d) (e x) (e u) (e r) (e p) := by
  refine ⟨h.1.image_l W Z e inner.inj inner.full ho hw, ?_, ?_⟩
  · intro s q g
    obtain_dep ⟨s₀, rfl⟩ := inner.under_l g.1
    obtain_dep ⟨q₀, rfl⟩ := inner.under_l g.parameter_mem_l
    exact (h.2.1 s₀ q₀ (inner.dj_gen_l W Z ho hw g)).imp (congrArg e) inner.mem_l.mpr
  · intro q g
    obtain_dep ⟨q₀, rfl⟩ := inner.under_l g.parameter_mem_l
    exact (h.2.2 q₀ (inner.dj_gen_l W Z ho hw g)).imp (congrArg e)
      (Op_lt_d.image_iff_l e inner.inj inner.full).mpr

end Im_d
end YesMetaZFC.SetTheory.InnerModel
