import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateTables
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalImage

/-! # 低序数支撑与共同定义域

把原图限制到 L，限制图只作用于低表。所有代表函数都允许取 X 中的任意值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r v δ G Ξ : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 只记录低层映射在首个遗漏处实际使用的性质。 -/
structure Dj_gap_map_d (p : M.Models KP) (ω R η L a X Y N r : M.Domain) : Prop extends
    Ra_first_gap_d R η L a X Y where
  omega : M.IsOmega ω
  source : Ja_value_d R η L
  height : Ra_height_d η L
  inject : M.IsSetInjectionFromTo (kp_pair_l p) r L N
  delta : ∀ {n} {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed → ∀ ρ σ : Env M n,
    (∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) r) → (Formula.satisfies ρ φ ↔ Formula.satisfies σ φ)

/-- 原图在 v 上的完整坐标族，暂不涉及商的良基性。 -/
structure Dj_window_d (p : M.Models KP) (v L δ N r X Ξ G : M.Domain) : Prop extends
    Dj_ext_d p v L δ δ N r X G where
  pool : ∀ f, M.mem f G ↔ Fn0_d v X f ∧ M.mem f Ξ
  extend : ∀ ⦃d f⦄, M.mem d v → M.mem f Ξ → Fn0_d d X f →
    ∃ g, M.mem g G ∧ ∀ ⦃i z⦄, Rd_entry_d i z f → Rd_entry_d i z g
  project : Dj_joint_d v δ r X G
  distinguish : Dj_distinguish_d G
  choice : Dj_choice_d v L G

/-- 表的载体 L 和代表值的载体 X 可以来自不同层次。
L 只需能读出低支撑及其比较表，未必是 X 的 Jensen 初段。 -/
structure Dj_family_d (l : M.Models KP) (R η L a X N r Ξ : M.Domain) : Prop extends
    Ra_delta_map_d l L N r where
  ordinal : M.IsOrdinal a
  level : Ja_value_d R a X
  limit : M.IsLimitOrdinal η
  raise : ∀ ⦃u⦄, M.mem u η → ∃ v, M.mem v η ∧ M.IsLimitOrdinal v ∧ M.mem u v
  low : M.MemberSubset η L
  closed : Rd_closed_d L
  inside : M.MemberSubset η X
  admit : ∀ ⦃v f⦄, M.mem v η → M.mem f X → Fn0_d v X f → M.mem f Ξ
  window : ∀ ⦃v⦄, M.mem v η → M.IsLimitOrdinal v → ∃ δ G, Dj_window_d l v L δ N r X Ξ G

/-- 支撑可变的代表 (f,s)，其中 f : v → X，s ∈ r(v)。 -/
structure Dj_gap_term_m (η X Ξ r : M.Domain) where
  dom : M.Domain
  image : M.Domain
  fn : M.Domain
  pt : M.Domain
  low : M.mem dom η
  move : Rd_entry_d dom image r
  index : M.mem pt image
  member : M.mem fn Ξ
  graph : Fn0_d dom X fn

namespace Dj_gap_map_d
variable (m : Dj_gap_map_d k ω R η L a X Y N r)
include m

theoremₛ limit_l : M.IsLimitOrdinal η := by
  obtain_dep ⟨v,ve,_⟩ := m.new
  exact m.height.limit_l K m.source ⟨v,ve⟩

end Dj_gap_map_d

namespace Dj_family_d
variable (m : Dj_family_d k R η L a X N r Ξ)
include m

theoremₛ two_l {x y} (xe : M.mem x η) (ye : M.mem y η) :
    ∃ v, M.mem v η ∧ M.IsLimitOrdinal v ∧ M.mem x v ∧ M.mem y v := by
  rcases m.limit.1.compare_eq_l Z.1 xe ye with rfl | xy | yx
  · obtain_dep ⟨v,ve,lv,xv⟩ := m.raise xe
    exact ⟨v,ve,lv,xv,xv⟩
  · obtain_dep ⟨v,ve,lv,yv⟩ := m.raise ye
    exact ⟨v,ve,lv,lv.1.transitive y yv x xy,yv⟩
  · obtain_dep ⟨v,ve,lv,xv⟩ := m.raise xe
    exact ⟨v,ve,lv,xv,lv.1.transitive x xv y yx⟩

/-- 取一个同时覆盖任意给定有限族的低极限界。 -/
theoremₛ bound_l {n} (d : Fin n → M.Domain) (low : ∀ i, M.mem (d i) η) :
    ∃ v, M.mem v η ∧ M.IsLimitOrdinal v ∧ ∀ i, M.mem (d i) v := by
  have lim := m.limit
  induction n with
  | zero =>
    obtain_dep ⟨b,be⟩ := lim.2.1
    obtain_dep ⟨v,ve,lv,_⟩ := m.raise be
    exact ⟨v,ve,lv,fun i => i.elim0⟩
  | succ n ih =>
    obtain_dep ⟨u,ue,_,old⟩ := ih (fun i => d i.succ) (fun i => low i.succ)
    obtain_dep ⟨v,ve,lv,dv,uv⟩ := m.two_l Z (low 0) ue
    exact ⟨v,ve,lv,Fin.cases dv (fun i => lv.1.transitive u uv _ (old i))⟩

end Dj_family_d

variable (e : Extensional M) in
private set_predicate Dj_pad_row_d / dj_pad_row_m (i y D f) bound in M using e :=
  ⟪rd_entry0_sat_l(i,y,f) ∨ (i ∉ D ∧ Formula.satisfies_extensionalEq_iff_eq(y,D))⟫

include Z in
private theoremₛ dj_self_pad_l (pool : Dj_pool_d X v X G)
    (lv : M.IsLimitOrdinal v) {D g} (dv : M.mem D v) (gx : M.mem g X) (gn : Fn0_d D X g) :
    ∃ f, M.mem f G ∧ ∀ ⦃i z⦄, Rd_entry_d i z g → Rd_entry_d i z f := by
  have dx := pool.1.trans_l Z v pool.1.1 D dv
  obtain_dep ⟨_,_,oa,lev⟩ := pool.1.2
  obtain_dep ⟨T,tx,tr,dt,_,val⟩ := dj_coord_enclosure_l Z oa lev dx
    (fun _ : Fin 1 => g) (fun _ => gx)
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ dj_pad_row_m
    delta0 := deltaₛ .disj (rd_entry0_delta_l ..) (.conj (.neg (.mem ..)) (.atom ..)) }
  let σ : Env M 2 := ⟨Fin.cases D (fun _ => g),fun _ => v⟩
  have read y i : φ.denote σ y i ↔ Dj_pad_row_d i y D g := readₛ dj_pad_row_sat_l Z.1 _
  obtain_dep ⟨f,fx,fn,sel⟩ := ja_uniform_l Z oa lev pool.1.1 tx φ σ (Fin.cases dx (fun _ => gx)) (by
    intro i _
    by_cases hi : M.mem i D
    · obtain_dep ⟨y,_,iy⟩ := gn.2.1 i hi
      exact ⟨y,val i y 0 iy,(read y i).mpr (.inl iy)⟩
    · exact ⟨D,dt,(read _ i).mpr (.inr ⟨hi,rfl⟩)⟩)
  have fg := (pool.2 f).mpr ⟨fn.mono_target_l (pool.1.trans_l Z T tx),fx⟩
  refine ⟨f,fg,?_⟩
  intro i z iz
  have id' := (gn.bound_l iz).1
  obtain_dep ⟨y,_,iy⟩ := fn.2.1 i (lv.1.transitive D dv i id')
  have iy' := ((read y i).mp (sel i y iy)).resolve_right fun h => h.1 id'
  exact (fn0_function_l k gn).1.2 i y z iy' iz ▸ iy

/-- 逐张搬运低表即可生成固定支撑上的全部比较和选择数据。 -/
theoremₛ dj_self_window_l (hw : M.IsOmega ω) (host : Dj_host_d v X) (lv : M.IsLimitOrdinal v)
    (base : Dj_frame_d k v L δ N r)
    (known : ∀ ⦃x⦄, M.mem x X → Ra_bounded_d v x → M.mem x L) :
    ∃ G, Dj_window_d k v L δ N r X X G := by
  obtain_dep ⟨G,pool⟩ := dj_pool_exists_l Z host X
  obtain ⟨ext,proj⟩ := pool.self_extender_l Z known hw lv base
  exact ⟨G,ext,pool.2,fun _ _ => dj_self_pad_l Z pool lv,proj,
    pool.self_distinguish_l Z,pool.self_choice_l Z known⟩

namespace Dj_gap_map_d

/-- 在同一个限制图上，可取任意低极限序数及其全部目标坐标。 -/
theoremₛ family_l (m : Dj_gap_map_d k ω R η L a X Y N r) :
    Dj_family_d k R η L a X N r X := by
  have lim := m.limit_l Z
  refine ⟨⟨m.inject,m.delta⟩,m.ordinal,m.level,lim,
    fun _ h => ja_inner_limit_l Z lim m.source m.height h,fun _ h => ((m.height _).mp h).1,
    (ja_value_closed_l K lim.1 m.source).1,fun x h => ja_value_ordinals_l K m.ordinal m.level x (m.above x h),
    fun _ _ _ h _ => h,?_⟩
  intro v ve lv
  have oe := (m.limit_l Z).1
  have vl := ((m.height v).mp ve).1
  have sub := ja_value_mono_l K m.above m.source m.level
  obtain_dep ⟨δ,_,mv⟩ := m.inject.1.2.2 v vl
  have b : Dj_frame_d k v L δ N r := ⟨mv,m.inject,(ja_value_closed_l K oe m.source).1,
    m.delta,fun _ h => ja_separation_l Z oe m.source h,fun φ ρ => ja_uniform_l Z oe m.source vl vl φ ρ⟩
  have host : Dj_host_d v X := ⟨sub v vl,R,a,m.ordinal,m.level⟩
  exact ⟨δ,dj_self_window_l Z m.omega host lv b (fun _ => m.old ve)⟩

end Dj_gap_map_d

/-- 延长代表不移动坐标；只在原定义域外补上固定值。 -/
defₛ Dj_gap_term_m.pads (x : Dj_gap_term_m η X Ξ r) (y : Dj_term_m G δ) : Prop :=
  x.pt = y.pt ∧ ∀ ⦃i z⦄, Rd_entry_d i z x.fn → Rd_entry_d i z y.fn

theoremₛ Dj_window_d.pad_l (w : Dj_window_d k v L δ N r X Ξ G)
    (x : Dj_gap_term_m η X Ξ r) (dv : M.mem x.dom v) (lv : M.IsLimitOrdinal v) :
    ∃ y : Dj_term_m G δ, x.pads y := by
  have lt : M.mem x.image δ := by
    transferₛ from dv via w.delta using [x.move,w.move] reading Formula.satisfies_mem_iff
  obtain_dep ⟨f,fg,read⟩ := w.extend dv x.member x.graph
  have od : M.IsOrdinal δ := by transferₛ from lv.1 via w.delta using [w.move] reading KP.ord0_sat_l
  exact ⟨⟨f,x.pt,fg,od.transitive x.image lt x.pt x.index⟩,rfl,read⟩

end YesMetaZFC.SetTheory.InnerModel
