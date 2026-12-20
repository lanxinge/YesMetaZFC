import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateTables

/-! # 低序数支撑与共同定义域

把原图限制到 L，限制图只作用于低表。所有代表函数都允许取 X 中的任意值。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω R η L a X Y N r v δ G : M.Domain} (Z : M.Models ZF)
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
structure Dj_window_d (p : M.Models KP) (v L δ N r X G : M.Domain) : Prop extends
    Dj_ext_d p v L δ δ N r X G where
  pool : Dj_pool_d X v X G
  project : Dj_projectable_d v L X G
  distinguish : Dj_distinguish_d G
  choice : Dj_choice_d v L G

/-- 支撑可变的代表 (f,s)，其中 f : v → X，s ∈ r(v)。 -/
structure Dj_gap_term_m (η X r : M.Domain) where
  dom : M.Domain
  image : M.Domain
  fn : M.Domain
  pt : M.Domain
  low : M.mem dom η
  move : Rd_entry_d dom image r
  index : M.mem pt image
  member : M.mem fn X
  graph : Fn0_d dom X fn

namespace Dj_gap_map_d
variable (m : Dj_gap_map_d k ω R η L a X Y N r)
include m

theoremₛ limit_l : M.IsLimitOrdinal η := by
  obtain_dep ⟨v,ve,_⟩ := m.new
  exact m.height.limit_l K m.source ⟨v,ve⟩

/-- 在同一个限制图上，可取任意低极限序数及其全部目标坐标。 -/
theoremₛ window_l (ve : M.mem v η) (lv : M.IsLimitOrdinal v) :
    ∃ δ G, Dj_window_d k v L δ N r X G := by
  have oe := (m.limit_l Z).1
  have vl := ((m.height v).mp ve).1
  have sub := ja_value_mono_l K m.above m.source m.level
  obtain_dep ⟨δ,_,mv⟩ := m.inject.1.2.2 v vl
  have b : Dj_frame_d k v L δ N r := ⟨mv,m.inject,(ja_value_closed_l K oe m.source).1,
    m.delta,fun _ h => ja_separation_l Z oe m.source h,fun φ ρ => ja_uniform_l Z oe m.source vl vl φ ρ⟩
  have host : Dj_host_d v X := ⟨sub v vl,R,a,m.ordinal,m.level⟩
  obtain_dep ⟨G,pool⟩ := dj_pool_exists_l Z host X
  have g := m.toRa_first_gap_d
  haveₛ
    ext := g.extender_l via [m.omega,m.source]
    proj := (pool.self_reindex_l Z) via [sub]
    dist := pool.self_distinguish_l via []
    choice := g.choice_l via [ve]
  exact ⟨δ,G,ext,pool,proj,dist,choice⟩

/-- 取一个同时覆盖任意给定有限族的低极限界。 -/
theoremₛ bound_l {n} (d : Fin n → M.Domain) (low : ∀ i, M.mem (d i) η) :
    ∃ v, M.mem v η ∧ M.IsLimitOrdinal v ∧ ∀ i, M.mem (d i) v := by
  have lim := m.limit_l Z
  induction n with
  | zero =>
    obtain_dep ⟨b,be⟩ := lim.2.1
    obtain_dep ⟨v,ve,lv,_⟩ := ja_inner_limit_l Z lim m.source m.height be
    exact ⟨v,ve,lv,fun i => i.elim0⟩
  | succ n ih =>
    obtain_dep ⟨u,ue,_,old⟩ := ih (fun i => d i.succ) (fun i => low i.succ)
    obtain_dep ⟨v,ve,lv,dv,uv⟩ := ja_inner_limit_pair_l Z lim m.source m.height (low 0) ue
    exact ⟨v,ve,lv,Fin.cases dv (fun i => lv.1.transitive u uv _ (old i))⟩

end Dj_gap_map_d

variable (e : Extensional M) in
private set_predicate Dj_pad_row_d / dj_pad_row_m (i y D f) bound in M using e :=
  ⟪rd_entry0_sat_l(i,y,f) ∨ (i ∉ D ∧ Formula.satisfies_extensionalEq_iff_eq(y,D))⟫

/-- 延长代表不移动坐标；只在原定义域外补上固定值。 -/
defₛ Dj_gap_term_m.pads (x : Dj_gap_term_m η X r) (y : Dj_term_m G δ) : Prop :=
  x.pt = y.pt ∧ ∀ ⦃i z⦄, Rd_entry_d i z x.fn → Rd_entry_d i z y.fn

theoremₛ Dj_window_d.pad_l (w : Dj_window_d k v L δ N r X G)
    (x : Dj_gap_term_m η X r) (dv : M.mem x.dom v) (lv : M.IsLimitOrdinal v) :
    ∃ y : Dj_term_m G δ, x.pads y := by
  have dx := w.pool.1.trans_l Z v w.pool.1.1 x.dom dv
  have lt : M.mem x.image δ := by
    transferₛ from dv via w.delta using [x.move,w.move] reading Formula.satisfies_mem_iff
  obtain_dep ⟨_,_,oa,lev⟩ := w.pool.1.2
  obtain_dep ⟨T,tx,tr,dt,_,val⟩ := dj_coord_enclosure_l Z oa lev dx
    (fun _ : Fin 1 => x.fn) (fun _ => x.member)
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ dj_pad_row_m
    delta0 := deltaₛ .disj (rd_entry0_delta_l ..) (.conj (.neg (.mem ..)) (.atom ..)) }
  let σ : Env M 2 := ⟨Fin.cases x.dom (fun _ => x.fn),fun _ => v⟩
  have read y i : φ.denote σ y i ↔ Dj_pad_row_d i y x.dom x.fn := readₛ dj_pad_row_sat_l Z.1 _
  obtain_dep ⟨f,fx,fn,sel⟩ := ja_uniform_l Z oa lev w.pool.1.1 tx φ σ (Fin.cases dx (fun _ => x.member)) (by
    intro i _
    by_cases hi : M.mem i x.dom
    · obtain_dep ⟨y,_,iy⟩ := x.graph.2.1 i hi
      exact ⟨y,val i y 0 iy,(read y i).mpr (.inl iy)⟩
    · exact ⟨x.dom,dt,(read _ i).mpr (.inr ⟨hi,rfl⟩)⟩)
  have fg := (w.pool.2 f).mpr ⟨fn.mono_target_l (w.pool.1.trans_l Z T tx),fx⟩
  have od : M.IsOrdinal δ := by transferₛ from lv.1 via w.delta using [w.move] reading KP.ord0_sat_l
  refine ⟨⟨f,x.pt,fg,od.transitive x.image lt x.pt x.index⟩,rfl,?_⟩
  intro i z iz
  have id' := (x.graph.bound_l iz).1
  obtain_dep ⟨y,_,iy⟩ := fn.2.1 i (lv.1.transitive x.dom dv i id')
  have iy' := ((read y i).mp (sel i y iy)).resolve_right fun h => h.1 id'
  exact (fn0_function_l k x.graph).1.2 i y z iy' iz ▸ iy

end YesMetaZFC.SetTheory.InnerModel
