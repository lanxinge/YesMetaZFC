import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Projection
import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.StepSyntax
import YesMetaZFC.Model.SetTheory.Relations.Parity
import YesMetaZFC.SetTheory.MembershipInduction
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.Card.Cofinality.Boundedness
import YesMetaZFC.SetTheory.DependentChoice
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.Tactic.Witness.Let
open scoped YesMetaZFC.Tactic.Slim

/-! # 树枝的实际直接极限及全部规范初等嵌入

先把旧嵌入经标签同构搬到各分量，再取实际集合商。规范嵌入保留精确
代表方程，因此极限覆盖与交换律可从同一批商类直接读出。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u

section
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 在分支上读直极限的最少列信息。节点未必来自同一个根，
只要求存在的树边有唯一的初等图。 -/
structure It_columns_d (J : kpair_convention_l.Interpretation M) (ω α T Q G : M.Domain) : Prop where
  family : ∃ D, Fn0_d α D Q
  models : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d J c X R
  maps : ∀ i j, Rd_entry_d i j T → ∃ f, It_map_d G i j f
  unique : ∀ ⦃i j f g⦄, It_map_d G i j f → It_map_d G i j g → f = g
  elementary : ∀ i j f c X R d Y S, It_map_d G i j f → Rd_entry_d i c Q → Rd_entry_d j d Q →
    Smdl_d J c X R → Smdl_d J d Y S → Smap_d J ω c d X Y f

theoremₛ It_diagram_d.columns_l {ω α T Q G} (h : It_diagram_d I ω α T Q G) :
    It_columns_d I ω α T Q G :=
  ⟨h.family_l hZF,fun _ hi => h.model_l hZF hi,fun _ _ p => h.map_l hZF p,
    fun {_ _ _ _} a b => h.map_unique_l hZF a b,h.elementary⟩

theoremₛ It_system_d.column_elementary_l {ω α T Q G B L A p H R}
    (hω : M.IsOmega ω) (columns : It_columns_d I ω α T Q G) (s : It_system_d B L Q G A p H R)
    (inside : M.MemberSubset B α)
    (ls : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) :
    Di_elementary_d I ω L A p H R := by
  haveₛ⟨D, hq⟩ := columns.family
  intro i j c X S d Y V si sj hij
  haveₛ⟨hi, hj, hij⟩ := (ls i j).mp hij
  haveₛ⟨c₀, X₀, S₀, hc, mx⟩ := columns.models _ (inside i hi)
  haveₛ⟨d₀, Y₀, V₀, hd, my⟩ := columns.models _ (inside j hj)
  obtainₛ f from columns.maps _ _ hij
  haveₛ elem := columns.elementary via []
  haveₛ⟨e, _, he, _, es, _⟩ := it_tag_iso_l hZF hω s.tags hq si hc mx
  haveₛ⟨_, u, _, hu, _, us⟩ := it_tag_iso_l hZF hω s.tags hq sj hd my
  haveₛ⟨v, hv, vs⟩ := smap_comp_l I hZF he elem
  haveₛ⟨w, hw, ws⟩ := smap_comp_l I hZF hv hu
  refine ⟨w, hw, fun a b => ⟨?_, ?_⟩⟩
  · intro hab
    haveₛ⟨ha, y, hay, hyb⟩ := (ws a b).mp hab
    haveₛ⟨_, x, hax, hxy⟩ := (vs a y).mp hay
    haveₛ⟨_, hp⟩ := (es a x).mp hax
    haveₛ⟨hb, hq'⟩ := (us y b).mp hyb
    exact ⟨ha, hb, (s.arrows a b i j x y hp hq').mpr
      ⟨((si.2.1 a).mp ha).1, ((sj.2.1 b).mp hb).1, f, hf, hxy⟩⟩
  · rintro ⟨ha, hb, hab⟩
    haveₛ⟨x, hp, _⟩ := s.tags.label_l (((si.2.1 a).mp ha).2)
    haveₛ⟨y, hq', _⟩ := s.tags.label_l (((sj.2.1 b).mp hb).2)
    haveₛ⟨g, hg, hxy⟩ := ((s.arrows a b i j x y hp hq').mp hab).2.2
    obtain rfl := columns.unique hf hg
    balance via []

theoremₛ It_system_d.elementary_l {ω α T Q G B L A p H R}
    (hω : M.IsOmega ω) (h : It_diagram_d I ω α T Q G) (s : It_system_d B L Q G A p H R)
    (inside : M.MemberSubset B α)
    (ls : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) :
    Di_elementary_d I ω L A p H R :=
  It_system_d.column_elementary_l hZF hω (h.columns_l hZF) s inside ls

theoremₛ it_column_stage_l {ω α T Q G B L A p H R q c C V i d X S}
    (hω : M.IsOmega ω) (columns : It_columns_d I ω α T Q G) (s : It_system_d B L Q G A p H R)
    (elementary : Di_elementary_d I ω L A p H R)
    (limit : Di_limit_d A p H R q C V) (model : Smdl_d I c C V)
    (hi : M.mem i B) (hd : Rd_entry_d i d Q) (mx : Smdl_d I d X S) :
    ∃ j, Smap_d I ω d c X C j ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ a, KPair_d M a i x ∧ Rd_entry_d a y q := by
  haveₛ⟨D, hq⟩ := columns.family
  obtainₛ x from mx.2.1
  haveₛ⟨a, hp⟩ := (I).total i x
  have ha := (s.tags.nodes a).mpr ⟨i, x, hi, hp, d, X, S, hd, mx.1, hx⟩
  haveₛ⟨d', Y, W, stage⟩ := di_stage_exists_l hZF s.system ((s.tags.index a i x hp).mpr ha)
  haveₛ⟨_, u, _, hu, _, us⟩ := it_tag_iso_l via [s.tags]
  haveₛ⟨e, he, es⟩ := di_elementary_limit_l via [s.system]
  haveₛ⟨j, hj, js⟩ := smap_comp_l I hZF hu he
  refine ⟨j, hj, fun x y => (js x y).trans (and_congr_right fun hx => ?_)⟩
  apply exists_congr
  intro a
  refine ⟨fun ⟨hxa, hay⟩ => ⟨((us x a).mp hxa).2, ((es a y).mp hay).2⟩, fun ⟨hp, hay⟩ => ?_⟩
  have ha := (s.tags.nodes a).mpr ⟨i, x, hi, hp, d, X, S, hd, mx.1, hx⟩
  have haY := (stage.2.1 a).mpr ⟨ha, (s.tags.index a i x hp).mpr ha⟩
  balance via []

theoremₛ it_stage_limit_l {ω α T Q G B L A p H R q c C V i d X S}
    (hω : M.IsOmega ω) (h : It_diagram_d I ω α T Q G) (s : It_system_d B L Q G A p H R)
    (elementary : Di_elementary_d I ω L A p H R)
    (limit : Di_limit_d A p H R q C V) (model : Smdl_d I c C V)
    (hi : M.mem i B) (hd : Rd_entry_d i d Q) (mx : Smdl_d I d X S) :
    ∃ j, Smap_d I ω d c X C j ∧
      ∀ x y, Rd_entry_d x y j ↔ M.mem x X ∧ ∃ a, KPair_d M a i x ∧ Rd_entry_d a y q :=
  it_column_stage_l hZF hω (h.columns_l hZF) s elementary limit model hi hd mx

/-- 非空树枝的原始极限总能实际构造；其良基性留给独立的数学判据证明。 -/
theoremₛ it_branch_data_l {ω α T Q G B} (hω h) (b : It_branch_d α T B) (ne : ∃ i, M.mem i B) :
    ∃ L A p H R q c C V,
      (∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
      It_system_d B L Q G A p H R ∧ Di_elementary_d I ω L A p H R ∧
      Di_limit_d A p H R q C V ∧ Smdl_d I c C V := by
  haveₛ⟨L, order, ls⟩ := b.order_l (ZF.modelsKP hZF) h.order
  haveₛ⟨A, p, H, R, s⟩ := it_system_l via [b.subset]
  obtainₛ i from ne
  haveₛ⟨d, X, S, hd, mx⟩ := h.model_l hZF (b.subset i hi)
  obtainₛ x from mx.2.1
  haveₛ⟨a, hp⟩ := (I).total i x
  have ha := (s.tags.nodes a).mpr ⟨i, x, hi, hp, d, X, S, hd, mx.1, hx⟩
  haveₛ⟨c, q, C, V, limit, model⟩ := di_model_exists_l hZF s.system ⟨a, ha⟩
  exact_pack ⟨L, A, p, H, R, q, c, C, V, ls, s, s.elementary_l hZF hω h b.subset ls, limit, model⟩

end

/-! ## 极限投影的规范集合图

r 把带标号代表送到目标。各腿由去标签的同一个公式定义，故图唯一，
可由替代一次收集整列；这一步不选择商类代表，也不选择初等嵌入。
-/
section
variable {M : Structure.{u}}

structure It_embedding_d (J : kpair_convention_l.Interpretation M) (ω B Q G d N W P : M.Domain) : Prop where
  model : Smdl_d J d N W
  function : M.IsSetFunction J P
  domain : M.IsDomainOf J B P
  elementary : ∀ i f c X R, Rd_entry_d i f P → Rd_entry_d i c Q →
    Smdl_d J c X R → Smap_d J ω c d X N f
  commute : ∀ i j f u v, It_map_d G i j f → Rd_entry_d i u P → Rd_entry_d j v P →
    ∀ x y z, Rd_entry_d x y f → Rd_entry_d y z v → Rd_entry_d x z u

structure It_cone_d (J : kpair_convention_l.Interpretation M) (ω B Q G d N W P : M.Domain) : Prop
    extends It_embedding_d J ω B Q G d N W P where
  cover : ∀ y, M.mem y N → ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f

/-! 锥的 owner 读取接口。

只要给出待运输集合已经落在极限模型 `N` 中，锥的实际覆盖字段就直接
返回其所在阶段、该阶段的嵌入图以及成员的 owner 见证；这一步不把外部
可数性或 branch-wise coverage 偷换成模型内覆盖。 -/
theoremₛ It_cone_d.owner_l
    {J : kpair_convention_l.Interpretation M} (cone : It_cone_d J ω B Q G d N W P) {U : M.Domain}
    (inside : M.MemberSubset U N) :
    ∀ y, M.mem y U → ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f :=
  fun y hy => cone.cover y (inside y hy)

/-! 极限模型内集合的 owner 读取。

`owner_l` 接受成员包含；这里用传递性把一个已知属于 `N` 的集合自动
转成该包含关系。这样后续只需证明 `j(U₁) ∈ N`，就能读取全部阶段 owner，
而不把该成员性或外部 bookkeeping 偷塞进本定理。 -/
theoremₛ It_cone_d.owner_mem_l
    {J} {ω B Q G d N W P U}
    (cone) (transitive : M.TransitiveSet N)
    (hU : M.mem U N) :
    ∀ y, M.mem y U → ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f :=
  cone.owner_l (fun y hy => transitive U hU y hy)

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ it_column_project_l {ω α T Q G B L A p H R q c C V d N e r i b X S}
    (hω : M.IsOmega ω) (columns : It_columns_d I ω α T Q G) (s : It_system_d B L Q G A p H R)
    (elementary : Di_elementary_d I ω L A p H R) (limit : Di_limit_d A p H R q C V)
    (model : Smdl_d I c C V) (he : Smap_d I ω c d C N e)
    (rs : ∀ a y, Rd_entry_d a y r ↔ M.mem a A ∧ ∃ z, Rd_entry_d a z q ∧ Rd_entry_d z y e)
    (hi : M.mem i B) (hb : Rd_entry_d i b Q) (mx : Smdl_d I b X S) :
    ∃ f, Smap_d I ω b d X N f ∧ It_project_d r i f := by
  haveₛ⟨D, hq⟩ := columns.family
  haveₛ⟨j, hj, js⟩ := it_column_stage_l via []
  haveₛ⟨f, hf, fs⟩ := smap_comp_l I hZF hj he
  refine ⟨f, hf, hf.1.1.1.1, fun x y => ⟨?_, ?_⟩⟩
  · intro hxy
    haveₛ⟨_, z, hxz, hzy⟩ := (fs x y).mp hxy
    haveₛ⟨_, a, hp, haz⟩ := (js x z).mp hxz
    balance [limit.projection.bound_l]
  · rintro ⟨a, hp, hay⟩
    haveₛ⟨ha, z, haz, hzy⟩ := (rs a y).mp hay
    have hx := (ep_at_read_l hq hb mx.1).mp (s.tags.at_l ha hp)
    balance via []

theoremₛ it_project_elementary_l {ω α T Q G B L A p H R q c C V d N e r i b X S}
    (hω : M.IsOmega ω) (h : It_diagram_d I ω α T Q G) (s : It_system_d B L Q G A p H R)
    (elementary : Di_elementary_d I ω L A p H R) (limit : Di_limit_d A p H R q C V)
    (model : Smdl_d I c C V) (he : Smap_d I ω c d C N e)
    (rs : ∀ a y, Rd_entry_d a y r ↔ M.mem a A ∧ ∃ z, Rd_entry_d a z q ∧ Rd_entry_d z y e)
    (hi : M.mem i B) (hb : Rd_entry_d i b Q) (mx : Smdl_d I b X S) :
    ∃ f, Smap_d I ω b d X N f ∧ It_project_d r i f :=
  it_column_project_l hZF hω (h.columns_l hZF) s elementary limit model he rs hi hb mx

end

/-! ## 共尾多个根图的固定性传到良基极限

极限中的成员先由锥的覆盖性拉回某一阶段，再推进到具有完整前驱对应
的较晚阶段。内部成员归纳于是证明根腿逐点固定原传递低层。假设只读取
实际根图在该低层上的总性与前驱对应，不要求其像另有内部集合编码。
-/
section
variable {M : Structure.{u}}

section
variable (hE : Extensional M)

private set_predicate It_fixed_step_d / it_fixed_step_m (K o P x) in M using hE :=
  ⟪x ∈ K → ∀ r y, rd_entry0_sat_l(o, r, P) → rd_entry0_sat_l(x, y, r) →
    Formula.satisfies_extensionalEq_iff_eq(y, x)⟫

end

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ It_cone_d.fixed_l {ω α T Q G b o c X R d N W P K}
    (hw : M.IsOmega ω) (diagram : It_diagram_d I ω α T Q G) (branch : It_branch_d α T b)
    (root : Rd_entry_d o c Q) (mx : Smdl_d I c X R)
    (mn : Smem_d I d N W) (nt : M.TransitiveSet N) (cone : It_cone_d I ω b Q G d N W P)
    (anchors : ∀ i, M.mem i b → ∃ k f a Y S,
      M.mem k b ∧ Rd_entry_d i k T ∧ It_map_d G o k f ∧ Rd_entry_d k a Q ∧ Smdl_d I a Y S ∧
      M.TransitiveSet K ∧ (∀ x, M.mem x K → ∃ y, Rd_entry_d x y f) ∧
      ∀ x y, M.mem x K → Rd_entry_d x y f → ∀ z,
        Rd_entry_d z y S ↔ ∃ a, M.mem a x ∧ Rd_entry_d a z f) :
    ∀ r, Rd_entry_d o r P → ∀ x, M.mem x K → Rd_entry_d x x r := by
  have basic : M.TransitiveSet K ∧ M.MemberSubset K X ∧
      ∀ x z, M.mem x K → M.mem z x → Rd_entry_d z x R := by
    haveₛ⟨i, hi, _⟩ := branch.cofinal o ((diagram.model_domain o).mpr ⟨c, root⟩)
    haveₛ⟨k, f, a, Y, S, _, _, edge, ha, my, trans, total, pred⟩ := anchors i hi
    haveₛ map := diagram.elementary via []
    refine ⟨trans, (fun x hx => ?_), fun x z hx zx => ?_⟩
    · chaseₛ
    · haveₛ⟨x',hxx⟩ := total x hx
      haveₛ⟨z',hzz⟩ := total z (trans x hx z zx)
      balance [map.relation_l]
  have kt := basic.1
  have low := basic.2.1
  let ρ := envₛ[K, o, P]
  let φ : UnarySchema 3 := { code := closedₛ set! (x K o P) ⟪⌜it_fixed_step_m⌝ₚ(K, o, P, x)⟫ }
  have sat x : φ.denote ρ x ↔ It_fixed_step_d K o P x :=
    readₛ it_fixed_step_sat_l hZF.1 (ρ.push x) ..
  have fixed x (hx : M.mem x K) r y (hr : Rd_entry_d o r P) (xy : Rd_entry_d x y r) : y = x := by
    apply (sat x).mp (ZF.mem_ind_l M hZF I φ ρ ?_ x) hx r y hr xy
    intro x ih
    apply (sat x).mpr
    intro hx r y hr xy
    haveₛ jr := cone.elementary via [hr]
    apply hZF.1.eq_of_same_members y x
    intro z
    constructor
    · intro zy
      haveₛ⟨i, u, a, hi, az⟩ := cone.cover z (nt y (by chaseₛ) z zy)
      haveₛ⟨k, f, c', Z, V, hk, ik, of, hc, mz, _, total, pred⟩ := anchors i ((cone.domain i).mpr ⟨u, hi⟩)
      obtainₛ e from (diagram.model_domain i).mp (branch.subset i ((cone.domain i).mpr ⟨u, hi⟩))
      haveₛ⟨Y, S, my⟩ := diagram.models i e he
      obtainₛ v from (cone.domain k).mp hk
      obtainₛ g from diagram.map_l hZF ik
      haveₛ jg := diagram.elementary .. hg he hc my mz
      haveₛ jv := cone.elementary .. hv hc mz
      chaseₛ [jg.1, ((cone.elementary i u e Y S hi he my).1.1.input_mem_of_pairMember az)] at a as ⟨a', _, aa⟩
      chaseₛ [jv.1] at a' as ⟨z', _, az'⟩
      have eq := (cone.elementary i u e Y S hi he my).1.1.1.2 a z' z
        (cone.commute i k g u v hg hi hv a a' z' aa az') az
      have az : Rd_entry_d a' z v := eq ▸ az'
      haveₛ⟨x',hxx⟩ := total x hx
      haveₛ jf := diagram.elementary via []
      chaseₛ [jv.1] at x' as ⟨y', _, xy'⟩
      chaseₛ [cone.commute] as ey : y' = y
      have ax := (jv.relation_l I hZF hw mz mn.1 az (ey ▸ xy')).mpr
        ((mn.2 z y).mpr ⟨nt y (by chaseₛ) z zy, by chaseₛ, zy⟩)
      haveₛ⟨a₀, ha₀, a₀a⟩ := (pred x x' hx hxx a').mp ax
      haveₛ rootz := cone.commute .. of hr hv a₀ a' z a₀a az
      exact ((sat a₀).mp (ih a₀ ha₀) (kt x hx a₀ ha₀) r z hr rootz).symm ▸ ha₀
    · intro zx
      chaseₛ [jr.1, (low z (kt x hx z zx))] at z as ⟨z', _, zz⟩
      have eq := (sat z).mp (ih z zx) (kt x hx z zx) r z' hr zz
      balance [mn.2, jr.relation_l, mn.1]
  intro r hr x hx
  chaseₛ [(cone.elementary o r c X R hr root mx).1] at x as ⟨y, _, xy⟩
  balance [fixed]

end

/-! ## 回拉图表的子集关系在同一锥中保持

先用壳图恢复原箭头，再以锥交换律识别两条腿上的像。只使用实际传递
隶属结构和全初等图，不要求极限目标满足 ZF。
-/
section
variable {M : Structure.{u}}

noncomputable def It_pull_subset_d (G π P : M.Domain) : Prop := ∀ i j f a a' b b' c p q x y,
  It_map_d G i j f → Rd_entry_d a a' π → Rd_entry_d b b' π → Rd_entry_d a' c f →
    M.MemberSubset c b' → Rd_entry_d i p P → Rd_entry_d j q P →
    Rd_entry_d a x p → Rd_entry_d b y q → M.MemberSubset x y

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

private theoremₛ it_cone_pull_map_l {ω B R b U S u π T Q G Q₀ G₀ i j f}
    (hw : M.IsOmega ω) (bt : M.TransitiveSet B) (ut : M.TransitiveSet U)
    (mb : Smem_d I b B R) (mu : Smem_d I u U S) (hj : Smap_d I ω b u B U π)
    (hωB : M.mem ω B) (hG : Rd_entry_d G₀ G π)
    (small : It_diagram_d I ω ω T Q₀ G₀) (big : It_diagram_d I ω ω T Q G)
    (hf : It_map_d G i j f) :
    ∃ g, It_map_d G₀ i j g ∧ Rd_entry_d g f π := by
  have order := big.map_bound_l hZF hf
  haveₛ bounds := big.order.bound via []
  haveₛ⟨g, r, pair, hr⟩ := small.map_l hZF order
  have own := rd_entry_transitive_l bt (by chaseₛ) hr
  have nat := hj.natural_l hZF hw bt ut mb mu hωB
  have fixed := hj.fixed_pair_l hZF hw bt ut mb mu own.1 pair (nat i bounds.1) (nat j bounds.2)
  chaseₛ [hj.1] at g as ⟨g', _, hgg⟩
  have map : It_map_d G i j g' := ⟨r, pair, (hj.entry_l hZF hw bt ut mb mu fixed hgg hG).mp hr⟩
  exact ⟨g, ⟨r, pair, hr⟩, (big.map_unique_l hZF map hf) ▸ hgg⟩

/-- 同一原箭头的两端回拉后，锥交换律使它们在极限中的像相等。 -/
theoremₛ it_cone_pull_entry_l {ω B R b U S u π T Q G Q₀ G₀ A d N W P i j f a a' b₀ b' p q x y}
    (hw bt ut mb mu hj hωB hG small big)
    (cone : It_embedding_d (kp_pair_l (ZF.modelsKP hZF)) ω A Q₀ G₀ d N W P)
    (hf) (haa : Rd_entry_d a a' π) (hbb : Rd_entry_d b₀ b' π)
    (image : Rd_entry_d a' b' f) (hp : Rd_entry_d i p P) (hq : Rd_entry_d j q P)
    (hax : Rd_entry_d a x p) (hby : Rd_entry_d b₀ y q) : x = y := by
  haveₛ⟨g, hg, hgg⟩ := it_cone_pull_map_l via []
  have entry := (hj.entry_l hZF hw bt ut mb mu haa hbb hgg).mpr image
  haveₛ⟨c, X, R₀, hc, mx⟩ := small.model_l hZF (big.order.bound i j (big.map_bound_l hZF hf)).1
  balance via [cone]

theoremₛ it_cone_pull_subset_l ..
    (hw bt ut) (nt : M.TransitiveSet N)
    (mb mu) (mn : Smem_d I d N W)
    (hj hωB) (hQ : M.mem Q₀ B) (hG small big)
    (models : ∀ i c, Rd_entry_d i c Q₀ → ∃ X R, Smem_d I c X R ∧ M.TransitiveSet X)
    (cone) : It_pull_subset_d G π P := by
  intro i j f a a' b' b'' z p q x y hf haa hbb haz sub hp hq hax hby
  have bounds := big.order.bound i j (big.map_bound_l hZF hf)
  haveₛ⟨g, hg, hgg⟩ := it_cone_pull_map_l via []
  obtainₛ c from (small.model_domain i).mp bounds.1
  obtainₛ e from (small.model_domain j).mp bounds.2
  haveₛ⟨X, R₀, mx, xt⟩ := models i c hc
  haveₛ⟨Y, S₀, my, yt⟩ := models j e he
  haveₛ left := cone.elementary .. hp hc mx.1
  haveₛ right := cone.elementary .. hq he my.1
  haveₛ edge := small.elementary .. hg hc he mx.1 my.1
  chaseₛ [edge.1] at a as ⟨v, hv, hav⟩
  have hYB := (my.1.1.mem_l M bt (rd_entry_transitive_l bt hQ he).2).1
  chaseₛ [hj.1, (bt Y hYB v hv)] at v as ⟨v', _, hvv⟩
  have image := (hj.entry_l hZF hw bt ut mb mu haa hvv hgg).mp hav
  have eq : v' = z := by balance via [big]
  subst v'
  have smaller := (hj.subset_l hZF hw bt ut mb mu hvv hbb).mpr sub
  chaseₛ [right.1] at v as ⟨w, _, hvw⟩
  have eq := left.1.1.1.2 a w x (cone.commute i j g p q hg hp hq a v w hav hvw) hax
  subst w
  exact (right.subset_l hZF hw yt nt my mn hvw hby).mp smaller

end

/-! ## 实际复合图的结合律及相容返回列的复合式 -/
section
variable {M : Structure.{u}}

theoremₛ It_comp_d.assoc_l {f g h p q r : M.Domain}
    (hp : It_comp_d f g p) (hq : It_comp_d g h q) (hr : It_comp_d f q r) : It_comp_d p h r := by
  chaseₛ [hp,hq,hr]

theoremₛ It_embedding_d.comp_l (hZF : M.Models ZF) {ω α T Q G B a A S P i j f u v}
    (diagram : It_diagram_d (kp_pair_l (ZF.modelsKP hZF)) ω α T Q G) (inside : M.MemberSubset B α)
    (maps : It_embedding_d (kp_pair_l (ZF.modelsKP hZF)) ω B Q G a A S P)
    (hf : It_map_d G i j f) (hu : Rd_entry_d i u P) (hv : Rd_entry_d j v P) : It_comp_d f v u := by
  chaseₛ [diagram, maps, inside]

end

/-! ## 良基树枝极限的传递模型与整列嵌入

规范投影与 Mostowski 图复合，实际产生新模型及每条枝嵌入。
源理论、有限序列空间及 ω 的保持从任一枝结点传递，不重新假设。
-/
section
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ it_column_cone_l {ω α T Q G B L A p H R q c C V d N W e}
    (hω : M.IsOmega ω) (columns : It_columns_d (kp_pair_l (ZF.modelsKP hZF)) ω α T Q G) (inside : M.MemberSubset B α)
    (s : It_system_d B L Q G A p H R) (elementary : Di_elementary_d I ω L A p H R)
    (limit : Di_limit_d A p H R q C V) (model : Smdl_d I c C V) (target : Smdl_d I d N W)
    (he : Smap_d I ω c d C N e) (onto : ∀ y, M.mem y N → ∃ z, M.mem z C ∧ Rd_entry_d z y e) :
    ∃ P r, It_cone_d (kp_pair_l (ZF.modelsKP hZF)) ω B Q G d N W P ∧ Fn0_d A N r ∧
      (∀ a y, Rd_entry_d a y r ↔ M.mem a A ∧ ∃ z, Rd_entry_d a z q ∧ Rd_entry_d z y e) ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f := by
  letₛ r := ⟪e ∘ q⟫ using I via (fn0_function_l (ZF.modelsKP hZF) limit.projection), he.1.1 with hr, rs
  have leg i (hi : M.mem i B) : ∃ f, It_project_d r i f := by
    haveₛ⟨b, X, S, hb, mx⟩ := columns.models _ (inside i hi)
    balance via [(fillₛ it_column_project_l via [])]
  haveₛ⟨P, pf, pd, ps⟩ := it_projects_l hZF leg
  have typed i f b X S (hf : Rd_entry_d i f P) (hb : Rd_entry_d i b Q) (mx : Smdl_d I b X S) :
      Smap_d I ω b d X N f := by
    haveₛ⟨j, hj, js⟩ := it_column_project_l via [((ps i f).mp hf).1]
    exact js.unique_l hZF.1 ((ps i f).mp hf).2 ▸ hj
  have commute i j f u v (hf : It_map_d G i j f) (hu : Rd_entry_d i u P) (hv : Rd_entry_d j v P)
      x y z (hxy : Rd_entry_d x y f) (hyz : Rd_entry_d y z v) : Rd_entry_d x z u := by
    haveₛ⟨b, hb, hbr⟩ := (((ps j v).mp hv).2.2 y z).mp hyz
    haveₛ⟨hbA, t, hbt, htz⟩ := (rs b z).mp hbr
    haveₛ⟨c₀, X, S, hc, mx⟩ := columns.models _ (inside i ((ps i u).mp hu).1)
    haveₛ⟨d₀, Y, W₀, hd, my⟩ := columns.models _ (inside j ((ps j v).mp hv).1)
    haveₛ ff := columns.elementary via []
    obtainₛ a from (I).total i x
    have haA := (s.tags.nodes a).mpr ⟨i, x, ((ps i u).mp hu).1, ha,
      c₀, X, S, hc, mx.1, by chaseₛ⟩
    have hab := (s.arrows a b i j x y ha hb).mpr ⟨haA, hbA, f, hf, hxy⟩
    chaseₛ [limit.projection] at a as ⟨t', _, hat⟩
    have eq := limit.commute_l s.system hab hat hbt
    exact (((ps i u).mp hu).2.2 x z).mpr ⟨a, ha, (rs a z).mpr ⟨haA, t, eq ▸ hat, htz⟩⟩
  have cover y (hy : M.mem y N) : ∃ i f x, Rd_entry_d i f P ∧ Rd_entry_d x y f := by
    haveₛ⟨z, hz, hzy⟩ := onto y hy
    haveₛ⟨a, haz⟩ := (limit.range z).mp hz
    haveₛ⟨i, x, hi, hp, _⟩ := (s.tags.nodes a).mp (limit.projection.bound_l haz).1
    obtainₛ f from (pd i).mp hi
    exact ⟨i, f, x, hf, (((ps i f).mp hf).2.2 x y).mpr
      ⟨a, hp, (rs a y).mpr ⟨(limit.projection.bound_l haz).1, z, haz, hzy⟩⟩⟩
  exact_pack ⟨P, r, ⟨⟨target, pf, pd, typed, commute⟩, cover⟩, fn0_of_function_l (ZF.modelsKP hZF) hr, rs, ps⟩

theoremₛ it_limit_cone_l {ω α T Q G B L A p H R q c C V d N W e}
    (hω : M.IsOmega ω) (h : It_diagram_d (kp_pair_l (ZF.modelsKP hZF)) ω α T Q G) (inside : M.MemberSubset B α)
    (s : It_system_d B L Q G A p H R) (elementary : Di_elementary_d I ω L A p H R)
    (limit : Di_limit_d A p H R q C V) (model : Smdl_d I c C V) (target : Smdl_d I d N W)
    (he : Smap_d I ω c d C N e) (onto : ∀ y, M.mem y N → ∃ z, M.mem z C ∧ Rd_entry_d z y e) :
    ∃ P r, It_cone_d (kp_pair_l (ZF.modelsKP hZF)) ω B Q G d N W P ∧ Fn0_d A N r ∧
      (∀ a y, Rd_entry_d a y r ↔ M.mem a A ∧ ∃ z, Rd_entry_d a z q ∧ Rd_entry_d z y e) ∧
      ∀ i f, Rd_entry_d i f P ↔ M.mem i B ∧ It_project_d r i f :=
  it_column_cone_l hZF hω (h.columns_l hZF) inside s elementary limit model target he onto

theoremₛ it_column_limit_l {ω α T Q G B L A p H R q c C V i b X S}
    (columns : It_columns_d I ω α T Q G) (inside : M.MemberSubset B α)
    (s : It_system_d B L Q G A p H R) (elementary : Di_elementary_d I ω L A p H R)
    (limit : Di_limit_d A p H R q C V) (model : Smdl_d I c C V) (wf : Wf_rel_d C V)
    (hi : M.mem i B) (hb : Rd_entry_d i b Q) (mx : Smdl_d I b X S) (source : It_source_d hZF ω b) :
    ∃ d N W P e r, It_cone_d I ω B Q G d N W P ∧ It_source_d hZF ω d ∧
      Smem_d I d N W ∧ M.TransitiveSet N ∧ Wc_graph_d C V e ∧ M.IsSetBijectionFromTo I e C N ∧
      Smap_d I ω c d C N e ∧ Fn0_d A N r ∧
      (∀ a y, Rd_entry_d a y r ↔ M.mem a A ∧ ∃ z, Rd_entry_d a z q ∧ Rd_entry_d z y e) ∧
      ∀ k f, Rd_entry_d k f P ↔ M.mem k B ∧ It_project_d r k f := by
  haveₛ⟨X₀, S₀, _, _, _, code, core, _⟩ := source.objects
  haveₛ⟨eqX, eqS⟩ := smdl_unique_l I code mx
  subst X₀ S₀
  haveₛ⟨j, hj, _⟩ := it_column_stage_l via [source.omega]
  haveₛ⟨N, e, _, d, W, ht, wc, bij, target, elem, _, _, _⟩ :=
    wc_smaps_l hZF source.omega model wf (hj.extensional_l hZF source.omega mx model core.ext)
  haveₛ⟨P, r, cone, hr, rs, ps⟩ := it_column_cone_l hZF source.omega columns inside s elementary limit model target.1 elem bij.2
  obtainₛ f from (cone.domain i).mp hi
  haveₛ ff := cone.elementary .. hf hb mx
  haveₛ⟨K', next⟩ := source.image_mem_l via []
  exact_pack ⟨d, N, W, P, e, r, cone, (fillₛ it_source_mem_l via []), target, ht, wc, bij, elem, hr, rs, ps⟩

theoremₛ it_limit_model_l {ω α T Q G B L A p H R q c C V i b X S}
    (h : It_diagram_d I ω α T Q G) (inside : M.MemberSubset B α)
    (s : It_system_d B L Q G A p H R) (elementary : Di_elementary_d I ω L A p H R)
    (limit : Di_limit_d A p H R q C V) (model : Smdl_d I c C V) (wf : Wf_rel_d C V)
    (hi : M.mem i B) (hb : Rd_entry_d i b Q) (mx : Smdl_d I b X S) (source : It_source_d hZF ω b) :
    ∃ d N W P e r, It_cone_d I ω B Q G d N W P ∧ It_source_d hZF ω d ∧
      Smem_d I d N W ∧ M.TransitiveSet N ∧ Wc_graph_d C V e ∧ M.IsSetBijectionFromTo I e C N ∧
      Smap_d I ω c d C N e ∧ Fn0_d A N r ∧
      (∀ a y, Rd_entry_d a y r ↔ M.mem a A ∧ ∃ z, Rd_entry_d a z q ∧ Rd_entry_d z y e) ∧
      ∀ k f, Rd_entry_d k f P ↔ M.mem k B ∧ It_project_d r k f :=
  it_column_limit_l hZF (h.columns_l hZF) inside s elementary limit model wf hi hb mx source

end

/-! ## 实际记录坐标在同一锥中的像列

只使用原记录函数、当前节点的原关系模型和实际锥映射。背景替换构造全像列，
目标不需要另有替换公理，记录元数及所读坐标均由调用处指定。
-/
section
variable {M : Structure.{u}}

section
variable {n : Nat} (b a : Fin (n+1))

set_predicate Tg_limit_value_d / tg_limit_value_m[b,a] (f P i x) in M satisfies tg_limit_value_read_l :=
  ⟪∃ v : n.succ, ∃ s j, esp_entry(i, s, f) ∧ rt_tuple_sat_l(v, s) ∧ esp_entry((v[b]), j, P) ∧ esp_entry((v[a]), x, j)⟫

end

@[simp] theoremₛ tg_limit_value_closed_l {d n} (b a : Fin (n+1)) (f P i x : Term d)
    (hf : f.freeSupport = []) (hP : P.freeSupport = []) (hi : i.freeSupport = []) (hx : x.freeSupport = []) :
    (tg_limit_value_m b a f P i x).FreeClosed :=
  by balance [tg_limit_value_m_freeClosed]

theoremₛ tg_limit_value_sat_l (hE : Extensional M) .. (b a)
    (η : Env M d) (f P i x) : Formula.satisfies η (tg_limit_value_m b a f P i x) ↔
      Tg_limit_value_d b a (f.eval η) (P.eval η) (i.eval η) (x.eval η) :=
  tg_limit_value_read_l b a hE η f P i x

theoremₛ It_embedding_d.record_values_l (hZF : M.Models ZF) .. (b a)
    {ω B Q G d N W P D f} (cone : It_embedding_d (kp_pair_l (ZF.modelsKP hZF)) ω B Q G d N W P)
    (fn : Fn0_d ω D f) (records : ∀ i s, Rd_entry_d i s f → ∃ v : Fin (n+1) → M.Domain, Rt_tuple_d v s)
    (nodes : ∀ i s (v : Fin (n+1) → M.Domain), Rd_entry_d i s f → Rt_tuple_d v s →
      ∃ c X R, Rd_entry_d (v b) c Q ∧ Smdl_d (kp_pair_l (ZF.modelsKP hZF)) c X R ∧ M.mem (v a) X ∧ M.mem (v b) B) :
    ∃ F, Fn0_d ω N F ∧ ∀ i x, Rd_entry_d i x F ↔ Tg_limit_value_d b a f P i x := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  have total i (hi : M.mem i ω) : ∃ x, Tg_limit_value_d b a f P i x := by
    chaseₛ [fn] at i as ⟨s,_,hs⟩
    haveₛ⟨v,code⟩ := records i s hs
    haveₛ⟨c,X,R,node,model,mem,hb⟩ := nodes i s v hs code
    obtainₛ j from (cone.domain (v b)).mp hb
    balance via [(fillₛ cone.elementary .. hj node model).1.1.2.2 _ mem]
  have unique i (_ : M.mem i ω) x y (hx : Tg_limit_value_d b a f P i x) (hy : Tg_limit_value_d b a f P i y) : x = y := by
    haveₛ⟨v,s,j,hs,ps,hj,hx⟩ := hx
    haveₛ⟨w,t,k,ht,pt,hk,hy⟩ := hy
    have eq := (fn0_function_l (ZF.modelsKP hZF) fn).1.2 i t s ht hs
    subst t
    have eq : w = v := rt_tuple_inj_l pt ps
    subst w
    have eq := cone.function.2 (v b) k j hk hj
    subst k
    haveₛ⟨c,X,R,node,model,_⟩ := nodes i s v hs ps
    exact (fillₛ cone.elementary via []).1.1.1.2 _ x y hx hy
  have bound i x (_ : M.mem i ω) (hx : Tg_limit_value_d b a f P i x) : M.mem x N := by
    haveₛ⟨v,s,j,hs,code,hj,hx⟩ := hx
    haveₛ⟨c,X,R,node,model,_⟩ := nodes i s v hs code
    exact (fillₛ cone.elementary via []).1.1.output_mem_of_pairMember hx
  letₛ (via [total, unique, bound]) F :=
    ⟪i ∈ ω ↦ x ∈ N | Tg_limit_value_d[n, b, a] (f, P, i, x)⟫ using I with ff, fs
  refine ⟨F, fn0_of_function_l (ZF.modelsKP hZF) ff, fun i x => (fs i x).trans ?_⟩
  exact ⟨And.right,fun hx =>
    ⟨hx.elim fun _ hv => hv.elim fun _ hs => hs.elim fun _ hs => (fn.bound_l hs.1).1,hx⟩⟩

end

/-! ## 共尾树枝的内部良基性

分量使用实际良基证书；隶属实例由背景正则性构造。若时间长度的共尾度大于 ω，
内部可数指标族有界，共尾枝将其送到同一分量；ZF＋DC 因而排除下降链。
-/
section
variable {M : Structure.{u}}

/-- 指定结构码的实际良基性；一般树节点不带此条件。 -/
noncomputable defₛ It_wf_d (I : kpair_convention_l.Interpretation M) (c : M.Domain) : Prop :=
  ∃ X R, Smdl_d I c X R ∧ Wf_rel_d X R

/-- 任意实际隶属模型由背景正则性给出良基证书，无需载体传递。 -/
theoremₛ it_wf_mem_l (hKP : M.Models KP) {c X R}
    (model : Smem_d (kp_pair_l hKP) c X R) : It_wf_d (kp_pair_l hKP) c := by
  refine ⟨X, R, model.1, fun Z _ ne => ?_⟩
  haveₛ⟨x, hx, minimal⟩ := KP.mem_minimal_exists_d hKP ne
  exact ⟨x, hx, fun y hy rel => minimal y hy ((model.2 y x).mp rel).2.2⟩

theoremₛ It_wf_d.read_l (I) {c X R}
    (h : It_wf_d I c) (model : Smdl_d I c X R) : Wf_rel_d X R := by
  haveₛ⟨Y, S, code, wf⟩ := h
  chaseₛ

theoremₛ It_tag_d.wf_l (hZF : M.Models ZF) {B Q A p R D H}
    (h : It_tag_d B Q A p R) (hq : Fn0_d D H Q)
    (models : ∀ i c, M.mem i B → Rd_entry_d i c Q → It_wf_d (kp_pair_l (ZF.modelsKP hZF)) c) :
    Di_wf_d A p R := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  intro i Z hz indexed hn
  obtainₛ u from hn
  haveₛ⟨_, _, c, _, _, hc, _, _⟩ := h.label_l (indexed u hu)
  haveₛ⟨X, S, model, wx⟩ := models i c (h.projection.bound_l (indexed u hu)).2 hc
  letₛ (point) f := ⟪a ∈ Z ↦ x ∈ X | KPair_d(a, i, x)⟫ using I with hf, fs
  · intro a ha
    haveₛ⟨x, hx, _⟩ := h.label_l (indexed a ha)
    refine ⟨x, (ep_at_read_l hq hc model.1).mp (h.at_l (hz a ha) hx), hx, ?_⟩
    chaseₛ
  have wz : Wf_rel_d Z R := wf_of_map_l hZF wx (fn0_of_function_l (ZF.modelsKP hZF) hf) (by
    intro a b x y hab hax hby
    have ha := ((fs a x).mp hax).2
    have hb := ((fs b y).mp hby).2
    exact (ep_rel_read_l hq hc model.1).mp ((h.relation_l ha hb).mp hab).2.2)
  exact wz Z (fun _ hx => hx) ⟨u, hu⟩

theoremₛ It_branch_d.forward_l {α T B i j} (h : It_order_d α T) (b : It_branch_d α T B)
    (hi : M.mem i B) (hj : M.mem j B) (below : i = j ∨ M.mem i j) : Rd_entry_d i j T := by
  rcases below with rfl | hij
  · balance [h.refl, b.subset]
  · rcases b.chain i j hi hj with ht | ht
    · exact ht
    · rcases h.forward j i ht with rfl | hji
      · balance via []
      · exact (h.ordinal.wellOrder.linear.irrefl j (b.subset j hj)
          ((h.ordinal.mem (b.subset j hj)).transitive i hij j hji)).elim

theoremₛ It_branch_d.sigma_l (hZF) {ω α κ T B L}
    (h b)
    (hκ : M.IsCofinality (kp_pair_l (ZF.modelsKP hZF)) κ α) (hωκ : M.mem ω κ)
    (ls : ∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) : Di_sigma_d ω B L := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  intro f hf
  have ff := fn0_function_l (ZF.modelsKP hZF) (hf.mono_target_l b.subset)
  letₛ D := ⟪ranₛ(f)⟫ with hd
  haveₛ⟨k, hk, upper⟩ := (hκ.range_bounded_of_domain_mem hZF I hωκ ff hd).exists_bound
  haveₛ⟨j, hj, above⟩ := b.cofinal k hk
  refine ⟨j, hj, fun n i hni => (ls i j).mpr ⟨(hf.bound_l hni).2, hj, b.forward_l h (hf.bound_l hni).2 hj ?_⟩⟩
  rcases upper i ((hd i).mpr ⟨n, hni⟩) with rfl | hik
  · exact above
  · rcases above with rfl | hkj
    · exact Or.inr hik
    · exact Or.inr ((h.ordinal.mem (b.subset j hj)).transitive k hkj i hik)

/-- 证书记录实际树枝、实际带标号系统及其良基商；所有字段由下面的构造给出。 -/
noncomputable defₛ It_wf_branch_d (hZF) (ω α T Q G B : M.Domain) : Prop := It_branch_d α T B ∧
  ∃ L A p H R q c C V,
    (∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
    It_system_d B L Q G A p H R ∧ Di_elementary_d (kp_pair_l (ZF.modelsKP hZF)) ω L A p H R ∧
    Di_limit_d A p H R q C V ∧ Smdl_d (kp_pair_l (ZF.modelsKP hZF)) c C V ∧ Wf_rel_d C V

/-- 实际非良基极限的证书保留原带标号系统、投影及商模型。 -/
noncomputable defₛ It_ill_branch_d (hZF ω α T Q G B) : Prop := It_branch_d α T B ∧
  ∃ L A p H R q c C V,
    (∀ i j, Rd_entry_d i j L ↔ M.mem i B ∧ M.mem j B ∧ Rd_entry_d i j T) ∧
    It_system_d B L Q G A p H R ∧ Di_elementary_d (kp_pair_l (ZF.modelsKP hZF)) ω L A p H R ∧
    Di_limit_d A p H R q C V ∧ Smdl_d (kp_pair_l (ZF.modelsKP hZF)) c C V ∧ ¬ Wf_rel_d C V

theoremₛ it_sigma_branch_l (hZF) {ω α κ T Q G B}
    (hω : M.IsOmega ω) (h : It_diagram_d (kp_pair_l (ZF.modelsKP hZF)) ω α T Q G) (b hκ hωκ)
    (dc : Dc_d (kp_pair_l (ZF.modelsKP hZF)) ω)
    (models) :
    It_wf_branch_d hZF ω α T Q G B := by
  obtainₛ i from hκ.hasCofinalSequence.elim fun _ hf => hf.1.2.1
  haveₛ⟨j, hj, _⟩ := b.cofinal i hi
  haveₛ⟨L, A, p, H, R, q, c, C, V, ls, s, elem, limit, model⟩ := it_branch_data_l hZF hω h b ⟨j, hj⟩
  haveₛ⟨D, hq⟩ := h.family_l hZF
  exact_pack ⟨b, L, A, p, H, R, q, c, C, V, ls, s, elem, limit, model,
    di_sigma_wf_l hZF hω dc s.system (b.sigma_l hZF h.order hκ hωκ ls) (s.tags.wf_l hZF hq models) limit⟩

end

/-! ## 良基原枝回拉各节点的内部良基性

直接使用该枝已经给出的原始直接极限及其规范阶段嵌入，不另选坍塌，
也不要求源模型有完整背景数字图。关系保持映射已经足够回拉良基性。
-/
section
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

/-- 枝上任一实际节点都嵌入同一个良基直接极限。 -/
theoremₛ It_wf_branch_d.node_wf_l
    {ω α T Q G B i c X R}
    (wf : It_wf_branch_d hZF ω α T Q G B) (hw : M.IsOmega ω)
    (diagram : It_diagram_d I ω α T Q G) (hi : M.mem i B)
    (node : Rd_entry_d i c Q) (model : Smdl_d I c X R) : Wf_rel_d X R := by
  haveₛ⟨_,L,A,p,H,S,q,d,N,W,_,system,elementary,limit,target,well⟩ := wf
  haveₛ⟨j,map,_⟩ := it_stage_limit_l via []
  exact wf_of_map_l hZF well (fn0_of_function_l (ZF.modelsKP hZF) map.1.1)
    (fun a b x y ab ax by' => (map.relation_l I hZF hw model target ax by').mp ab)

/-- ω 长原图的每条共尾枝含有根；非良基根因而不可能有良基共尾枝。 -/
theoremₛ It_wf_branch_d.root_wf_l
    {ω T Q G B o c X R}
    (wf : It_wf_branch_d hZF ω ω T Q G B) (hw)
    (diagram : It_diagram_d I ω ω T Q G) (empty : ∀ x, ¬ M.mem x o)
    (node : Rd_entry_d o c Q) (model) : Wf_rel_d X R := by
  have ho := num_mem_l hZF.1 hw (show Num_d 0 o from empty)
  haveₛ⟨j, hj, eq | _⟩ := wf.1.cofinal o ho
  · balance [wf.node_wf_l]
  · balance [wf.node_wf_l, wf.1.down, diagram.order.root_l, wf.1.subset]

end

/-! ## 共尾 ω 树枝的实际相邻结点列

每一步取分支上严格较大的最小结点，以 ZF 的确定迭代构造内部 ω 列。
最小性保证相邻项确实是树前驱，因而不会跳过恢复图的一点扩张。
-/
section
variable {M : Structure.{u}}

private set_predicate It_mem_rel_d / it_mem_rel_m (x y) in M := ⟪x ∈ y⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

theoremₛ It_pred_d.unique_l {ω T i j y} (order : It_order_d ω T)
    (h : It_pred_d T i y) (g : It_pred_d T j y) (hy : M.mem y ω) : i = j := by
  have ij := ((g.2 i).mp ((h.2 i).mpr (Or.inr (order.refl i (order.ordinal.transitive y hy i h.1))))).elim
    (fun eq => (KP.mem_irrefl_d (ZF.modelsKP hZF) y (eq ▸ h.1)).elim) id
  have ji := ((h.2 j).mp ((g.2 j).mpr (Or.inr (order.refl j (order.ordinal.transitive y hy j g.1))))).elim
    (fun eq => (KP.mem_irrefl_d (ZF.modelsKP hZF) y (eq ▸ g.1)).elim) id
  rcases order.forward i j ij with eq | lt
  · exact eq
  · rcases order.forward j i ji with eq | gt
    · exact eq.symm
    · exact (KP.mem_irrefl_d (ZF.modelsKP hZF) i ((order.ordinal.mem (order.bound j i ji).2).transitive j gt i lt)).elim

theoremₛ It_branch_d.successor_sequence_l {ω T B z} (hw : M.IsOmega ω)
    (order) (branch : It_branch_d ω T B) (hz : M.mem z B) :
    ∃ F, Fn0_d ω B F ∧ (∀ e, (∀ x, ¬ M.mem x e) → Rd_entry_d e z F) ∧
      (∀ i j x y, M.SuccessorOf j i → Rd_entry_d i x F → Rd_entry_d j y F → It_pred_d T x y) ∧
      ∀ i x, Rd_entry_d i x F → z = x ∨ M.mem z x := by
  have ord := hw.isOrdinal (ZF.modelsKP hZF)
  have next x (hx : M.mem x B) : ∃ y, M.mem y B ∧ M.mem x y := by
    haveₛ⟨j, succ, hj⟩ := hw.1.2 x (branch.subset x hx)
    haveₛ⟨y, hy, le⟩ := branch.cofinal j hj
    exact ⟨y, hy, le.elim (fun eq => eq ▸ succ.predecessor_mem)
      (fun h => (ord.mem (branch.subset y hy)).transitive j h x succ.predecessor_mem)⟩
  have least x (hx : M.mem x B) : ∃ y, M.mem y B ∧ M.mem x y ∧ ∀ v, M.mem v B → M.mem x v → M.MemberSubset y v := by
    letₛ C := ⟪v ∈ B | x ∈ v⟫ with read
    haveₛ⟨y, hy, hxy⟩ := next x hx
    haveₛ⟨v, hv, min⟩ := ord.wellOrder.least C (fun v h => branch.subset v ((read v).mp h).1)
      ⟨y, (read y).mpr ⟨hy, hxy⟩⟩
    refine ⟨v, ⟨((read v).mp hv).1, ((read v).mp hv).2, fun w hw xw => ?_⟩⟩
    rcases min w ((read w).mpr ⟨hw, xw⟩) with eq | lt
    · exact fun a ha => (eq a).mp ha
    · exact (ord.mem (branch.subset w hw)).transitive v lt
  letₛ G := ⟪x ∈ B ↦ y ∈ B | y ∈ B ∧ x ∈ y ∧ ∀ v ∈ B, x ∈ v → y ⊆ v⟫ using I with gf, gs
  · exact least
  · intro x _ y v hy hv
    exact hZF.1.eq_of_same_members y v (fun a => ⟨hy.2.2 v hv.1 hv.2.1 a, hv.2.2 y hy.1 hy.2.1 a⟩)
  haveₛ⟨F, ff, first, steps⟩ := ZFC.iterate_l I hZF hw gf hz
  have step i j x y (succ : M.SuccessorOf j i) (hx : Rd_entry_d i x F) (hy : Rd_entry_d j y F) :=
    ((gs x y).mp (steps i j x y succ hx hy)).2
  have pred i j x y (succ : M.SuccessorOf j i) (hx : Rd_entry_d i x F) (hy : Rd_entry_d j y F) : It_pred_d T x y := by
    haveₛ⟨hyB, xy, least⟩ := step via []
    haveₛ⟨l, _, yl⟩ := hw.exists_predecessor_of_mem_of_nonempty hZF (branch.subset y hyB) ⟨x, xy⟩
    haveₛ⟨k, pk⟩ := order.predecessor l y (branch.subset y hyB) yl
    haveₛ xyT := branch.forward_l via [ff.output_mem_of_pairMember hx, Or.inr xy]
    have xk := ((pk.2 x).mp xyT).elim (fun eq => (KP.mem_irrefl_d (ZF.modelsKP hZF) y (eq ▸ xy)).elim) id
    rcases order.forward x k xk with eq | xk
    · exact eq.symm ▸ pk
    · have ky := (pk.2 k).mpr (Or.inr (order.refl k (ord.transitive y (branch.subset y hyB) k pk.1)))
      exact (KP.mem_irrefl_d (ZF.modelsKP hZF) k (least k (branch.down k y ky hyB) xk k pk.1)).elim
  let η : Env M 0 := ⟨Fin.elim0, fun _ => F⟩
  let ψ : BinarySchema 0 := { code := closedₛ it_mem_rel_m (.bound 1) .newest }
  have mread x y : ψ.denote η x y ↔ M.mem x y := readₛ it_mem_rel_sat_l ((η.push x).push y) ..
  have inc := ZF.rel_chain_l I hZF ψ η hw ff
    (fun x y z _ _ hz xy yz =>
      (ord.mem (branch.subset z hz)).transitive y ((mread y z).mp yz) x ((mread x y).mp xy))
    (fun i j x y succ hx hy => (mread x y).mpr (step i j x y succ hx hy).2.1)
  haveₛ⟨e, empty, he⟩ := hw.1.1
  refine ⟨F, fn0_of_function_l (ZF.modelsKP hZF) ff, first, pred, fun i x hx => ?_⟩
  rcases ord.wellOrder.linear.compare e he i (by chaseₛ) with eq | lt | gt
  · have eq := hZF.1.eq_of_same_members e i eq
    exact Or.inl (ff.1.2 i z x (eq ▸ first e empty) hx)
  · exact Or.inr ((mread z x).mp (inc e i z x lt (first e empty) hx))
  · exact (empty i gt).elim

end

/-! ## 相邻节点列精确枚举枝的整个尾段

内部成员归纳回溯真实树前驱；相同枝上同一个父节点的直接后继唯一。
因此相邻节点递归不会遗漏尾段中的非标准内部有限节点。
-/
section
variable {M : Structure.{u}}

section
variable (hE : Extensional M)

private set_predicate It_succ_range_d / it_succ_range_m (B z F y) in M using hE :=
  ⟪y ∈ B → (Formula.satisfies_extensionalEq_iff_eq(z, y) ∨ z ∈ y) → ∃ i, rd_entry0_sat_l(i, y, F)⟫

end

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

theoremₛ It_branch_d.child_unique_l {ω T B k x y} (order : It_order_d ω T)
    (branch : It_branch_d ω T B) (hx : M.mem x B) (hy : M.mem y B)
    (px : It_pred_d T k x) (py : It_pred_d T k y) : x = y := by
  have no a (ha : M.mem a ω) (ka : M.mem k a) (ak : Rd_entry_d a k T) : False := by
    rcases order.forward a k ak with eq | lt
    · exact KP.mem_irrefl_d (ZF.modelsKP hZF) a (eq.symm ▸ ka)
    · exact KP.mem_irrefl_d (ZF.modelsKP hZF) a ((order.ordinal.mem ha).transitive k ka a lt)
  rcases branch.chain x y hx hy with xy | yx
  · exact ((py.2 x).mp xy).elim id (fun h => (no x (branch.subset x hx) px.1 h).elim)
  · exact ((px.2 y).mp yx).elim Eq.symm (fun h => (no y (branch.subset y hy) py.1 h).elim)

theoremₛ It_branch_d.successor_range_l {ω T B z F} (hw : M.IsOmega ω)
    (order branch) (hz : M.mem z B)
    (fn : Fn0_d ω B F) (first : ∀ e, (∀ x, ¬ M.mem x e) → Rd_entry_d e z F)
    (step : ∀ i j x y, M.SuccessorOf j i → Rd_entry_d i x F → Rd_entry_d j y F → It_pred_d T x y) :
    ∀ y, M.mem y B → (z = y ∨ M.mem z y) → ∃ i, Rd_entry_d i y F := by
  let ρ : Env M 3 := ⟨fun i => [B,z,F].get i,fun _ => F⟩
  let φ : UnarySchema 3 := { code := closedₛ set! (y B z F) ⟪⌜it_succ_range_m⌝ₚ(B, z, F, y)⟫ }
  have sat y : φ.denote ρ y ↔ It_succ_range_d B z F y :=
    readₛ it_succ_range_sat_l hZF.1 (ρ.push y) ..
  intro y
  apply (sat y).mp (ZF.mem_ind_l M hZF I φ ρ ?_ y)
  intro y ih
  apply (sat y).mpr
  intro hy lower
  rcases lower with eq | zy
  · haveₛ⟨e,empty,_⟩ := hw.1.1
    balance via []
  · haveₛ⟨n,_,succ⟩ := hw.exists_predecessor_of_mem_of_nonempty hZF (branch.subset y hy) ⟨z,zy⟩
    haveₛ⟨k,pred⟩ := order.predecessor n y (branch.subset y hy) succ
    have hk := order.ordinal.transitive y (branch.subset y hy) k pred.1
    have kb := branch.down k y ((pred.2 k).mpr (Or.inr (order.refl k hk))) hy
    have zk : Rd_entry_d z k T := ((pred.2 z).mp (branch.forward_l order hz hy (Or.inr zy))).elim
      (fun eq => (KP.mem_irrefl_d (ZF.modelsKP hZF) y (eq ▸ zy)).elim) id
    haveₛ⟨i,ik⟩ := (sat k).mp (ih k pred.1) kb (order.forward z k zk)
    haveₛ⟨j,next,hj⟩ := hw.1.2 i (fn.bound_l ik).1
    chaseₛ [fn] at j as ⟨w,hw,iw⟩
    have eq := branch.child_unique_l hZF order hw hy (fillₛ step via []) pred
    balance via []

end

/-! ## 两条不同共尾枝最终分离

在任意给定有限界之后，另一条枝仍有不在当前枝中的节点。
档案的节点谓词只读实际行码的首坐标，不依赖余下记录的元数。
-/
section
variable {M : Structure.{u}}

noncomputable def Tg_odd_node_d (H y : M.Domain) : Prop := ∃ n r t, Rd_entry_d n r H ∧ KPair_d M r y t
noncomputable def Tg_odd_cofinal_d (ω b H : M.Domain) : Prop := ∀ i, M.mem i ω →
  ∃ j, M.mem j b ∧ (i = j ∨ M.mem i j) ∧ Tg_odd_node_d H j

theoremₛ It_branch_d.separate_l (hE : Extensional M) {ω T B b α}
    (order : It_order_d ω T) (branch : It_branch_d ω T b) (other : It_branch_d ω T B)
    (ne : b ≠ B) (hα : M.mem α ω) : ∀ i, M.mem i ω →
      ∃ y, M.mem y b ∧ (i = y ∨ M.mem i y) ∧ ¬ M.mem y B ∧ ¬ M.mem y α := by
  classical
  have ord := order.ordinal
  have ir x hx := ord.wellOrder.linear.irrefl x hx
  have different : ∃ x, M.mem x b ∧ ¬ M.mem x B := by
    apply Classical.byContradiction
    intro no
    have sub x (hx : M.mem x b) : M.mem x B := Classical.byContradiction (fun h => no ⟨x,hx,h⟩)
    apply ne (hE.eq_of_same_members b B fun x => ⟨sub x,fun hx => ?_⟩)
    haveₛ⟨y, hy, xy⟩ := branch.cofinal x (other.subset x hx)
    exact branch.down x y (other.forward_l order hx (sub y hy) xy) hy
  haveₛ⟨x,hx,hxn⟩ := different
  have upper a d (ha : M.mem a ω) (hd : M.mem d ω) :
      ∃ z, M.mem z ω ∧ M.MemberSubset a z ∧ M.MemberSubset d z := by
    rcases ord.wellOrder.linear.compare a ha d hd with eq | lt | gt
    · exact ⟨d,hd,fun y hy => (eq y).mp hy,fun _ h => h⟩
    · exact ⟨d,hd,(ord.mem hd).transitive a lt,fun _ h => h⟩
    · exact ⟨a,ha,fun _ h => h,(ord.mem ha).transitive d gt⟩
  have le {a d} (ha : M.mem a ω) (hd : M.mem d ω) (sub : M.MemberSubset a d) : a = d ∨ M.mem a d := by
    rcases ord.wellOrder.linear.compare a ha d hd with eq | lt | gt
    · exact Or.inl (hE.eq_of_same_members a d eq)
    · exact Or.inr lt
    · exact (ir d hd (sub d gt)).elim
  intro i hi
  haveₛ⟨z,hz,az,xz⟩ := upper α x hα (branch.subset x hx)
  haveₛ⟨m,hm,zm,im⟩ := upper z i hz hi
  haveₛ⟨y,hy,my⟩ := branch.cofinal m hm
  have hyω := branch.subset y hy
  have mysub : M.MemberSubset m y := my.elim (fun eq => eq ▸ fun _ h => h)
    (fun lt => (ord.mem hyω).transitive m lt)
  have iy := le hi hyω (fun a h => mysub a (im a h))
  have xy := le (branch.subset x hx) hyω (fun a h => mysub a (zm a (xz a h)))
  exact ⟨y,hy,iy,fun h => hxn (other.down x y (branch.forward_l order hx hy xy) h),
    fun h => ir y hyω (mysub y (zm y (az y h)))⟩

end
end YesMetaZFC.SetTheory.LargeCardinal
