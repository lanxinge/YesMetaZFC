import YesMetaZFC.SetTheory.Pmax.Condition.OrderTransport
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryContinuity

/-! # 加强模型内部收集整个末像历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 线性历史有末阶段时，每个阶段都有通向末阶段的边。 -/
theorem co_stage_last_l (hE : Extensional M) {α T l i : M.Domain} (ord : It_order_d α T)
    (hα : M.SuccessorOf α l) (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (iα : M.mem i α) : Rd_entry_d i l T := by
  rcases (hα i).mp iα with il | eq
  · exact linear i l hα.predecessor_mem il
  · exact (hE.eq_of_same_members i l eq).symm ▸ ord.refl l hα.predecessor_mem

/-- 在传递源内给有限族取共同上界，每个参数本身及其成员都落在界中。 -/
theorem co_finite_inside_l {𝒞 : OrderedPairConvention} {I : 𝒞.Interpretation M} {c E R}
    (tr : M.TransitiveSet E) (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    {n} (u : Fin n → {x // M.mem x E}) :
    ∃ T, M.mem T E ∧ ∀ i, M.MemberSubset (u i).val T ∧ M.mem (u i).val T := by
  let mem := smem_member_l I src.1 src.2
  obtain_dep ⟨T,cover⟩ := kp_finite_cover_l k (List.ofFn u)
  refine ⟨T.val,T.property,fun i => ?_⟩
  have h := cover (u i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
  refine ⟨fun x hx => ?_,(mem (u i) T).mp h.2⟩
  let y : {x // M.mem x E} := ⟨x,tr _ (u i).property x hx⟩
  exact (mem y T).mp (h.1 y ((mem y (u i)).mpr hx))

section
variable (K : M.Models KP)

/-- 第 i 行的值只查阅更早的末像成员。后继用临界点求值，极限取并。 -/
set_predicate Co_range_value_d / co_range_value_m (W Θ z B G i y) in M using K, K.1 :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ y ∈ B) ∨
    (∃ j ∈ i, KP.succ0_sat_l(i,j) ∧ ∃ κ ∈ Θ,
      (∀ x ∈ Θ, x ∈ κ ↔ rd_entry0_sat_l(j,x,G)) ∧
      ∃ f ∈ W, rd_entry0_sat_l(j,f,G) ∧ (∃ A ∈ W, fn0_sat_l(Θ,A,f)) ∧ rd_entry0_sat_l(κ,y,f)) ∨
    (KP.limit0_sat_l(i) ∧ ∃ j ∈ i, rd_entry0_sat_l(j,y,G))⟫

theoremₛ co_range_value_delta_l {n} (W Θ z B G i y : Term n) :
    (co_range_value_m W Θ z B G i y).IsDelta0 :=
  .disj (.conj (.atom ..) (.mem ..)) (.disj
    (.existsMem _ (.conj (KP.succ0_delta_l ..) (.existsMem _
      (.conj (.forallMem _ (.iff (.mem ..) (rd_entry0_delta_l ..)))
        (.existsMem _ (.conj (rd_entry0_delta_l ..)
          (.conj (.existsMem _ (fn0_delta_l ..)) (rd_entry0_delta_l ..))))))))
    (.conj (KP.limit0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..))))

/-- 历史表用 `(i,y)` 记录 y 属于第 i 个末像，所有检查都有界。 -/
set_predicate Co_range_prefix_d / co_range_prefix_m (W Θ z B α G) in M using K, K.1 :=
  ⟪(∀ p ∈ G, ∃ i ∈ α, ∃ y ∈ W, kpair0_sat_l(p,i,y)) ∧
    ∀ i ∈ α, ∀ y ∈ W, rd_entry0_sat_l(i,y,G) ↔ Co_range_value_d(W,Θ,z,B,G,i,y)⟫

theoremₛ co_range_prefix_delta_l {n} (W Θ z B α G : Term n) :
    (co_range_prefix_m W Θ z B α G).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (co_range_value_delta_l ..))))

private theoremₛ co_range_value_congr_l {W Θ z B G H i y}
    (sub : M.MemberSubset Θ W) (yW : M.mem y W)
    (past : ∀ j, M.mem j i → ∀ x, M.mem x W → (Rd_entry_d j x G ↔ Rd_entry_d j x H)) :
    Co_range_value_d W Θ z B G i y ↔ Co_range_value_d W Θ z B H i y :=
  or_congr Iff.rfl (or_congr (exists_congr fun j => and_congr_right fun ji =>
    and_congr_right fun _ => exists_congr fun _ => and_congr_right fun _ =>
      and_congr (forall_congr' fun x => forall_congr' fun xΘ => iff_congr Iff.rfl (past j ji x (sub x xΘ)))
        (exists_congr fun f => and_congr_right fun fW => and_congr (past j ji f fW) Iff.rfl))
    (and_congr_right fun _ => exists_congr fun j => and_congr_right fun ji => past j ji y yW))

end

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 两份用同一根和末载体验证的前缀在其公共阶段逐项相同。 -/
private theoremₛ co_range_prefix_agree_l (K : M.Models KP) {W Θ z B α β G H}
    (sub : M.MemberSubset Θ W) (ob : M.IsOrdinal β) (ba : M.MemberSubset β α)
    (g : Co_range_prefix_d W Θ z B β G) (h : Co_range_prefix_d W Θ z B α H) :
    ∀ i, M.mem i β → ∀ y, M.mem y W → (Rd_entry_d i y G ↔ Rd_entry_d i y H) := by
  -- 若有分歧，最小的分歧阶段之前各行均相同，因而这一行也相同。
  letₛ D := ⟪j ∈ β | ¬ (∀ x ∈ W, rd_entry0_sat_l(j,x,G) ↔ rd_entry0_sat_l(j,x,H))⟫ via₀ K
  intro i iβ
  apply Classical.byContradiction
  intro bad
  obtain_dep ⟨j,jD,least⟩ := KP.mem_minimal_exists_d K ⟨i,(hD i).mpr ⟨iβ,bad⟩⟩
  obtain ⟨jβ,no⟩ := (hD j).mp jD
  have past t (tj : M.mem t j) : ∀ x, M.mem x W → (Rd_entry_d t x G ↔ Rd_entry_d t x H) :=
    Classical.byContradiction fun h => least t ((hD t).mpr ⟨ob.transitive j jβ t tj,h⟩) tj
  exact no fun y yW => (g.2 j jβ y yW).trans
    ((co_range_value_congr_l sub yW past).trans (h.2 j (ba j jβ) y yW).symm)

/-- 在传递 KP 模型里对两个已知载体的积作有界分离。
    有序对编码只在此处处理，后续直接使用两个坐标。 -/
theoremₛ co_bounded_graph_inside_l {c E R D U}
    (tr : M.TransitiveSet E) (src : Smem_d I c E R)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (dE : M.mem D E) (uE : M.mem U E)
    {n} (φ : Delta0BinarySchema n) (ρ : Env M n) (params : ∀ i, M.mem (ρ.bound i) E) :
    ∃ J, M.mem J E ∧ M.IsSetRelation I J ∧
      ∀ x y, Rd_entry_d x y J ↔ M.mem x D ∧ M.mem y U ∧ φ.toBinarySchema.denote ρ x y := by
  -- 先在共同界内读二元公式，再把分离限制在确切的矩形 D × U 上。
  let w : Fin 2 → {x // M.mem x E} := Fin.cases ⟨D,dE⟩ (fun _ => ⟨U,uE⟩)
  obtain_dep ⟨B,bE,cover⟩ := co_finite_inside_l tr src k w
  obtain_dep ⟨P,pE,prod⟩ := (il_kp_rudimentary_l Z src tr k).exists_l kp .prod dE uE uE
  obtain_dep ⟨J,jE,cut⟩ := il_delta_separate_l Z src tr k (rw_slice_s φ) (ρ.push B) (Fin.cases bE params) pE
  have sat := rw_slice_sat_l Z.1 φ ρ B
  refine ⟨J,jE,fun p pj => ?_,fun x y => ⟨?_,?_⟩⟩
  · obtain_dep ⟨x,y,_,_,xy⟩ := (prod p).mp ((cut p).mp pj).1
    exact ⟨x,y,xy⟩
  · rintro ⟨p,pair,pj⟩
    obtain_dep ⟨pu,h⟩ := (cut p).mp pj
    obtain_dep ⟨u,v,ud,vu,uv⟩ := (prod p).mp pu
    obtain_dep ⟨a,_,b,_,ab,ok⟩ := (sat p).mp h
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M uv pair
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M ab uv
    exact ⟨ud,vu,ok⟩
  · rintro ⟨xd,yu,ok⟩
    obtain_dep ⟨p,pair⟩ := (I).total x y
    exact ⟨p,pair,(cut p).mpr ⟨(prod p).mpr ⟨x,y,xd,yu,pair⟩,
      (sat p).mpr ⟨x,(cover 0).1 x xd,y,(cover 1).1 y yu,pair,ok⟩⟩⟩

/-- 只要根像、末载体和阶段序数在加强模型中，实际验证过的全部末像历史也在其中。
    每一轮对严格前缀做有界收集，再在同一阶段与末载体的乘积上分离。
    收集对象是关系图，无需加强模型对末载体拥有幂集。 -/
theoremₛ co_range_history_inside_l {W Θ z B α H e E L}
    (ord : M.IsOrdinal α) (sub)
    (whole : Co_range_prefix_d W Θ z B α H)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (wE : M.mem W E) (θE : M.mem Θ E) (zE : M.mem z E) (bE : M.mem B E) (αE : M.mem α E) :
    M.mem H E := by
  let ρ : Env M 4 := ⟨fun i => [W,Θ,z,B].get i,fun _ => z⟩
  let ψ : Delta0BinarySchema 4 := {
    code := closedₛ co_range_prefix_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ co_range_prefix_delta_l .. }
  have native i g : ψ.toBinarySchema.denote ρ i g ↔ Co_range_prefix_d W Θ z B i g :=
    readₛ co_range_prefix_sat_l kp ..
  have params : ∀ n, M.mem (ρ.bound n) E :=
    Fin.cases wE (Fin.cases θE (Fin.cases zE (Fin.cases bE (fun n => Fin.elim0 n))))
  -- 取最小的缺失阶段；分离在背景进行，不要求 E 内部有前缀的幂集。
  have all : ∃ F, M.mem F E ∧ Co_range_prefix_d W Θ z B α F := by
    letₛ D := ⟪i ∈ α ∪ {α} | ¬ (∃ g ∈ E, Co_range_prefix_d(W,Θ,z,B,i,g))⟫
    apply Classical.byContradiction
    intro missing
    obtain_dep ⟨i,hi,minimal⟩ := KP.mem_minimal_exists_d kp ⟨α,(hD α).mpr ⟨.inr rfl,missing⟩⟩
    obtain ⟨bound,no⟩ := (hD i).mp hi
    have ⟨oi,iα,iE⟩ : M.IsOrdinal i ∧ M.MemberSubset i α ∧ M.mem i E := by
      rcases bound with hi | rfl
      · exact ⟨ord.mem hi,ord.transitive i hi,trE α αE i hi⟩
      · exact ⟨ord,fun _ h => h,αE⟩
    apply no
    -- 在 E 内只收集严格前缀；所收集的表不要求已经等于外层表。
    obtain_dep ⟨U,uE,collect⟩ := il_delta_collect_l Z srcE trE kE ψ ρ params iE (fun j ji => by
      apply Classical.byContradiction
      intro miss
      exact minimal j ((hD j).mpr ⟨.inl (iα j ji),fun ⟨g,gE,h⟩ => miss ⟨g,gE,(native j g).mpr h⟩⟩) ji)
    let δ : Delta0BinarySchema 5 := {
      code := closedₛ Formula.existsMem (.bound 2)
        (.conj (co_range_prefix_m (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 2) .newest)
          (co_range_value_m (.bound 4) (.bound 5) (.bound 6) (.bound 7) .newest (.bound 2) (.bound 1)))
      delta0 := deltaₛ .existsMem _ (.conj (co_range_prefix_delta_l ..) (co_range_value_delta_l ..)) }
    have read j y : δ.toBinarySchema.denote (ρ.push U) j y ↔
        ∃ g, M.mem g U ∧ Co_range_prefix_d W Θ z B j g ∧ Co_range_value_d W Θ z B g j y := by
      simp only [δ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
        co_range_prefix_sat_l kp,co_range_value_sat_l kp]
      rfl
    obtain_dep ⟨F,fE,rel,graph⟩ := co_bounded_graph_inside_l Z trE srcE kE iE wE δ (ρ.push U)
      (Fin.cases uE params)
    have val {j g y} (ji : M.mem j i) (yW : M.mem y W) (h : Co_range_prefix_d W Θ z B j g) :
        Co_range_value_d W Θ z B g j y ↔ Rd_entry_d j y H :=
      (co_range_value_congr_l sub yW (co_range_prefix_agree_l kp sub (oi.mem ji)
        (ord.transitive j (iα j ji)) h whole)).trans (whole.2 j (iα j ji) y yW).symm
    have agrees j (ji : M.mem j i) y (yW : M.mem y W) : Rd_entry_d j y F ↔ Rd_entry_d j y H := by
      refine (graph j y).trans ⟨?_,?_⟩
      · rintro ⟨_,_,ok⟩
        obtain_dep ⟨g,_,h,hv⟩ := (read j y).mp ok
        exact (val ji yW h).mp hv
      · intro jy
        obtain_dep ⟨g,gU,hg⟩ := collect j ji
        have h := (native j g).mp hg
        exact ⟨ji,yW,(read j y).mpr ⟨g,gU,h,(val ji yW h).mpr jy⟩⟩
    refine ⟨F,fE,fun p pF => ?_,fun j ji y yW => ?_⟩
    · obtain_dep ⟨j,y,code⟩ := rel p pF
      have h := (graph j y).mp ⟨p,code,pF⟩
      exact ⟨j,h.1,y,h.2.1,code⟩
    · exact (agrees j ji y yW).trans ((whole.2 j (iα j ji) y yW).trans
        (co_range_value_congr_l sub yW (fun t tj => agrees t (oi.transitive j ji t tj))).symm)
  obtain_dep ⟨F,fE,h⟩ := all
  have agrees := co_range_prefix_agree_l kp sub ord (fun _ x => x) h whole
  -- 公共阶段上的逐点一致性经有序对编码的唯一性升为表的相等。
  have eq : F = H := Z.1.eq_of_same_members F H fun p => ⟨fun pF => by
    obtain_dep ⟨j,jα,y,yW,jy⟩ := h.1 p pF
    obtain_dep ⟨q,qjy,qH⟩ := (agrees j jα y yW).mp ⟨p,jy,pF⟩
    exact kpair_unique_l M Z.1 qjy jy ▸ qH,fun pH => by
    obtain_dep ⟨j,jα,y,yW,jy⟩ := whole.1 p pH
    obtain_dep ⟨q,qjy,qF⟩ := (agrees j jα y yW).mpr ⟨p,jy,pH⟩
    exact kpair_unique_l M Z.1 qjy jy ▸ qF⟩
  exact eq ▸ fE

/-- 固定末腿以后，一行的存在量词只剩该腿的原像坐标。 -/
private theorem co_stage_entry_l {ω α T Q G i l f A : M.Domain}
    (diag : It_diagram_d I ω α T Q G)
    (read : ∀ j y, Rd_entry_d j y A ↔ M.mem j α ∧ ∃ g x, It_map_d G j l g ∧ Rd_entry_d x y g)
    (hf : It_map_d G i l f) (y : M.Domain) :
    Rd_entry_d i y A ↔ ∃ x, Rd_entry_d x y f := by
  refine (read i y).trans ⟨?_,fun ⟨x,xy⟩ => ⟨(diag.order.bound i l (diag.map_bound_l Z hf)).1,f,x,hf,xy⟩⟩
  rintro ⟨_,g,x,hg,xy⟩
  exact ⟨x,diag.map_unique_l Z hg hf ▸ xy⟩

/-- 从一份实际传递迭代和原根末箭头，在加强模型内得到全长末像表。 -/
theoremₛ co_strength_range_history_l {ω α T Q G z c X R κ J P H l b W V j Θ e E L}
    (hw : M.IsOmega ω) (diag : It_diagram_d I ω α T Q G) (hα : M.SuccessorOf α l)
    (linear : ∀ i j, M.mem j α → M.mem i j → Rd_entry_d i j T)
    (zero : ∀ x, ¬ M.mem x z) (zc : Rd_entry_d z c Q) (root : Co_row_d Z ω c X R κ J P)
    (stage : ∀ i, M.mem i α → ∃ c X R, Rd_entry_d i c Q ∧ M.TransitiveSet X ∧ Smem_d I c X R)
    (steps : Il_input_successors_d Z ω α Q G z κ J H) (limits : Il_input_limits_d Z α Q G)
    (lb : Rd_entry_d l b Q) (trW : M.TransitiveSet W) (last : Smem_d I b W V)
    (zj : It_map_d G z l j) (κΘ : Rd_entry_d κ Θ j)
    (trE srcE kE wE) (jE : M.mem j E) :
    M.mem α E ∧ ∃ A, M.mem A E ∧ ∀ i y, Rd_entry_d i y A ↔
      M.mem i α ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f := by
  have lα := hα.predecessor_mem
  have zα := (diag.model_domain z).mpr ⟨c,zc⟩
  have oα := diag.order.ordinal
  have jm := diag.elementary z l j c X R b W V zj zc lb root.model.1 last.1
  have θW := jm.1.1.output_mem_of_pairMember κΘ
  have tailOf {i} (iα : M.mem i α) := diag.map_l Z (co_stage_last_l Z.1 diag.order hα linear iα)
  have inLast {i f x y} (iα : M.mem i α) (hf : It_map_d G i l f) (hy : Rd_entry_d x y f) : M.mem y W := by
    obtain_dep ⟨d,D,S,id,sd⟩ := diag.model_l Z iα
    exact (diag.elementary i l f d D S b W V hf id lb sd last.1).1.1.output_mem_of_pairMember hy
  obtain_dep ⟨B,rb⟩ := rd_fun_exists_l kp .range j j j
  letₛ A := ⟪p ∈ α ×ₖ W |
    ∃ i ∈ α, ∃ y ∈ W, KPair_d(p, i, y) ∧ ∃ f x, It_map_d(G, i, l, f) ∧ rd_entry0_sat_l(x, y, f)⟫
  have read i y : Rd_entry_d i y A ↔ M.mem i α ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f := by
    constructor
    · rintro ⟨p,hp,pA⟩
      obtain_dep ⟨i',i'α,y',_,code,hit⟩ := ((hA p).mp pA).2
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M code hp
      exact ⟨i'α,hit⟩
    · rintro ⟨iα,f,x,hf,xy⟩
      obtain_dep ⟨p,hp⟩ := (I).total i y
      have yW := inLast iα hf xy
      exact ⟨p,hp,(hA p).mpr ⟨⟨i,iα,y,yW,hp⟩,i,iα,y,yW,hp,f,x,hf,xy⟩⟩
  have atTail {i f} (hf : It_map_d G i l f) := co_stage_entry_l Z diag read hf
  have base y : Rd_entry_d z y A ↔ M.mem y B := (atTail zj y).trans (rb y).symm
  have limit {i} (iα : M.mem i α) (lim : M.IsLimitOrdinal i) y :
      Rd_entry_d i y A ↔ ∃ t, M.mem t i ∧ Rd_entry_d t y A := by
    obtain_dep ⟨d,D,S,id,sd⟩ := diag.model_l Z iα
    obtain_dep ⟨f,hf⟩ := tailOf iα
    exact (atTail hf y).trans ((co_strength_limit_image_l Z diag linear limits iα lim id sd lb last.1 hf y).trans
      (exists_congr fun t => and_congr_right fun ti =>
        (and_iff_right (oα.transitive i iα t ti)).symm.trans (read t y).symm))
  obtain_dep ⟨F,inc,trace,fix⟩ := co_history_regular_l Z hw diag linear zero zc root stage steps limits
  have lΘ := (trace l Θ).mpr ⟨lα,j,zj,κΘ⟩
  have Θord := inc.1.2 l lα Θ lΘ
  have successor {i t} (iα : M.mem i α) (si : M.SuccessorOf i t) y :
      Rd_entry_d i y A ↔ ∃ u, M.mem u Θ ∧ (∀ x, M.mem x Θ → (M.mem x u ↔ Rd_entry_d t x A)) ∧
        ∃ f, M.mem f W ∧ Rd_entry_d t f A ∧ (∃ B, M.mem B W ∧ Fn0_d Θ B f) ∧ Rd_entry_d u y f := by
    have ti := si.predecessor_mem
    have tα := oα.transitive i iα t ti
    obtain_dep ⟨d,D,S,td,trD,sd⟩ := stage t tα
    obtain_dep ⟨a,Y,T',ia,trY,sy⟩ := stage i iα
    obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear zero zα tα
    obtain_dep ⟨u,J',P',κu,jJ,pP,row⟩ := root.image_l Z hw trD sd
      (diag.elementary z t p c X R d D S zp zc td root.model.1 sd.1)
    obtain_dep ⟨g,tg⟩ := diag.map_l Z (linear t i iα ti)
    obtain_dep ⟨r,tr⟩ := tailOf tα
    obtain_dep ⟨s,is⟩ := tailOf iα
    have tm := diag.elementary t l r d D S b W V tr td lb sd.1 last.1
    have sm := diag.elementary i l s a Y T' b W V is ia lb sy.1 last.1
    have gm := diag.elementary t i g d D S a Y T' tg td ia sd.1 sy.1
    have comp : It_comp_d g s r := (il_comp0_iff_l kp
        (fn0_of_function_l kp gm.1.1) (fn0_of_function_l kp sm.1.1)).mp
      ⟨fn0_of_function_l kp tm.1.1,fun x hx => by
        obtain_dep ⟨v,hv,xv⟩ := gm.1.1.2.2 x hx
        obtain_dep ⟨w,hw,vw⟩ := sm.1.1.2.2 v hv
        exact ⟨v,hv,w,hw,xv,vw,diag.comp t i l g s r tg is tr x v w xv vw⟩⟩
    have ut := (trace t u).mpr ⟨tα,p,zp,κu⟩
    -- 后继临界点严格增长，因此从新行到末行的尾腿固定旧临界点 u。
    obtain_dep ⟨U,_,step⟩ := steps.2 i t iα si
    have cert := step p u J' d D S a Y T' g zp κu jJ td sd.1 ia sy.1 tg
    obtain_dep ⟨_,_,_,v,_,_,_,vi,_,lt,_⟩ :=
      co_history_successor_data_l Z hw diag zc root stage steps trace si tg ut
    have us := fix i l s v u is vi lt
    obtain_dep ⟨w,_,uw⟩ := tm.1.1.2.2 u row.kappa_mem
    have uΘ : Rd_entry_d u Θ r := (jm.1.1.1.2 κ w Θ (diag.comp z t l p r j zp tr zj κ u w κu uw) κΘ) ▸ uw
    obtain_dep ⟨C,rC⟩ := rd_fun_exists_l kp .range r r r
    obtain_dep ⟨V',sV⟩ := rd_fun_exists_l kp .range s s s
    obtain_dep ⟨ltΘ,initial,eval⟩ := co_strength_image_next_l Z hw row trY sy cert trW last sm us comp uΘ
      (fun x xu => fix t l r u x tr ut xu) rC sV
    have prev x := (rC x).trans (atTail tr x).symm
    have initial' x (xΘ : M.mem x Θ) := (initial x).trans ((and_iff_left xΘ).trans (prev x))
    have funVal : Rd_entry_d i y A ↔ ∃ f, M.mem f W ∧ Rd_entry_d t f A ∧
        (∃ B, M.mem B W ∧ Fn0_d Θ B f) ∧ Rd_entry_d u y f := by
      refine (atTail is y).trans ((sV y).symm.trans ((eval y).trans (exists_congr fun f => ?_)))
      exact ⟨fun ⟨fC,⟨fW,fn⟩,fy⟩ => ⟨fW,(prev f).mp fC,fn,fy⟩,
        fun ⟨fW,tf,fn,fy⟩ => ⟨(prev f).mpr tf,⟨fW,fn⟩,fy⟩⟩
    refine ⟨fun h => ⟨u,ltΘ,initial',funVal.mp h⟩,?_⟩
    rintro ⟨x,xΘ,h,ev⟩
    have agree z (zΘ : M.mem z Θ) := (h z zΘ).trans (initial' z zΘ).symm
    have eq : x = u := Z.1.eq_of_same_members x u fun z =>
      ⟨fun zx => (agree z (Θord.transitive x xΘ z zx)).mp zx,
       fun zu => (agree z (Θord.transitive u ltΘ z zu)).mpr zu⟩
    exact funVal.mpr (eq ▸ ev)
  have whole : Co_range_prefix_d W Θ z B α A := by
    refine ⟨fun p pa => ((hA p).mp pa).1,fun i iα y _ => ⟨?_,?_⟩⟩
    · intro iy
      rcases (oα.mem iα).classify Z.1 with empty | ⟨t,_,si⟩ | lim
      · have eq := Z.1.eq_of_same_members i z (fun x => iff_of_false (empty x) (zero x))
        exact .inl ⟨eq,(base y).mp (eq ▸ iy)⟩
      · exact .inr (.inl ⟨t,si.predecessor_mem,si,(successor iα si y).mp iy⟩)
      · exact .inr (.inr ⟨lim,(limit iα lim y).mp iy⟩)
    · rintro (⟨rfl,by₀⟩ | ⟨t,_,si,h⟩ | ⟨lim,h⟩)
      · exact (base y).mpr by₀
      · exact (successor iα si y).mpr h
      · exact (limit iα lim y).mpr h
  -- 临界点序列在末项给出 l ≤ Θ。E 对后继封闭，故整个阶段序数在 E 中。
  have θE := trE W wE Θ θW
  have lE : M.mem l E := by
    rcases KP.ordinal_trichotomy_l kp (oα.mem lα) Θord with eq | lt | gt
    · exact eq.symm ▸ θE
    · exact trE Θ θE l lt
    · exact (co_critical_index_l Z inc lΘ gt).elim
  have closedE := il_kp_rudimentary_l Z srcE trE kE
  have αE := rd_succ_closed_l kp closedE lE hα
  have bE := closedE .range j j j jE jE jE B rb
  exact ⟨αE,A,co_range_history_inside_l Z oα (trW Θ θW) whole trE srcE kE wE
    θE (trE α αE z zα) bE αE,read⟩

/-- 末像表在加强模型中的第 i 行就是指定末腿的值域，无需求出该腿的图码。 -/
theorem co_stage_range_l {ω α T Q G i l f W A e E L : M.Domain}
    (diag : It_diagram_d I ω α T Q G) (is : It_map_d G i l f)
    (out : ∀ {x y}, Rd_entry_d x y f → M.mem y W)
    (trE : M.TransitiveSet E) (srcE : Smem_d I e E L)
    (kE : (smdl_structure_l I (R := L) srcE.1.2.1).Models KP)
    (iE : M.mem i E) (wE : M.mem W E) (aE : M.mem A E)
    (read : ∀ j y, Rd_entry_d j y A ↔ M.mem j α ∧ ∃ g x, It_map_d G j l g ∧ Rd_entry_d x y g) :
    ∃ C, M.mem C E ∧ (∀ y, M.mem y C ↔ M.mem y W ∧ Rd_entry_d i y A) ∧ M.IsRangeOf I C f := by
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases i (fun _ => A),fun _ => A⟩
  obtain_dep ⟨C,cE,cut⟩ := il_delta_separate_l Z srcE trE kE φ ρ
    (Fin.cases iE (Fin.cases aE (fun n => Fin.elim0 n))) wE
  have rows y : M.mem y C ↔ M.mem y W ∧ Rd_entry_d i y A :=
    (cut y).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  refine ⟨C,cE,rows,fun y => (rows y).trans ?_⟩
  have eq := co_stage_entry_l Z diag read is y
  exact ⟨fun h => eq.mp h.2,fun ⟨x,xy⟩ => ⟨out xy,eq.mpr ⟨x,xy⟩⟩⟩

/-- 从全长末像表切出给定行，取回该行的原传递载体及到同一末模型的原箭头。 -/
theoremₛ co_strength_range_table_row_l {ω α T Q G i l a Y S b W V f A e E L}
    (hw diag)
    (ia : Rd_entry_d i a Q) (trY : M.TransitiveSet Y) (row : Smem_d I a Y S)
    (lb last) (is : It_map_d G i l f)
    (trE srcE kE)
    (core : (smdl_structure_l I (R := L) srcE.1.2.1).Models Co_zf_core_d)
    (iE : M.mem i E) (wE) (aE : M.mem A E)
    (read : ∀ j y, Rd_entry_d j y A ↔ M.mem j α ∧ ∃ g x, It_map_d G j l g ∧ Rd_entry_d x y g) :
    M.mem Y E ∧ M.mem f E := by
  have tail := diag.elementary i l f a Y S b W V is ia lb row.1 last.1
  obtain_dep ⟨C,cE,_,range⟩ := co_stage_range_l Z diag is
    (fun xy => tail.1.1.output_mem_of_pairMember xy) trE srcE kE iE wE aE read
  obtain_dep ⟨yE,fE,_⟩ := co_strength_range_collapse_l Z hw trY row last tail trE srcE kE
    (Co_zf_core_d.separates_l core) cE range
  exact ⟨yE,fE⟩

/-- 从根末腿及末载体，恢复全长末像表及各阶段的原载体、原末腿和原后继滤子。 -/
theoremₛ co_strength_history_data_inside_l ..
    (hw diag hα linear zero zc root stage steps limits lb trW last zj κΘ trE) (srcE kE core wE jE) :
    M.mem α E ∧ ∃ A, M.mem A E ∧
      (∀ i y, Rd_entry_d i y A ↔ M.mem i α ∧ ∃ f x, It_map_d G i l f ∧ Rd_entry_d x y f) ∧
      (∀ i a Y S f, Rd_entry_d i a Q → M.TransitiveSet Y → Smem_d I a Y S →
        It_map_d G i l f → M.mem Y E ∧ M.mem f E) ∧
      ∀ i k U, M.mem i α → M.SuccessorOf i k → Rd_entry_d i U H → M.mem U E := by
  obtain_dep ⟨αE,A,aE,read⟩ := co_strength_range_history_l Z hw diag hα linear zero zc root
    stage steps limits lb trW last zj κΘ trE srcE kE wE jE
  have recover i a Y S f (ia : Rd_entry_d i a Q) (tr : M.TransitiveSet Y) (row : Smem_d I a Y S)
      (is : It_map_d G i l f) : M.mem Y E ∧ M.mem f E := by
    have iα := (diag.order.bound i l (diag.map_bound_l Z is)).1
    balance [co_strength_range_table_row_l, trE]
  refine_pack ⟨αE,A,aE,read,recover,fun i k U iα sk iu => ?_⟩
  have kα := diag.order.ordinal.transitive i iα k sk.predecessor_mem
  have zα := (diag.model_domain z).mpr ⟨c,zc⟩
  have ik := co_stage_last_l Z.1 diag.order hα linear iα
  have ki := linear k i iα sk.predecessor_mem
  obtain_dep ⟨p,zp⟩ := il_root_map_l Z diag linear zero zα kα
  obtain_dep ⟨r,kr⟩ := diag.map_l Z (diag.order.trans k i l ki ik)
  obtain_dep ⟨a,Y,S,ka,trY,row⟩ := stage k kα
  obtain_dep ⟨u,_,P',κu,_,pP,params⟩ := root.image_l Z hw trY row
    (diag.elementary z k p c X R a Y S zp zc ka root.model.1 row.1)
  obtain_dep ⟨yE,rE⟩ := recover k a Y S r ka trY row kr
  obtain_dep ⟨U',iu',uE⟩ := co_history_filter_inside_l Z hw diag linear zero zc root stage steps limits
    sk zp kr ki ik κu pP lb last.1 trE srcE kE wE rE
    (trE Y yE u params.kappa_mem) (trE Y yE P' params.power_mem)
  exact (steps.1.2 i U' U iu' iu) ▸ uE

end YesMetaZFC.SetTheory.Pmax
