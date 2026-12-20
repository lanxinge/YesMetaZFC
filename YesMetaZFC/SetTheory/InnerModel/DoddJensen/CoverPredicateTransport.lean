import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateMap
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateReserve

/-! # 把首个遗漏层压到早期壳

只要求中间图保存层值。前驱和宏后继在两侧分别构造，
新旧关系的判断是三个给定集合上的有界断言。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω μ η θ P R L N a b X Y B σ : M.Domain}
  {Φ : List Lr_formula} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

private set_predicate Dj_change_d / dj_change_m (η L X Y) in M :=
  ⟪(∀ v ∈ η, ∀ x ∈ X, Ra_bounded_d(v,x) → x ∈ L) ∧
    ∃ v ∈ η, ∃ x ∈ Y, Ra_bounded_d(v,x) ∧ x ∉ L⟫

private theoremₛ dj_change_delta_l {n} (η L X Y : Term n) : (dj_change_m η L X Y).IsDelta0 := by
  have low {d} (v x : Term d) : (ra_bounded_m v x).IsDelta0 :=
    .disj (.atom ..) (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
  exact .conj (.forallMem _ (.forallMem _ (.imp (low ..) (.mem ..))))
    (.existsMem _ (.existsMem _ (.conj (low ..) (.neg (.mem ..)))))

/-- 式 (7.1)。只把原像指标和外部 μ 比较，谓词不必固定，
也不要求前驱层是第一次逆坍塌的定义域的成员。 -/
theoremₛ lr_first_gap_pull_l (hw : M.IsOmega ω) (m : Lr_map_d k ω B σ Φ)
    (read : (⟨3,ja_value_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (pr : Rd_entry_d P R σ) (et : Rd_entry_d η θ σ) (ab : Rd_entry_d a b σ)
    (cm : M.IsCardinal I μ) (small : ∃ d, M.mem d μ ∧ M.CardinalLessOrEqual I B d)
    (lev : Ja_value_d R θ N) (gap : Ra_first_gap_d R θ N b X Y) :
    M.mem a μ ∧ ∃ L U V, Ja_value_d P η L ∧ Rd_entry_d L N σ ∧
      Rd_entry_d U X σ ∧ Rd_entry_d V Y σ ∧ Ra_first_gap_d P η L a U V := by
  obtain_dep ⟨_,_,_,W,_,_,_,_,f,_⟩ := m.graph
  have map : Ra_delta_map_d k B W σ := ⟨f.1,fun {_ φ} d c => m.delta_l Z hw φ c d⟩
  have oa : M.IsOrdinal a := by transferₛ from gap.ordinal via map.delta using [ab] reading KP.ord0_sat_l
  have ea : M.MemberSubset η a := by transferₛ from gap.above via map.delta using [et,ab] reading Formula.satisfies_subset_iff
  have am : M.mem a μ := by
    obtain_dep ⟨d,dm,g,inj⟩ := small
    have no (sub : M.MemberSubset μ a) : False := by
      have mb : M.MemberSubset μ B := fun x hx => m.trans a (m.src_l ab) x (sub x hx)
      obtainₛ _,inc := ⟪μ ↪ B⟫ using I via mb
      exact ZF.cardinal_not_le_member_l I Z cm dm (ZF.exists_compositionInjection Z I inc inj)
    rcases KP.ordinal_trichotomy_l k oa cm.1 with eq | lt | gt
    · exact (no (eq ▸ fun _ h => h)).elim
    · exact lt
    · exact (no (oa.transitive μ gt)).elim
  obtain_dep ⟨L,ll⟩ := ja_value_exists_l K P η
  obtain_dep ⟨U,lu⟩ := ja_value_exists_l K P a
  obtain_dep ⟨N',ln,ln'⟩ := lr_predicate_map_l Z hw read pr m et ll
  obtain_dep ⟨X',ux,lx'⟩ := lr_predicate_map_l Z hw read pr m ab lu
  obtain rfl := ja_value_unique_l K lev ln'
  obtain rfl := ja_value_unique_l K gap.level lx'
  let D := rt_model_l B m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let e := (Subtype.val : D.Domain → M.Domain)
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := rt_model_full_l m.trans m.ne_l
  let d : D.Domain := ⟨a,m.src_l ab⟩
  obtain_dep ⟨s,_,ds⟩ := KP.ordinal_successor_l l ((KP.kp_ord_image_l l k e ei full (a := d)).mpr oa)
  have as' : M.SuccessorOf s.val a :=
    Model.Forcing.Internal.image_successor_l (hEN := Z.1) e ei full l.1 ds
  obtain_dep ⟨t,st⟩ := m.value_l s.property
  have bt : M.SuccessorOf t b := by transferₛ from as' via map.delta using [st,ab] reading KP.succ0_sat_l
  obtain_dep ⟨V,lv⟩ := ja_value_exists_l K P s.val
  obtain_dep ⟨Y',vy,ly'⟩ := lr_predicate_map_l Z hw read pr m st lv
  obtain rfl := ja_step_unique_l K gap.step (ja_successor_l K gap.ordinal bt gap.level ly')
  have change : Dj_change_d θ N X Y := ⟨fun _ h _ hx => gap.old h hx,gap.new⟩
  have back : Dj_change_d η L U V := by
    transferₛ from change via map.delta using [et,ln,ux,vy,dj_change_delta_l]
  exact ⟨am,L,U,V,ll,ln,ux,vy,oa,ea,lu,ja_successor_l K oa as' lu lv,
    fun v x hv hx => back.1 v hv x hx,back.2⟩

/-- 沿交换图识别早期候选。后壳命中预留坐标，就得到实际压回来的源上的良基性。
被压缩的前驱层只须在第二次坍塌的像内。 -/
theoremₛ Dj_gap_reserve_d.pull_l {j p A C O τ Q T : M.Domain} {Ψ Δ : List Lr_formula}
    (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (early : Lr_map_d k ω A j Ψ) (m : Lr_map_d k ω B σ Φ) (top : Lr_map_d k ω C p Δ)
    (read : (⟨3,ja_value_m .newest (.bound 1) (.bound 2),by simp -implicitDefEqProofs⟩ : Lr_formula) ∈ Φ)
    (pr) (et) (ab) (cm) (small) (lev) (gap)
    (reserve : Dj_gap_reserve_d k ω μ τ Q T j O)
    (pq : Rd_entry_d P Q j) (ht : Rd_entry_d η τ j) (nt : Rd_entry_d N T p)
    (seen : ∃ H, Rd_entry_d H T j)
    (commute : ∀ ⦃x z⦄, Rd_entry_d x z j → ∃ y, Rd_entry_d x y σ ∧ Rd_entry_d y z p)
    (hit : ∀ s, M.mem s O → ∃ u, Rd_entry_d u s p) :
    ∃ L U V, Ja_value_d P η L ∧ Rd_entry_d L T j ∧ Rd_entry_d U X σ ∧ Rd_entry_d V Y σ ∧
      Ra_first_gap_d P η L a U V ∧
      ∀ ⦃r D E⦄, M.IsRestrictionOf I r j L → Dj_gap_raw_d η U r D E → Wf_rel_d D E := by
  obtain_dep ⟨am,L,U,V,ll,ln,ux,vy,first⟩ := lr_first_gap_pull_l Z hw m read pr et ab cm small lev gap
  obtain_dep ⟨H,ht'⟩ := seen
  obtain_dep ⟨W,hw',wt⟩ := commute ht'
  have hn : Rd_entry_d H N σ := top.inj_l wt nt ▸ hw'
  have lt : Rd_entry_d L T j := m.inj_l hn ln ▸ ht'
  obtain_dep ⟨_,_,_,_,_,_,_,_,f,_⟩ := early.graph
  refine ⟨L,U,V,ll,lt,ux,vy,first,?_⟩
  intro r D E cut raw
  exact reserve.well_founded_l Z f.1 ht pq lt ll am first cut hw dc m top ux
    (fun _ _ _ h => commute h) hit raw

end YesMetaZFC.SetTheory.InnerModel
