import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEnumeration

/-! # 层内基数所在的宏层

对外部可能已坍缩的序数，只排除在给定 Jensen 层内的降阶单射。
先在层内排除孤立序数，再排除附加 ω 的尾段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable (l : M.Models KP) in
set_predicate Ra_card_d / ra_card_m (θ U) in M using l,l.1 :=
  ⟪θ ∈ U ∧ KP.ord0_sat_l(θ) ∧ ∀ i ∈ θ, ¬ Ra_number_d(i,U,θ)⟫

theoremₛ ra_card_l (card : M.IsCardinal I θ) (tu : M.mem θ U) : Ra_card_d θ U := by
  refine ⟨tu,card.1,?_⟩
  rintro i it ⟨f,_,inj⟩
  exact ZF.cardinal_not_le_member_l I Z card it ⟨f,(co_inj0_iff_l k).mp inj⟩

private set_predicate Ra_make_room_d / ra_make_room_m (ω a x y) in M :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(x,a) ∧ num0_sat_l[0] (y)) ∨
    (x ∈ ω ∧ KP.succ0_sat_l(y,x)) ∨
    (x ∉ ω ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,a) ∧ Formula.satisfies_extensionalEq_iff_eq(x,y))⟫

variable (hw : M.IsOmega ω) (oc : M.IsOrdinal c) (lu : Ja_value_d A c U)
    (wt : M.mem ω θ) (card : Ra_card_d θ U)
include Z hw oc lu wt card

theoremₛ Ra_card_d.limit_l : M.IsLimitOrdinal θ := by
  have o := card.2.1
  rcases o.classify Z.1 with empty | ⟨a,oa,step⟩ | lim
  · exact (empty _ wt).elim
  · have tr := ja_value_trans_l K lu
    have au := tr θ card.1 a step.predecessor_mem
    have wu := tr θ card.1 ω wt
    have wa : M.MemberSubset ω a := ((step ω).mp wt).elim (oa.transitive ω)
      (fun eq => Z.1.eq_of_same_members ω a eq ▸ fun _ h => h)
    let φ : Delta0BinarySchema 2 := {
      code := closedₛ ra_make_room_m (.bound 2) (.bound 3) .newest (.bound 1)
      delta0 := deltaₛ .disj (.conj (.atom ..) (num0_delta_l ..))
        (.disj (.conj (.mem ..) (KP.succ0_delta_l ..)) (.conj (.neg (.mem ..))
          (.conj (.neg (.atom ..)) (.atom ..)))) }
    let e : Env M 2 := ⟨Fin.cases ω (fun _ => a),fun _ => a⟩
    have sat y x : φ.toBinarySchema.denote e y x ↔ Ra_make_room_d ω a x y := readₛ ra_make_room_sat_l Z.1 ..
    obtain_dep ⟨f,fu,fn,read⟩ := ja_uniform_l Z oc lu card.1 au φ e (Fin.cases wu (fun _ => au)) (by
      intro x xt
      by_cases eq : x = a
      · obtain_dep ⟨z,zero,zw⟩ := hw.1.1
        exact ⟨z,wa z zw,(sat z x).mpr (.inl ⟨eq,zero⟩)⟩
      by_cases xw : M.mem x ω
      · obtain_dep ⟨y,xy,yw⟩ := hw.1.2 x xw
        exact ⟨y,wa y yw,(sat y x).mpr (.inr (.inl ⟨xw,xy⟩))⟩
      exact ⟨x,((step x).mp xt).resolve_right (fun h => eq (Z.1.eq_of_same_members x a h)),
        (sat x x).mpr (.inr (.inr ⟨xw,eq,rfl⟩))⟩)
    apply False.elim
    apply card.2.2 a step.predecessor_mem
    refine ⟨f,fu,(co_inj0_iff_l k).mpr ⟨fn0_function_l k fn,?_⟩⟩
    intro x y z xz yz
    have nat {x z} (xw : M.mem x ω) (sc : M.SuccessorOf z x) : M.mem z ω := by
      obtain_dep ⟨b,xb,bw⟩ := hw.1.2 x xw
      exact xb.eq Z.1 sc ▸ bw
    have zero {z} (h : Num_d 0 z) : M.mem z ω :=
      hw.empty_mem_l Z.1 h
    rcases (sat z x).mp (read x z xz) with ⟨ex,ez⟩ | ⟨xw,xs⟩ | ⟨nx,_,ex⟩ <;>
      rcases (sat z y).mp (read y z yz) with ⟨ey,ez'⟩ | ⟨yw,ys⟩ | ⟨ny,_,ey⟩
    · exact ex.trans ey.symm
    · exact (ez _ ys.predecessor_mem).elim
    · exact (ny (ey.symm ▸ zero ez)).elim
    · exact (ez' _ xs.predecessor_mem).elim
    · exact xs.predecessor_eq Z.1 ((hw.isOrdinal k).mem xw) ys
    · exact (ny (ey.symm ▸ nat xw xs)).elim
    · exact (nx (ex.symm ▸ zero ez')).elim
    · exact (nx (ex.symm ▸ nat yw ys)).elim
    · exact ex.trans ey.symm
  · exact lim

/-- 如果宏指标为后继，实际高度就形如 μ+ω。把两条自然数列交错即可压回 μ。 -/
theoremₛ Ra_card_d.level_l :
    ∃ a X, M.mem a c ∧ M.IsLimitOrdinal a ∧ Ja_value_d A a X ∧ Ra_height_d θ X := by
  have lim := card.limit_l Z hw oc lu wt
  obtain_dep ⟨a,X,ac,_,lx,ht⟩ := ja_en_prefix_layer_l Z hw oc lu lim card.1
  have oa := oc.mem ac
  refine ⟨a,X,ac,?_,lx,ht⟩
  rcases oa.classify Z.1 with zero | ⟨b,ob,step⟩ | la
  · exact (ja_zero_l K zero lx ω ((ht ω).mp wt).1).elim
  · obtain_dep ⟨d,mul,_⟩ := ZF.ordinalMultiplication_existsUnique Z I ω oa
    have eq := Z.1.eq_of_same_members d θ (fun z => (ja_height_l Z hw oa mul lx z).trans (ht z).symm)
    subst d
    obtain_dep ⟨r,prod,add⟩ := (ZF.ordinalMultiplication_successor_iff Z I (hw.isOrdinal k) ob step).mp mul
    by_cases ne : ∃ i, M.mem i b
    · obtain_dep ⟨T,lt⟩ := ja_value_exists_l K A b
      obtain_dep ⟨i,ib⟩ := ne
      have lr := (ja_height_l Z hw ob prod lt).nonempty_limit_l Z ob lt (ja_value_ordinals_l K ob lt i ib)
      obtain_dep ⟨e,empty,ew⟩ := hw.1.1
      have rt : M.mem r θ := (ZF.ordinalAddition_mem_iff Z I (hw.isOrdinal k) add).mpr
        (.inr ⟨e,ew,(ZF.ordinalAddition_zero_iff Z I empty).mpr rfl⟩)
      obtain_dep ⟨f,fu,inj⟩ := ja_tail_into_l Z hw oc lu lr card.1 add
      exact (card.2.2 r rt ⟨f,fu,(co_inj0_iff_l k).mpr inj⟩).elim
    · have empty := (ZF.ordinalMultiplication_zero_iff Z I (hw.isOrdinal k)
        (fun i ib => ne ⟨i,ib⟩)).mp prod
      have eq := ZF.ordinalAddition_empty_left Z I empty _ (hw.isOrdinal k) _ add
      exact (KP.mem_irrefl_d k ω (eq ▸ wt)).elim
  · exact la

section
variable (ac : M.mem a c) (la : M.IsLimitOrdinal a)
    (lx : Ja_value_d A a X) (ht : Ra_height_d θ X) (acc : Ra_acceptable_d k A c)
include ac lx ht acc

omit hw wt in
theoremₛ Ra_card_d.agree_l (it : M.mem i θ) : Ra_power_cut_d A a X i c U := by
  have big : ∀ f, M.mem f U → ¬ M.IsSetInjectionFromTo I f θ i :=
    fun f fu inj => card.2.2 i it ⟨f,fu,(co_inj0_iff_l k).mpr inj⟩
  exact ⟨oc,oc.transitive a ac,lu,fun D du di =>
    ra_acceptable_initial_subset_l Z oc lu acc ac lx (card.2.1.mem it) ((ht _).mp it).1 card.1
      (fun x h => ((ht _).mp h).1) big du di⟩

include la

omit wt in
/-- 可接受结构中，内部基数以下的旧集合不再增加子集。 -/
theoremₛ Ra_card_d.subset_l (dx : M.mem D X) (eu : M.mem E U) (ed : M.MemberSubset E D) :
    M.mem E X := by
  obtain_dep ⟨T,r,g,_,tr,dt,rt,gx,code⟩ := ja_earlier_number_l Z hw la lx ht dx
  have cut := card.agree_l Z oc lu ac lx ht acc rt
  exact cut.subset_l Z la.1 lx ((ht r).mp rt).1 gx code eu (fun y h => tr D dt y (ed y h))

omit wt in
/-- 若 θ 是 κ 的内部后继，较小序数的全部编号均可在 θ 高的层中选取。 -/
theoremₛ Ra_card_d.local_size_l (kt : M.mem κ θ) (small : Ra_local_size_d κ θ U) :
    Ra_local_size_d κ θ X := by
  intro i it
  obtain_dep ⟨f,fu,h⟩ := small i it
  obtain_dep ⟨P,px,prod⟩ := ja_prod_l k (ja_value_closed_l K la.1 lx).1 ((ht i).mp it).1 ((ht κ).mp kt).1
  refine ⟨f,?_,h⟩
  apply card.subset_l Z hw oc lu ac la lx ht acc px fu
  intro p pf
  obtain_dep ⟨x,xi,y,yk,tag⟩ := h.1.1 p pf
  exact (prod p).mpr ⟨x,xi,y,yk,tag⟩

end

end YesMetaZFC.SetTheory.InnerModel
