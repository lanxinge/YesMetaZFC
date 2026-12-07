import YesMetaZFC.SetTheory.Pmax.Condition.ConstructibleParameter
import YesMetaZFC.SetTheory.InnerModel.Relative.OrderedMinimum

/-! # Pmax 参数种子的规范序 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

set_predicate Co_seed_one0_d / co_seed_one0_m (κ t) in M using (Extensional M) :=
  ⟪t ∈ κ ∨ Formula.satisfies_extensionalEq_iff_eq(t,κ)⟫

set_predicate Co_seed_two0_d / co_seed_two0_m (κ a t) in M using (Extensional M) :=
  ⟪Co_seed_one0_d(κ,t) ∨ Formula.satisfies_extensionalEq_iff_eq(t,a)⟫

set_predicate Co_seed_less0_d / co_seed_less0_m (κ a x u v) in M using (Extensional M) :=
  ⟪((u ∈ κ ∧ v ∈ κ ∧ u ∈ v) ∨ (u ∈ κ ∧ Formula.satisfies_extensionalEq_iff_eq(v,κ))) ∨
    (Co_seed_one0_d(κ,u) ∧ Formula.satisfies_extensionalEq_iff_eq(v,a) ∧ ¬ Co_seed_one0_d(κ,v)) ∨
    (Co_seed_two0_d(κ,a,u) ∧ Formula.satisfies_extensionalEq_iff_eq(v,x) ∧ ¬ Co_seed_two0_d(κ,a,v))⟫

set_predicate Co_seed_order0_d / co_seed_order0_m (κ a x S R) in M using (Extensional M) :=
  ⟪(∀ p ∈ R, ∃ u ∈ S, ∃ v ∈ S, kpair0_sat_l(p,u,v)) ∧
    ∀ u ∈ S, ∀ v ∈ S, (rd_entry0_sat_l(u,v,R) ↔ Co_seed_less0_d(κ,a,x,u,v))⟫

theorem co_seed_order0_delta_l {n} (κ a x S R : Term n) : (co_seed_order0_m κ a x S R).IsDelta0 := by
  have one (t : Term (n+2)) (k : Term (n+2)) : (co_seed_one0_m k t).IsDelta0 := .disj (.mem ..) (.atom ..)
  have two (t b k : Term (n+2)) : (co_seed_two0_m k b t).IsDelta0 := .disj (one t k) (.atom ..)
  refine .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) <|
    .forallMem _ <| .forallMem _ <| .iff (rd_entry0_delta_l ..) <|
    .disj (.disj (.conj (.mem ..) (.conj (.mem ..) (.mem ..))) (.conj (.mem ..) (.atom ..))) ?_
  exact .disj (.conj (one ..) (.conj (.atom ..) (.neg (one ..))))
    (.conj (two ..) (.conj (.atom ..) (.neg (two ..))))

private theorem co_seed_append_l (K : M.Models KP) {U R a : M.Domain}
    (wo : M.IsSetCodedWellOrder (kp_pair_l K) R U) :
    ∃ V T, (∀ x, M.mem x V ↔ M.mem x U ∨ x = a) ∧ M.IsSetCodedWellOrder (kp_pair_l K) T V ∧
      Rw_bound_d V T ∧ ∀ x y, Rd_entry_d x y T ↔
        (M.mem x U ∧ M.mem y U ∧ Rd_entry_d x y R) ∨ (M.mem x U ∧ y = a ∧ ¬ M.mem y U) := by
  obtain_dep ⟨A,ha⟩ := KP.exists_pair K a a
  obtain_dep ⟨E,empty⟩ := KP.exists_empty K
  obtain_dep ⟨V,T,un,rel⟩ := rw_append_exists_l K U R A E
  have read x : M.mem x V ↔ M.mem x U ∨ x = a :=
    (un x).trans (or_congr_right ⟨fun h => ((ha x).mp h).elim id id,fun h => (ha x).mpr (.inl h)⟩)
  refine_pack ⟨V,T,read,rw_append_wellorder_l K wo (rw_singleton_order_l K ha empty) un rel,rel.bounded_l,fun x y =>
    (rel.entry_l K).trans ⟨?_,?_⟩⟩
  · rintro ⟨_,yV,⟨xU,yn | xy⟩ | ⟨_,_,p,_,pE⟩⟩
    · exact .inr ⟨xU,((read y).mp yV).resolve_left yn,yn⟩
    · by_cases yU : M.mem y U
      · exact .inl ⟨xU,yU,xy⟩
      · exact .inr ⟨xU,((read y).mp yV).resolve_left yU,yU⟩
    · exact (empty p pE).elim
  · rintro (⟨xU,yU,xy⟩ | ⟨xU,rfl,yn⟩)
    · exact ⟨(read x).mpr (.inl xU),(read y).mpr (.inl yU),.inl ⟨xU,.inr xy⟩⟩
    · exact ⟨(read x).mpr (.inl xU),(read y).mpr (.inr rfl),.inl ⟨xU,.inl yn⟩⟩

/-- 先排全部小于 κ 的序数，再按 κ、a、x 顺次追加，重合对象保留其首次位置。 -/
theorem co_seed_order_l (K : M.Models KP) {κ a x S : M.Domain} (ord : M.IsOrdinal κ)
    (seed : Co_parameter_seed0_d κ a x S) :
    ∃ R, Co_seed_order0_d κ a x S R ∧ M.IsSetCodedWellOrder (kp_pair_l K) R S := by
  obtain_dep ⟨O,ho⟩ := rd_fun_exists_l K .mem κ κ κ
  have rel : Rw_rel_d M.mem κ O := fun p => (ho p).trans
    ⟨fun ⟨u,v,uκ,vκ,uv,tag⟩ => ⟨u,uκ,v,vκ,tag,uv⟩,
      fun ⟨u,uκ,v,vκ,tag,uv⟩ => ⟨u,v,uκ,vκ,uv,tag⟩⟩
  have base : M.IsSetCodedWellOrder (kp_pair_l K) O κ := rel.wellorder_l K ord.wellOrder.linear.irrefl
    ord.wellOrder.linear.trans (fun u hu v hv => (ord.wellOrder.linear.compare u hu v hv).imp_left (K.1.eq_of_same_members u v))
    (fun U inc ne => by
      obtain_dep ⟨u,hu,least⟩ := ord.wellOrder.least U inc ne
      exact ⟨u,hu,fun v hv => (least v hv).imp_left (K.1.eq_of_same_members u v)⟩)
  obtain_dep ⟨A,F,readA,woA,_,edgeA⟩ := co_seed_append_l K (a := κ) base
  obtain_dep ⟨B,G,readB,woB,_,edgeB⟩ := co_seed_append_l K (a := a) woA
  obtain_dep ⟨C,R,readC,woC,bound,edgeC⟩ := co_seed_append_l K (a := x) woB
  have intrA t : M.mem t A ↔ Co_seed_one0_d κ t := readA t
  have intrB t : M.mem t B ↔ Co_seed_two0_d κ a t := (readB t).trans (or_congr_left (intrA t))
  have e : C = S := K.1.eq_of_same_members C S fun t => by
    rw [readC t,readB t,readA t]
    constructor
    · rintro (((h | e) | e) | e)
      · exact seed.2.2.2.1 t h
      · exact e.symm ▸ seed.1
      · exact e.symm ▸ seed.2.1
      · exact e.symm ▸ seed.2.2.1
    · intro h
      rcases seed.2.2.2.2 t h with h | e | e | e
      · exact .inl (.inl (.inl h))
      · exact .inl (.inl (.inr e))
      · exact .inl (.inr e)
      · exact .inr e
  subst C
  have readF u v : Rd_entry_d u v F ↔ (M.mem u κ ∧ M.mem v κ ∧ M.mem u v) ∨ (M.mem u κ ∧ v = κ) := by
    rw [edgeA,rel.entry_l K]
    exact or_congr ⟨fun ⟨h,k,_,_,uv⟩ => ⟨h,k,uv⟩,fun ⟨h,k,uv⟩ => ⟨h,k,h,k,uv⟩⟩
      ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨h,e⟩ => ⟨h,e,fun hv => KP.mem_irrefl_d K κ (e ▸ hv)⟩⟩
  have readG u v : Rd_entry_d u v G ↔ Rd_entry_d u v F ∨
      (Co_seed_one0_d κ u ∧ v = a ∧ ¬ Co_seed_one0_d κ v) :=
    (edgeB u v).trans (or_congr
      ⟨fun h => h.2.2,fun h => let p := (edgeA u v).mp h; ⟨(readA u).mpr (.inl (p.elim And.left And.left)),
        (readA v).mpr (p.elim (fun e => .inl e.2.1) (fun e => .inr e.2.1)),h⟩⟩
      (and_congr (intrA u) (and_congr_right fun _ => not_congr (intrA v))))
  have readR u v : Rd_entry_d u v R ↔ Co_seed_less0_d κ a x u v := by
    have pre : Rd_entry_d u v R ↔ Rd_entry_d u v G ∨
        (Co_seed_two0_d κ a u ∧ v = x ∧ ¬ Co_seed_two0_d κ a v) := by
      refine (edgeC u v).trans (or_congr ⟨fun h => h.2.2,fun h => ?_⟩
        (and_congr (intrB u) (and_congr_right fun _ => not_congr (intrB v))))
      rcases (edgeB u v).mp h with ⟨uA,vA,_⟩ | ⟨uA,ev,_⟩
      · exact ⟨(readB u).mpr (.inl uA),(readB v).mpr (.inl vA),h⟩
      · exact ⟨(readB u).mpr (.inl uA),(readB v).mpr (.inr ev),h⟩
    exact pre.trans ((or_congr ((readG u v).trans (or_congr_left (readF u v))) Iff.rfl).trans or_assoc)
  exact ⟨R,⟨fun p hp => by
    obtain_dep ⟨u,hu,v,hv,tag⟩ := bound p hp
    exact ⟨u,hu,v,hv,tag⟩,fun u _ v _ => readR u v⟩,woC⟩

theorem co_seed_order_unique_l (E : Extensional M) {κ a x S R T : M.Domain}
    (r : Co_seed_order0_d κ a x S R) (t : Co_seed_order0_d κ a x S T) : R = T := by
  have mono {R T} (r : Co_seed_order0_d κ a x S R) (t : Co_seed_order0_d κ a x S T) : M.MemberSubset R T := by
    intro p hp
    obtain_dep ⟨u,hu,v,hv,tag⟩ := r.1 p hp
    obtain_dep ⟨q,tag',hq⟩ := (t.2 u hu v hv).mpr ((r.2 u hu v hv).mp ⟨p,tag,hp⟩)
    exact kpair_unique_l M E tag' tag ▸ hq
  exact E.eq_of_same_members R T fun p => ⟨mono r t p,mono t r p⟩

theorem co_parameter_seed_unique_l (E : Extensional M) {κ a x S T : M.Domain}
    (s : Co_parameter_seed0_d κ a x S) (t : Co_parameter_seed0_d κ a x T) : S = T := by
  have mono {S T} (s : Co_parameter_seed0_d κ a x S) (t : Co_parameter_seed0_d κ a x T) : M.MemberSubset S T := by
    intro y hy
    rcases s.2.2.2.2 y hy with h | rfl | rfl | rfl
    · exact t.2.2.2.1 y h
    · exact t.1
    · exact t.2.1
    · exact t.2.2.1
  exact E.eq_of_same_members S T fun p => ⟨mono s t p,mono t s p⟩

theorem co_parameter_seed_transitive_l {κ a x S : M.Domain} (o : M.IsOrdinal κ)
    (aκ : M.MemberSubset a κ) (xκ : M.MemberSubset x κ) (s : Co_parameter_seed0_d κ a x S) : M.TransitiveSet S := by
  intro y yS z zy
  apply s.2.2.2.1
  rcases s.2.2.2.2 y yS with yκ | rfl | rfl | rfl
  · exact o.transitive y yκ z zy
  · exact zy
  · exact aκ z zy
  · exact xκ z zy

theorem co_seed_order_image_l {N : Structure.{v}} (e : M.Domain → N.Domain)
    (ei : Function.Injective e) (ef : ∀ y v, N.mem v (e y) ↔ ∃ w, M.mem w y ∧ e w = v)
    (E : Extensional M) (F : Extensional N) {κ a x S R : M.Domain}
    (seed : Co_parameter_seed0_d κ a x S) (ord : Co_seed_order0_d κ a x S R) :
    Co_parameter_seed0_d (e κ) (e a) (e x) (e S) ∧ Co_seed_order0_d (e κ) (e a) (e x) (e S) (e R) := by
  let ρ : Env M 5 := ⟨fun i => [κ,a,x,S,R].get i,fun _ => S⟩
  let η := image_env_l e ρ
  exact ⟨(co_parameter_seed0_sat_l F η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
    ((delta0_image_l e ei ef (co_parameter_seed0_delta_l ..) ρ).mp
      ((co_parameter_seed0_sat_l E ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr seed)),
    (co_seed_order0_sat_l F η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mp
    ((delta0_image_l e ei ef (co_seed_order0_delta_l ..) ρ).mp
      ((co_seed_order0_sat_l E ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)).mpr ord))⟩

/-- 有序种子在原相对构造类中，连同后续递归使用的实际配对码。 -/
theorem co_seed_order_in_la_l (K : M.Models KPi) {κ a x S : M.Domain} (ord : M.IsOrdinal κ)
    (aκ : M.MemberSubset a κ) (xκ : M.MemberSubset x κ) (seed : Co_parameter_seed0_d κ a x S) :
    ∃ R s, La_d S R ∧ La_d S s ∧ Co_seed_order0_d κ a x S R ∧ KPair_d M s S R := by
  let E := la_model_l S K
  let kp := (KPi.models_iff_l.mp K).1
  have tr := co_parameter_seed_transitive_l ord aκ xκ seed
  let k := la_model_kp_l S K tr
  let A : E.Domain := ⟨S,la_seed_l S K⟩
  let κ₀ : E.Domain := ⟨κ,la_transitive_l S K tr A.property seed.1⟩
  let a₀ : E.Domain := ⟨a,la_transitive_l S K tr A.property seed.2.1⟩
  let x₀ : E.Domain := ⟨x,la_transitive_l S K tr A.property seed.2.2.1⟩
  let e : E.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ eq => Subtype.ext eq
  have ef (b : E.Domain) y : M.mem y (e b) ↔ ∃ c, E.mem c b ∧ e c = y :=
    ⟨fun h => ⟨⟨y,la_transitive_l S K tr b.property h⟩,h,rfl⟩,fun ⟨c,h,d⟩ => d ▸ h⟩
  let ρ : Env E 4 := ⟨fun i => [κ₀,a₀,x₀,A].get i,fun _ => A⟩
  have o : E.IsOrdinal κ₀ := (KP.ord0_sat_l k ρ (.bound 0)).mp
    ((la_model_delta_l S K tr (KP.ord0_delta_l _) ρ).mpr ((KP.ord0_sat_l kp (image_env_l e ρ) (.bound 0)).mpr ord))
  have t : Co_parameter_seed0_d κ₀ a₀ x₀ A :=
    (co_parameter_seed0_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((la_model_delta_l S K tr (co_parameter_seed0_delta_l ..) ρ).mpr
        ((co_parameter_seed0_sat_l kp.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr seed))
  obtain_dep ⟨R,rel,_⟩ := co_seed_order_l k o t
  obtain_dep ⟨s,tag⟩ := (kp_pair_l k).total A R
  exact_pack ⟨R.val,s.val,R.property,s.property,(co_seed_order_image_l e ei ef k.1 kp.1 t rel).2,image_kpair_l e ef tag⟩

end YesMetaZFC.SetTheory.Pmax
