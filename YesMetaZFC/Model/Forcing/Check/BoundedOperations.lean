import YesMetaZFC.Model.Forcing.Check.Syntax
import YesMetaZFC.SetTheory.Collection
import YesMetaZFC.SetTheory.KP.Kuratowski
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph

/-! # KP 中的规范名称递归证书 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u v
variable {M : Structure.{u}}

/-- 规范名称递归实际消费的集合操作。 -/
structure Check_ops_d (M : Structure.{u}) : Prop where
  pair : ∀ a b, ∃ p, Pair_d M p a b
  union : ∀ F, ∃ S, M.IsUnionOf S F
  collect : ∀ b x, (∀ y, M.mem y x → ∃ F, Check_graph_d M b F ∧ ∃ t, Entry_d M y t F) →
    ∃ C, (∀ F, M.mem F C → Check_graph_d M b F) ∧
      ∀ y, M.mem y x → ∃ F t, M.mem F C ∧ Entry_d M y t F
  image : ∀ b F x, (∀ y, M.mem y x → ∃ s, Entry_d M y s F) →
    (∀ y, M.mem y x → ∀ s t, Entry_d M y s F → Entry_d M y t F → s = t) →
    ∃ t, ∀ p, M.mem p t ↔ ∃ y s, M.mem y x ∧ Entry_d M y s F ∧ KPair_d M p s b

section
variable (hE : Extensional M)

private set_predicate Ck_step_box_d / ck_step_box_m (b F L x t) in M using hE :=
  ⟪(∀ y ∈ x, ∃ s ∈ L, rd_entry0_sat_l(y,s,F)) ∧
    (∀ p ∈ t, ∃ y ∈ x, ∃ s ∈ L, rd_entry0_sat_l(y,s,F) ∧ kpair0_sat_l(p,s,b)) ∧
    ∀ y ∈ x, ∀ s ∈ L, rd_entry0_sat_l(y,s,F) → ∃ p ∈ t, kpair0_sat_l(p,s,b)⟫

private set_predicate Ck_box_d / ck_box_m (b F L) in M using hE :=
  ⟪(∀ p ∈ F, ∀ V ∈ p, ∀ y ∈ V, y ∈ L) ∧
    (∀ p ∈ F, ∃ x ∈ L, ∃ t ∈ L, kpair0_sat_l(p,x,t)) ∧
    ∀ x ∈ L, ∀ t ∈ L, rd_entry0_sat_l(x,t,F) → Ck_step_box_d(b,F,L,x,t)⟫

private set_predicate Ck_bundle_d / ck_bundle_m (b y p) in M using hE :=
  ⟪∃ U ∈ p, ∃ F ∈ U, ∃ V ∈ p, ∃ L ∈ V,
    kpair0_sat_l(p,F,L) ∧ Ck_box_d(b,F,L) ∧ ∃ t ∈ L, rd_entry0_sat_l(y,t,F)⟫

private set_predicate Ck_weight_d / ck_weight_m (b F L y p) in M using hE :=
  ⟪∃ s ∈ L, rd_entry0_sat_l(y,s,F) ∧ kpair0_sat_l(p,s,b)⟫

end

private theorem ck_step_box_delta_l {n} (b F L x t : Term n) : (ck_step_box_m b F L x t).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (kpair0_delta_l ..))))))

private theorem ck_box_delta_l {n} (b F L : Term n) : (ck_box_m b F L).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.forallMem _ (.mem ..))))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (ck_step_box_delta_l ..)))))

private theorem ck_bundle_delta_l {n} (b y p : Term n) : (ck_bundle_m b y p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (ck_box_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))))

private theorem ck_weight_delta_l {n} (b F L y p : Term n) : (ck_weight_m b F L y p).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))

private theorem ck_coordinates_l {F L p a b : M.Domain}
    (cover : ∀ q, M.mem q F → ∀ V, M.mem V q → ∀ x, M.mem x V → M.mem x L)
    (hp : M.mem p F) (ab : KPair_d M p a b) : M.mem a L ∧ M.mem b L := by
  obtain ⟨U,up,au⟩ := (kpair_union_l M ab a).mpr (.inl rfl)
  obtain ⟨V,vp,bv⟩ := (kpair_union_l M ab b).mpr (.inr rfl)
  exact ⟨cover p hp U up a au,cover p hp V vp b bv⟩

private theorem ck_double_union_l (kp : M.Models KP) (F : M.Domain) :
    ∃ L, ∀ x, M.mem x L ↔ ∃ p, M.mem p F ∧ ∃ V, M.mem V p ∧ M.mem x V := by
  obtain ⟨U,hU⟩ := KP.exists_union kp F
  obtain ⟨L,hL⟩ := KP.exists_union kp U
  exact ⟨L,fun x => (hL x).trans ⟨fun ⟨V,vU,xV⟩ => ((hU V).mp vU).imp fun p hp => ⟨hp.1,V,hp.2,xV⟩,
    fun ⟨p,pF,V,Vp,xV⟩ => ⟨V,(hU V).mpr ⟨p,pF,Vp⟩,xV⟩⟩⟩

private theorem ck_box_graph_l (kp : M.Models KP) {b F L : M.Domain}
    (cover : ∀ p, M.mem p F → ∀ V, M.mem V p → ∀ x, M.mem x V → M.mem x L) :
    Ck_box_d b F L ↔ Check_graph_d M b F := by
  constructor
  · rintro ⟨_,forms,steps⟩
    refine ⟨fun p hp => ?_,?_⟩
    · obtain ⟨x,_,t,_,px⟩ := forms p hp
      exact ⟨x,t,px⟩
    rintro x t e
    obtain ⟨p,px,pF⟩ := e
    obtain ⟨xl,tl⟩ := ck_coordinates_l cover pF px
    obtain ⟨total,forward,back⟩ := steps x xl t tl ⟨p,px,pF⟩
    refine ⟨fun y hy => (total y hy).imp fun _ h => h.2,fun q => ⟨?_,?_⟩⟩
    · intro hq
      obtain ⟨y,hy,s,_,e,code⟩ := forward q hq
      exact ⟨y,s,hy,e,code⟩
    · rintro ⟨y,s,hy,⟨r,ry,rF⟩,qs⟩
      obtain ⟨v,vt,hv⟩ := back y hy s (ck_coordinates_l cover rF ry).2 ⟨r,ry,rF⟩
      exact kpair_unique_l M kp.1 hv qs ▸ vt
  · intro h
    refine ⟨cover,fun p hp => ?_,fun x _ t _ e => ?_⟩
    · obtain ⟨x,t,c⟩ := h.1 p hp
      obtain ⟨xl,tl⟩ := ck_coordinates_l cover hp c
      exact ⟨x,xl,t,tl,c⟩
    · obtain ⟨total,law⟩ := h.2 x t e
      refine ⟨fun y hy => ?_,fun p hp => ?_,fun y hy s _ ys => ?_⟩
      · obtain ⟨s,r,rs,rF⟩ := total y hy
        exact ⟨s,(ck_coordinates_l cover rF rs).2,r,rs,rF⟩
      · obtain ⟨y,s,hy,⟨r,rs,rF⟩,c⟩ := (law p).mp hp
        exact ⟨y,hy,s,(ck_coordinates_l cover rF rs).2,⟨r,rs,rF⟩,c⟩
      · obtain ⟨p,c⟩ := (kp_pair_l kp).total s b
        exact ⟨p,(law p).mpr ⟨y,s,hy,ys,c⟩,c⟩

/-- 收集带坐标界的实际部分图，图与坐标界合成一个对象见证。 -/
theorem ck_ops_weak_l (kp : M.Models KP) (sep : Sep_schema_d M) : Check_ops_d M where
  pair := KP.exists_pair kp
  union := KP.exists_union kp
  collect b x h := by
    let ρ : Env M 1 := ⟨fun _ => b,fun _ => b⟩
    let φ : Delta0BinarySchema 1 := {
      code := closedₛ ck_bundle_m (.bound 2) (.bound 1) .newest
      delta0 := deltaₛ ck_bundle_delta_l .. }
    have sat y p : φ.toBinarySchema.denote ρ y p ↔ Ck_bundle_d b y p := by
      simp only [schema_eval, φ]
      exact ck_bundle_sat_l kp.1 ((ρ.push y).push p) ..
    obtain ⟨C,hC⟩ := KP.collection_exists_d kp φ ρ x (fun y hy => by
      obtain ⟨F,hF,t,r,rt,rF⟩ := h y hy
      obtain ⟨L,l⟩ := ck_double_union_l kp F
      have box := (ck_box_graph_l kp (fun p hp V vp a av => (l a).mpr ⟨p,hp,V,vp,av⟩)).mpr hF
      obtain ⟨p,c⟩ := (kp_pair_l kp).total F L
      obtain ⟨U,up,fu⟩ := (kpair_union_l M c F).mpr (.inl rfl)
      obtain ⟨V,vp,lv⟩ := (kpair_union_l M c L).mpr (.inr rfl)
      exact ⟨p,(sat y p).mpr ⟨U,up,F,fu,V,vp,L,lv,c,box,t,(ck_coordinates_l box.1 rF rt).2,r,rt,rF⟩⟩)
    obtain ⟨D,hD⟩ := ck_double_union_l kp C
    let ψ : UnarySchema 1 := { code := closedₛ check_graph_m (.bound 1) .newest }
    obtain ⟨A,hA⟩ := sep ψ ρ D
    have read F : M.mem F A ↔ M.mem F D ∧ Check_graph_d M b F :=
      by
        rw [hA F]
        simp only [schema_eval, ψ, check_graph_sat_l M kp.1]
        rfl
    refine ⟨A,fun F hF => ((read F).mp hF).2,fun y hy => ?_⟩
    obtain ⟨p,pC,e⟩ := hC y hy
    obtain ⟨U,up,F,fu,_,_,L,_,_,box,t,_,yt⟩ := (sat y p).mp e
    exact ⟨F,t,(read F).mpr ⟨(hD F).mpr ⟨p,pC,U,up,fu⟩,(ck_box_graph_l kp box.1).mp box⟩,yt⟩
  image b F x h unique := by
    obtain ⟨L,l⟩ := ck_double_union_l kp F
    let ρ : Env M 3 := ⟨fun i => [b,F,L].get i,fun _ => b⟩
    let φ : Delta0BinarySchema 3 := {
      code := closedₛ ck_weight_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest
      delta0 := deltaₛ ck_weight_delta_l .. }
    have sat y p : φ.toBinarySchema.denote ρ y p ↔ Ck_weight_d b F L y p := by
      simp only [schema_eval, φ]
      exact ck_weight_sat_l kp.1 ((ρ.push y).push p) ..
    obtain ⟨C,hC⟩ := KP.collection_exists_d kp φ ρ x (fun y hy => by
      obtain ⟨s,r,rs,rF⟩ := h y hy
      obtain ⟨p,c⟩ := (kp_pair_l kp).total s b
      have sl := (ck_coordinates_l (fun p hp V vp a av => (l a).mpr ⟨p,hp,V,vp,av⟩) rF rs).2
      exact ⟨p,(sat y p).mpr ⟨s,sl,⟨r,rs,rF⟩,c⟩⟩)
    let η : Env M 4 := ⟨fun i => [b,F,L,x].get i,fun _ => b⟩
    let ψ : UnarySchema 4 := {
      code := closedₛ Formula.existsMem (.bound 4) (ck_weight_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1)) }
    obtain ⟨t,ht⟩ := sep ψ η C
    have read p : M.mem p t ↔ M.mem p C ∧ ∃ y, M.mem y x ∧ Ck_weight_d b F L y p := by
      refine (ht p).trans (and_congr_right fun _ => ?_)
      simp only [schema_eval, ψ,Formula.satisfies_existsMem_iff,ck_weight_sat_l kp.1]
      rfl
    refine ⟨t,fun p => ⟨?_,?_⟩⟩
    · intro hp
      obtain ⟨_,y,hy,s,_,e,c⟩ := (read p).mp hp
      exact ⟨y,s,hy,e,c⟩
    · rintro ⟨y,s,hy,e,c⟩
      obtain ⟨q,hq,hq'⟩ := hC y hy
      obtain ⟨r,rl,yr,qr⟩ := (sat y q).mp hq'
      have eq := kpair_unique_l M kp.1 ((unique y hy s r e yr) ▸ c) qr
      subst q
      exact (read p).mpr ⟨hq,y,hy,r,rl,yr,qr⟩

end YesMetaZFC.Model.Forcing.Internal
