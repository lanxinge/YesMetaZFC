import YesMetaZFC.Model.Forcing.Check.Syntax
import YesMetaZFC.SetTheory.Collection
import YesMetaZFC.SetTheory.KP.Kuratowski
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.Tactic.Witness.Let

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

private theoremₛ ck_step_box_delta_l {n} (b F L x t : Term n) : (ck_step_box_m b F L x t).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (kpair0_delta_l ..))))))

private theoremₛ ck_box_delta_l .. (b F L) : (ck_box_m b F L).IsDelta0 :=
  .conj (.forallMem _ (.forallMem _ (.forallMem _ (.mem ..))))
    (.conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (ck_step_box_delta_l ..)))))

private theoremₛ ck_bundle_delta_l {n} (b y p : Term n) : (ck_bundle_m b y p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (ck_box_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))))

private theoremₛ ck_weight_delta_l .. (b F L y p) : (ck_weight_m b F L y p).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))

private theoremₛ ck_coordinates_l {F L p a b}
    (cover : ∀ q, M.mem q F → ∀ V, M.mem V q → ∀ x, M.mem x V → M.mem x L)
    (hp : M.mem p F) (ab : KPair_d M p a b) : M.mem a L ∧ M.mem b L := by
  obtain_dep ⟨U,up,au⟩ := (kpair_union_l M ab a).mpr (.inl rfl)
  obtain_dep ⟨V,vp,bv⟩ := (kpair_union_l M ab b).mpr (.inr rfl)
  exact ⟨cover p hp U up a au, cover p hp V vp b bv⟩

private theoremₛ ck_double_union_l (kp : M.Models KP) (F : M.Domain) :
    ∃ L, ∀ p, M.mem p F → ∀ V, M.mem V p → ∀ x, M.mem x V → M.mem x L := by
  letₛ L := ⟪⋃(⋃F as U)⟫
  exact ⟨L, fun p hp V vp x xv => (hL x).mpr ⟨V, (hU V).mpr ⟨p, hp, vp⟩, xv⟩⟩

private theoremₛ ck_box_graph_l (kp : M.Models KP) {b F L}
    (cover : ∀ p, M.mem p F → ∀ V, M.mem V p → ∀ x, M.mem x V → M.mem x L) :
    Ck_box_d b F L ↔ Check_graph_d M b F := by
  constructor
  · rintro ⟨_,forms,steps⟩
    refine ⟨fun p hp => ?_,?_⟩
    · balance via [forms p hp]
    rintro x t e
    obtain_dep ⟨p,px,pF⟩ := e
    obtain_dep ⟨xl,tl⟩ := ck_coordinates_l cover pF px
    obtain_dep ⟨total,forward,back⟩ := steps x xl t tl ⟨p,px,pF⟩
    refine ⟨fun y hy => (total y hy).imp fun _ h => h.2,fun q => ⟨?_,?_⟩⟩
    · intro hq
      balance via [forward q hq]
    · rintro ⟨y,s,hy,⟨r,ry,rF⟩,qs⟩
      obtain_dep ⟨v,vt,hv⟩ := back y hy s (ck_coordinates_l cover rF ry).2 ⟨r,ry,rF⟩
      exact kpair_unique_l M kp.1 hv qs ▸ vt
  · intro h
    refine ⟨cover,fun p hp => ?_,fun x _ t _ e => ?_⟩
    · obtain_dep ⟨x,t,c⟩ := h.1 p hp
      balance via [ck_coordinates_l cover hp c]
    · obtain_dep ⟨total,law⟩ := h.2 x t e
      refine ⟨fun y hy => ?_,fun p hp => ?_,fun y hy s _ ys => ?_⟩
      · obtain_dep ⟨s,r,rs,rF⟩ := total y hy
        exact ⟨s,(ck_coordinates_l cover rF rs).2,r,rs,rF⟩
      · obtain_dep ⟨y,s,hy,⟨r,rs,rF⟩,c⟩ := (law p).mp hp
        exact_pack ⟨y,hy,s,(ck_coordinates_l cover rF rs).2,⟨r,rs,rF⟩,c⟩
      · obtain_dep ⟨p,c⟩ := (kp_pair_l kp).total s b
        exact ⟨p,(law p).mpr ⟨y,s,hy,ys,c⟩,c⟩

/-- 收集带坐标界的实际部分图，图与坐标界合成一个对象见证。 -/
theoremₛ ck_ops_weak_l (kp) (sep : Sep_schema_d M) : Check_ops_d M where
  pair := KP.exists_pair kp
  union := KP.exists_union kp
  collect b x h := by
    letₛ C := ⟪∀ y ∈ x, ∃ p ∈ C, ck_bundle_sat_l(b, y, p)⟫
    case total =>
      intro y hy
      obtain_dep ⟨F, hF, t, r, rt, rF⟩ := h y hy
      obtain_dep ⟨L, cover⟩ := ck_double_union_l kp F
      have box := (ck_box_graph_l kp cover).mpr hF
      obtain_dep ⟨p, c⟩ := (kp_pair_l kp).total F L
      obtain_dep ⟨U, up, fu⟩ := (kpair_union_l M c F).mpr (.inl rfl)
      obtain_dep ⟨V, vp, lv⟩ := (kpair_union_l M c L).mpr (.inr rfl)
      exact_pack ⟨p, U, up, F, fu, V, vp, L, lv, c, box, t, (ck_coordinates_l cover rF rt).2, r, rt, rF⟩
    obtain_dep ⟨D, hD⟩ := ck_double_union_l kp C
    letₛ A := ⟪F ∈ D | Check_graph_d(b, F)⟫ via sep with read
    refine ⟨A, fun F hF => ((read F).mp hF).2, fun y hy => ?_⟩
    obtain_dep ⟨p, pC, U, up, F, fu, _, _, _, _, _, box, t, _, yt⟩ := hC y hy
    exact ⟨F, t, (read F).mpr ⟨hD p pC U up F fu, (ck_box_graph_l kp box.1).mp box⟩, yt⟩
  image b F x h unique := by
    obtain_dep ⟨L, cover⟩ := ck_double_union_l kp F
    letₛ C := ⟪∀ y ∈ x, ∃ p ∈ C, ck_weight_sat_l(b, F, L, y, p)⟫
    case total =>
      intro y hy
      obtain_dep ⟨s, r, rs, rF⟩ := h y hy
      obtain_dep ⟨p, c⟩ := (kp_pair_l kp).total s b
      exact_pack ⟨p, s, (ck_coordinates_l cover rF rs).2, ⟨r, rs, rF⟩, c⟩
    letₛ t := ⟪p ∈ C | ∃ y ∈ x, Ck_weight_d(b, F, L, y, p)⟫ via sep with read
    refine ⟨t, fun p => ⟨fun hp => by balance via [read], ?_⟩⟩
    rintro ⟨y, s, hy, e, c⟩
    obtain_dep ⟨q, hq, r, rl, yr, qr⟩ := hC y hy
    obtain rfl := kpair_unique_l M kp.1 ((unique y hy s r e yr) ▸ c) qr
    exact (read p).mpr ⟨hq, y, hy, r, rl, yr, qr⟩

end YesMetaZFC.Model.Forcing.Internal
