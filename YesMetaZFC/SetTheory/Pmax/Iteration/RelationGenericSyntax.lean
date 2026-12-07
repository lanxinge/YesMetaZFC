import YesMetaZFC.SetTheory.Pmax.Iteration.RelationGeneric

/-! # 原理想泛型的一阶证书 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel Ideal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

set_predicate Il_raw_subset_d / il_raw_subset_m (X R x y) in M using (Extensional M) :=
  ⟪∀ z ∈ X, rd_entry0_sat_l(z,x,R) → rd_entry0_sat_l(z,y,R)⟫

set_predicate Il_raw_le_d / il_raw_le_m (X R q x y) in M using (Extensional M) :=
  ⟪rd_entry0_sat_l(x,q,R) ∧ rd_entry0_sat_l(y,q,R) ∧ Il_raw_subset_d(X,R,x,y)⟫

set_predicate Il_raw_below_d / il_raw_below_m (X R q x y) in M using (Extensional M) :=
  ⟪rd_entry0_sat_l(x,q,R) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,q) ∧ Il_raw_le_d(X,R,q,x,y)⟫

private theorem il_raw_subset_delta_l {n} (X R x y : Term n) : (il_raw_subset_m X R x y).IsDelta0 :=
  .forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))

private theorem il_raw_le_delta_l {n} (X R q x y : Term n) : (il_raw_le_m X R q x y).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (il_raw_subset_delta_l ..))

private theorem il_raw_below_delta_l {n} (X R q x y : Term n) : (il_raw_below_m X R q x y).IsDelta0 :=
  .conj (rd_entry0_delta_l ..) (.conj (.neg (.atom _ _ _)) (il_raw_le_delta_l ..))

/-- 滤子是背景中的实际集合。稠密集遍历原关系模型中的全部对象。 -/
set_predicate Il_pos_generic_d / il_pos_generic_m (X R κ J q H) in M using (Extensional M) :=
  ⟪q ∈ X ∧ H ⊆ X ∧
    (∀ x ∈ X, rd_entry0_sat_l(x,q,R) ↔ Il_raw_subset_d(X,R,x,κ) ∧ ¬ rd_entry0_sat_l(x,J,R)) ∧
    (∀ x ∈ H, rd_entry0_sat_l(x,q,R) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,q)) ∧
    (∃ x ∈ H, x ∈ H) ∧
    (∀ x ∈ H, ∀ y ∈ X, Il_raw_le_d(X,R,q,x,y) → y ∈ H) ∧
    (∀ x ∈ H, ∀ y ∈ H, ∃ z ∈ H, Il_raw_le_d(X,R,q,z,x) ∧ Il_raw_le_d(X,R,q,z,y)) ∧
    ∀ x ∈ H, ∀ a ∈ X,
      (∀ y ∈ X, Il_raw_below_d(X,R,q,y,x) →
        ∃ z ∈ X, Il_raw_below_d(X,R,q,z,y) ∧ rd_entry0_sat_l(z,a,R)) →
      ∃ z ∈ H, rd_entry0_sat_l(z,a,R)⟫

/-- 原模型中的全稠密集检验只量化原行载体和实际滤子。 -/
theorem il_pos_generic_delta_l {n} (X R κ J q H : Term n) :
    (il_pos_generic_m X R κ J q H).IsDelta0 := by
  refine .conj (.mem _ _) (.conj (.atom _ _ _) ?_)
  refine .conj (.forallMem _ (.iff (rd_entry0_delta_l ..)
    (.conj (il_raw_subset_delta_l ..) (.neg (rd_entry0_delta_l ..))))) ?_
  refine .conj (.forallMem _ (.conj (rd_entry0_delta_l ..) (.neg (.atom _ _ _)))) ?_
  refine .conj (.existsMem _ (.mem _ _)) ?_
  refine .conj (.forallMem _ (.forallMem _ (.imp (il_raw_le_delta_l ..) (.mem _ _)))) ?_
  refine .conj (.forallMem _ (.forallMem _ (.existsMem _
    (.conj (il_raw_le_delta_l ..) (il_raw_le_delta_l ..))))) ?_
  exact .forallMem _ (.forallMem _ (.imp
    (.forallMem _ (.imp (il_raw_below_delta_l ..)
      (.existsMem _ (.conj (il_raw_below_delta_l ..) (rd_entry0_delta_l ..)))))
    (.existsMem _ (rd_entry0_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 一阶证书与原模型中的正集载体及原商泛型逐项等价。 -/
theorem il_pos_generic_iff_l {c X R H : M.Domain} (S : Smdl_d I c X R)
    (κ J q s : (smdl_structure_l I (R := R) S.2.1).Domain) :
    let N := smdl_structure_l I (R := R) S.2.1
    (∀ x y, Entry_d N x y s ↔ N.mem x q ∧ N.mem y q ∧ N.MemberSubset x y) →
    (Il_pos_generic_d X R κ.val J.val q.val H ↔
      M.MemberSubset H X ∧ Id_pos_carrier_d (M := N) κ J q ∧ Generic_d N q s q (fun x => M.mem x.val H)) := by
  dsimp only
  intro order
  let N := smdl_structure_l I (R := R) S.2.1
  have sub (x y : N.Domain) : Il_raw_subset_d X R x.val y.val ↔ N.MemberSubset x y :=
    ⟨fun h z hz => h z.val z.property hz,fun h z hz zx => h ⟨z,hz⟩ zx⟩
  have le (x y : N.Domain) : Il_raw_le_d X R q.val x.val y.val ↔ Entry_d N x y s :=
    (and_congr_right fun _ => and_congr_right fun _ => sub x y).trans (order x y).symm
  have ne (x : N.Domain) : x.val ≠ q.val ↔ x ≠ q :=
    ⟨fun h e => h (congrArg Subtype.val e),fun h e => h (Subtype.ext e)⟩
  have below (x y : N.Domain) : Il_raw_below_d X R q.val x.val y.val ↔ Below_d N q s q x y :=
    and_congr Iff.rfl (and_congr (ne x) (le x y))
  have dense (x a : N.Domain) :
      (∀ y, M.mem y X → Il_raw_below_d X R q.val y x.val →
        ∃ z, M.mem z X ∧ Il_raw_below_d X R q.val z y ∧ Rd_entry_d z a.val R) ↔
      Dense_d N q s q (fun z => N.mem z a) x := by
    constructor
    · intro h y hy
      obtain_dep ⟨z,hz,zy,za⟩ := h y.val y.property ((below y x).mpr hy)
      exact ⟨⟨z,hz⟩,(below ⟨z,hz⟩ y).mp zy,za⟩
    · intro h y hy yx
      obtain_dep ⟨z,zy,za⟩ := h ⟨y,hy⟩ ((below ⟨y,hy⟩ x).mp yx)
      exact ⟨z.val,z.property,(below z ⟨y,hy⟩).mpr zy,za⟩
  constructor
  · rintro ⟨_,hX,pos,proper,hit,up,direct,meet⟩
    have p : Id_pos_carrier_d (M := N) κ J q := fun x =>
      (pos x.val x.property).trans (and_congr (sub x κ) Iff.rfl)
    refine ⟨hX,p,⟨fun x hx => ⟨(proper x.val hx).1,(ne x).mp (proper x.val hx).2⟩,?_,
      fun x y hx _ xy => up x.val hx y.val y.property ((le x y).mpr xy),?_,?_⟩⟩
    · obtain_dep ⟨x,hx,_⟩ := hit
      exact ⟨⟨x,hX x hx⟩,hx⟩
    · intro x y hx hy
      obtain_dep ⟨z,hz,zx,zy⟩ := direct x.val hx y.val hy
      let w : N.Domain := ⟨z,hX z hz⟩
      exact ⟨w,hz,(le w x).mp zx,(le w y).mp zy⟩
    · intro x hx a d
      obtain_dep ⟨z,hz,za⟩ := meet x.val hx a.val a.property ((dense x a).mpr d)
      exact ⟨⟨z,hX z hz⟩,hz,za⟩
  · rintro ⟨hX,pos,g⟩
    have hit : ∃ x, M.mem x H ∧ M.mem x H := by
      obtain_dep ⟨x,hx⟩ := g.inhabited
      exact ⟨x.val,hx,hx⟩
    refine_pack ⟨q.property,hX,?_,?_,hit,?_,?_,?_⟩
    · intro x hx
      exact (pos ⟨x,hx⟩).trans (and_congr (sub ⟨x,hx⟩ κ).symm Iff.rfl)
    · intro x hx
      let a : N.Domain := ⟨x,hX x hx⟩
      exact ⟨(g.proper a hx).1,(ne a).mpr (g.proper a hx).2⟩
    · intro x hx y hy xy
      let a : N.Domain := ⟨x,hX x hx⟩
      let b : N.Domain := ⟨y,hy⟩
      exact g.upward a b hx ((order a b).mp ((le a b).mp xy)).2.1 ((le a b).mp xy)
    · intro x hx y hy
      let a : N.Domain := ⟨x,hX x hx⟩
      let b : N.Domain := ⟨y,hX y hy⟩
      obtain_dep ⟨z,hz,zx,zy⟩ := g.directed a b hx hy
      exact ⟨z.val,hz,(le z a).mpr zx,(le z b).mpr zy⟩
    · intro x hx d hd dx
      let a : N.Domain := ⟨x,hX x hx⟩
      let b : N.Domain := ⟨d,hd⟩
      obtain_dep ⟨z,hz,zd⟩ := g.meets a hx b ((dense a b).mp dx)
      exact ⟨z.val,hz,zd⟩

/-- 从实际证书恢复原模型中的商偏序，供给定后继的提升直接使用。 -/
theorem il_pos_generic_read_l {c X R κ J q H : M.Domain} (S : Smdl_d I c X R)
    (K : (smdl_structure_l I (R := R) S.2.1).Models KP)
    (hk : M.mem κ X) (hj : M.mem J X) (h : Il_pos_generic_d X R κ J q H) :
    let N := smdl_structure_l I (R := R) S.2.1
    ∃ (a b : N.Domain), a.val = q ∧ M.MemberSubset H X ∧ Id_pos_carrier_d (M := N) ⟨κ,hk⟩ ⟨J,hj⟩ a ∧
      (∀ x y, Entry_d N x y b ↔ N.mem x a ∧ N.mem y a ∧ N.MemberSubset x y) ∧
      Generic_d N a b a (fun x => M.mem x.val H) := by
  let N := smdl_structure_l I (R := R) S.2.1
  let a : N.Domain := ⟨q,h.1⟩
  obtain_dep ⟨b,ord,_,_⟩ := id_quotient_order_l K a
  obtain_dep ⟨hx,pos,g⟩ := (il_pos_generic_iff_l Z S ⟨κ,hk⟩ ⟨J,hj⟩ a b ord).mp h
  exact_pack ⟨a,b,rfl,hx,pos,ord,g⟩

end YesMetaZFC.SetTheory.Pmax
