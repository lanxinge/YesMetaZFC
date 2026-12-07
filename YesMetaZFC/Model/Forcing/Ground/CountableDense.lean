import YesMetaZFC.Model.Forcing.Order.GenericTreeGround
import YesMetaZFC.Model.Forcing.TwoStep.Basic

/-! # 旧稠密族可数时的地模型泛型

在目标中枚举旧地模型的全部全局稠密集。依赖选择从指定正条件出发，
在原偏序的正条件部分生成实际滤子，再用完整的地包含映射读回泛型性。
-/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

theorem gg_countable_dense_l (K : M.Models KP) (ZN : N.Models ZF)
    (e : M.Domain → N.Domain) (inj : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω Q T z D p : M.Domain} (O : Cond_order_d M Q T z)
    (family : ∀ E, M.mem E D ↔ Dense_set_d M Q T z E)
    (hw : N.IsOmega (e ω)) (dc : Dc_d (kp_pair_l (ZF.modelsKP ZN)) (e ω))
    (count : N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZN)) (e D) (e ω))
    (hp : M.mem p Q) (nz : p ≠ z) :
    ∃ H, N.mem (e p) H ∧ N.MemberSubset H (e Q) ∧
      Generic_d M Q T z (fun q => N.mem (e q) H) := by
  let Kₙ := ZF.modelsKP ZN
  let J := kp_pair_l (ZF.modelsKP ZN)
  have em {a b} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e inj full
  obtain ⟨s, hs⟩ := KP.exists_singleton K z
  obtain ⟨A, hA⟩ := KP.difference_exists_d K s Q
  have positive q : M.mem q A ↔ M.mem q Q ∧ q ≠ z :=
    (hA q).trans (and_congr_right fun _ => not_congr (hs q))
  have aD : M.mem A D := (family A).mpr
    ⟨fun q => (positive q).mp, fun q hq h => ⟨q,below_refl_l O hq h,(positive q).mpr ⟨hq,h⟩⟩⟩
  obtain ⟨i, hi⟩ := count
  obtain_dep ⟨d, hd, retract⟩ := ZF.injection_retract_l J ZN hi (fun _ h => h) (em.mpr aD)
  have onto : N.IsSetSurjectiveOnto J d (e ω) (e D) := by
    intro x hx
    obtain_dep ⟨n, hn, xn⟩ := hi.1.2.2 x hx
    exact ⟨n,hn,retract x n xn⟩
  have pos x : N.mem x (e A) ↔ N.mem x (e Q) ∧ x ≠ e z := by
    constructor
    · rintro h
      obtain ⟨q,hq,rfl⟩ := (full A x).mp h
      exact ⟨em.mpr ((positive q).mp hq).1,fun eq => ((positive q).mp hq).2 (inj eq)⟩
    · rintro ⟨h,ne⟩
      obtain ⟨q,hq,rfl⟩ := (full Q x).mp h
      exact em.mpr ((positive q).mpr ⟨hq,fun eq => ne (congrArg e eq)⟩)
  have L := image_cond_order_l K ZN.1 e inj full O
  have pre : Preord_d N (e A) (e T) :=
    ⟨fun x hx => L.refl x ((pos x).mp hx).1,
      fun x y z hx hy hz => L.trans x y z ((pos x).mp hx).1 ((pos y).mp hy).1 ((pos z).mp hz).1⟩
  obtain_dep ⟨R, edge, order, _, _⟩ := preord_order_l ZN pre
  have dense E (hE : N.mem E (e D)) : Dense_set_d N (e A) R (e A) E := by
    obtain ⟨F,hF,rfl⟩ := (full D E).mp hE
    have ground := image_global_dense_kp_l ZN.1 e inj full K ((family F).mp hF)
    refine ⟨fun q hq => ⟨(pos q).mpr (ground.1 q hq),?_⟩,fun q hq _ => ?_⟩
    · exact fun eq => KP.mem_irrefl_d Kₙ (e A) (eq ▸ (pos q).mpr (ground.1 q hq))
    · obtain_dep ⟨r,hr,rE⟩ := ground.2 q ((pos q).mp hq).1 ((pos q).mp hq).2
      have rA := (pos r).mpr ⟨hr.1,hr.2.1⟩
      exact ⟨r,⟨rA,fun eq => KP.mem_irrefl_d Kₙ (e A) (eq ▸ rA),
        (edge r q).mpr ⟨rA,hq,hr.2.2⟩⟩,rE⟩
  obtain_dep ⟨H, pH, hH⟩ := countable_filter_l ZN order hw dc dense hd onto (em.mpr ((positive p).mpr ⟨hp,nz⟩))
  have proper q (hq : N.mem q H) := (pos q).mp (hH.proper q hq).1
  have g : Gset_d (e Q) (e T) (e z) (e D) H := by
    refine ⟨proper,hH.inhabited,?_,?_,fun q hq E hE _ => hH.meets q hq E hE
      (fun r hr => (dense E hE).2 r hr.1 hr.2.1)⟩
    · intro q r hq hr qr
      have ne : r ≠ e z := fun eq => (proper q hq).2 (L.zero q (proper q hq).1 (eq ▸ qr))
      have rA := (pos r).mpr ⟨hr,ne⟩
      exact hH.upward q r hq rA ((edge q r).mpr ⟨(hH.proper q hq).1,rA,qr⟩)
    · intro q r hq hr
      obtain_dep ⟨s,hs,sq,sr⟩ := hH.directed q r hq hr
      exact ⟨s,hs,((edge s q).mp sq).2.2,((edge s r).mp sr).2.2⟩
  exact ⟨H,pH,fun q hq => (proper q hq).1,
    g.ground_global_kp_l ZN.1 e inj full K O (fun E hE => em.mpr ((family E).mpr hE))⟩

end YesMetaZFC.Model.Forcing.Internal
