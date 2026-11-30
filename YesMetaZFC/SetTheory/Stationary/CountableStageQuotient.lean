import YesMetaZFC.SetTheory.Stationary.CountableStageImage

/-! # 上商中的阶段像是实际低塔商 -/

namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 扩张中的低塔投影及成员关系是同一个上商的实际限制。 -/
theorem fe_stage_quotient_l (hZF : M.Models ZF) (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    {ω δ V₀ V W Q P R S : M.Domain} {G : M.Domain → Prop} {A q C L B H : E.Domain}
    (hω : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP hZF)) δ V₀)
    (carrier : Ct_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω V₀ Q)
    (upper : Ft_carrier_d (kp_pair_l (ZF.modelsKP hZF)) ω W P)
    (lowOrder : ∀ a b, Entry_d M a b R ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
    (low : Generic_d M Q R Q (fun a => M.mem a Q ∧ G a))
    (highOrder : ∀ a b, Entry_d M a b S ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M := M) a b)
    (high : Generic_d M P S P G)
    (trace : ∀ y, E.mem y H ↔ ∃ a, M.mem a Q ∧ G a ∧ e a = y)
    (quot : Fe_quotient_d hZF (G := G) e V A q C L) (stage : Fe_stage_d (e V) A q (e Q) B) :
    ∃ A' q' L', Fe_quotient_d hZF (G := fun a => M.mem a Q ∧ G a) e V A' q' B L' ∧
      (∀ x y, Rd_entry_d x y q' ↔ E.mem x A' ∧ Rd_entry_d x y q) ∧
      ∀ x y, Rd_entry_d x y L' ↔ E.mem x B ∧ E.mem y B ∧ Rd_entry_d x y L := by
  let I := kp_pair_l (ZF.modelsKP hZF)
  let J := kp_pair_l (ZF.modelsKP hE)
  let G₀ := fun a => M.mem a Q ∧ G a
  have hH y : E.mem y H ↔ ∃ a, G₀ a ∧ e a = y :=
    (trace y).trans ⟨fun ⟨a,ha,hg,eq⟩ => ⟨a,⟨ha,hg⟩,eq⟩,
      fun ⟨a,⟨ha,hg⟩,eq⟩ => ⟨a,ha,hg,eq⟩⟩
  obtain ⟨A',allowed⟩ := fe_allowed_exists_l hE (e V) (e V) H
  have reps x : E.mem x A' ↔ ∃ r : Ft_rep_m I G₀, Fe_bounded_d hZF V r ∧ e r.graph = x := by
    constructor
    · intro hx
      obtain ⟨r,hr,fr,eq⟩ := fe_allowed_rep_l hZF hE.1 e inj full hH allowed hx
      exact ⟨r,⟨hr,fr⟩,eq⟩
    · rintro ⟨r,hr,rfl⟩
      exact (fe_allowed_read_l hZF.1 hE.1 e inj full hH allowed r.graph).mpr
        ⟨hr.1,r.condition,r.generic,hr.2⟩
  have into : E.MemberSubset A' A := by
    intro x hx
    obtain ⟨r,hr,eq⟩ := (reps x).mp hx
    exact (quot.representatives x).mpr ⟨ct_factor_rep_l hZF r,hr,eq⟩
  obtain ⟨q',rel,restrict⟩ := ZF.exists_restriction hE J q A'
  have image y : E.mem y B ↔ ∃ x, Rd_entry_d x y q' := by
    constructor
    · intro hy
      obtain ⟨r,hr,ha,edge⟩ := (fe_stage_read_l hZF hE.1 e inj full quot stage y).mp hy
      let s : Ft_rep_m I G₀ := ⟨r.condition,r.support,r.union,r.graph,r.function,r.domain,⟨ha,r.generic⟩⟩
      exact ⟨e r.graph,(restrict _ _).mpr ⟨(reps _).mpr ⟨s,hr,rfl⟩,edge⟩⟩
    · rintro ⟨x,hx⟩
      obtain ⟨hxA,edge⟩ := (restrict _ _).mp hx
      obtain ⟨r,hr,rfl⟩ := (reps x).mp hxA
      exact (fe_stage_read_l hZF hE.1 e inj full quot stage y).mpr
        ⟨ct_factor_rep_l hZF r,hr,r.generic.1,edge⟩
  have fn : Fn0_d A' B q' := by
    have fq := fn0_function_l (ZF.modelsKP hE) quot.function
    refine fn0_of_function_l (ZF.modelsKP hE) ⟨⟨rel,fun x y z hy hz => ?_⟩,fun x => ?_,fun x hx => ?_⟩
    · exact fq.1.2 x y z ((restrict x y).mp hy).2 ((restrict x z).mp hz).2
    · constructor
      · intro hx
        obtain ⟨y,_,hy⟩ := fq.2.2 x (into x hx)
        exact ⟨y,(restrict x y).mpr ⟨hx,hy⟩⟩
      · rintro ⟨y,hy⟩
        exact ((restrict x y).mp hy).1
    · obtain ⟨y,_,hy⟩ := fq.2.2 x (into x hx)
      have edge := (restrict x y).mpr ⟨hx,hy⟩
      exact ⟨y,(image y).mpr ⟨x,edge⟩,edge⟩
  let ρ : Env E 1 := ⟨fun _ => L,fun _ => B⟩
  let φ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  obtain ⟨L',relation,read⟩ := ZF.exists_setRelationOn_of_denote hE J φ ρ B
  have lr x y : Rd_entry_d x y L' ↔ E.mem x B ∧ E.mem y B ∧ Rd_entry_d x y L := by
    exact (read x y).trans (and_congr_right fun _ => and_congr_right fun _ =>
      readₛ rd_entry0_sat_l hE.1 ((ρ.push x).push y) (.bound 1) .newest (.bound 2))
  refine ⟨A',q',L',⟨reps,fn,image,?_,?_,?_⟩,restrict,lr⟩
  · intro p hp
    obtain ⟨x,y,code⟩ := relation.1 p hp
    obtain ⟨hx,hy,_⟩ := (lr x y).mp ⟨p,code,hp⟩
    exact ⟨x,y,code,hx,hy⟩
  · intro r s x y hr hs rx sy
    let rt := ct_factor_rep_l hZF r
    let st := ct_factor_rep_l hZF s
    have highEq := quot.equality rt st x y hr hs ((restrict _ _).mp rx).2 ((restrict _ _).mp sy).2
    apply highEq.trans
    let k := ct_factor_l hZF lowOrder low highOrder high
    have mon := ct_factor_injective_l hZF lowOrder low highOrder high hω rank carrier upper
    exact (ft_class_eq_l hZF highOrder high rt st).symm.trans
      ((show k (ft_class_l hZF lowOrder low r) = k (ft_class_l hZF lowOrder low s) ↔
          ft_class_l hZF lowOrder low r = ft_class_l hZF lowOrder low s from ⟨fun h => mon h,congrArg k⟩).trans
        (ft_class_eq_l hZF lowOrder low r s))
  · intro r s x y hr hs rx sy
    rw [lr,and_iff_right (fn.bound_l rx).2,and_iff_right (fn.bound_l sy).2]
    refine (quot.membership (ct_factor_rep_l hZF r) (ct_factor_rep_l hZF s) x y hr hs
      ((restrict _ _).mp rx).2 ((restrict _ _).mp sy).2).trans ?_
    exact ct_factor_member_l hZF lowOrder low highOrder high hω rank carrier upper
      (ft_class_l hZF lowOrder low r) (ft_class_l hZF lowOrder low s)

end YesMetaZFC.SetTheory.Stationary
