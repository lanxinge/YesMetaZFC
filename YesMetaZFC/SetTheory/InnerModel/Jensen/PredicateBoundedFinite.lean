import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import YesMetaZFC.SetTheory.Card.SmallEnumeration
import YesMetaZFC.SetTheory.Card.FiniteImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFinite
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Finite
import YesMetaZFC.SetTheory.CumulativeOmega

/-! # 有界嵌入与内部有限参数

实际嵌入图在地模型的 ω 上作归纳，逐点固定内部自然数。有限集合的枚举随图搬运，
因此像集的每个成员都来自原集合的一个实际成员。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 只用有界公式和背景模型的自然数归纳固定所有内部自然数。 -/
theorem Spred_s0map_d.nat_fixed_l (Z : M.Models ZF) {ω X A c R Y B d S j : M.Domain}
    (hw : M.IsOmega ω) (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (nt : M.MemberSubset ω X) :
    ∀ n, M.mem n ω → Rd_entry_d n n j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let φ : UnarySchema 1 := {code := closedₛ rd_entry0_m .newest .newest (.bound 1)}
  let ρ : Env M 1 := ⟨fun _ => j,fun _ => j⟩
  have sat n : φ.denote ρ n ↔ Rd_entry_d n n j := readₛ rd_entry0_sat_l Z.1 ..
  have all : ∀ n, M.mem n ω → φ.denote ρ n := by
    apply hw.induction _ (ZF.separation_exists_d Z φ ρ ω)
    · intro e he
      have eω := num_mem_l Z.1 hw (show Num_d 0 e from he)
      obtain_dep ⟨y,_,ey⟩ := f.inject.1.2.2 e (nt e eω)
      let ψ := num0_m 0 (.newest : Term 1)
      let ξ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
      have read x : Formula.satisfies (ξ x) ψ ↔ Num_d 0 x := num0_sat_l Z.1 0 (ξ x) .newest
      have same := Spred_s0map_d.base_l I k sx sy f tx ty (num0_delta_l 0 _)
        (num0_closed_l 0 .newest rfl) (ξ e) (ξ y) (fun _ => ey)
      have eq := num_unique_l Z.1 ((read y).mp (same.mp ((read e).mpr he))) he
      exact (sat e).mpr (eq ▸ ey)
    · intro n nw ih s ns
      obtain_dep ⟨s',ns',sw⟩ := hw.1.2 n nw
      have sm := Structure.SuccessorOf.eq Z.1 ns' ns ▸ sw
      obtain_dep ⟨y,_,sy'⟩ := f.inject.1.2.2 s (nt s sm)
      let ψ := KP.succ0_m (.bound 0 : Term 2) (.bound 1)
      let ξ (x : M.Domain) : Env M 2 := ⟨Fin.cases x (fun _ => n),fun _ => n⟩
      have read x : Formula.satisfies (ξ x) ψ ↔ M.SuccessorOf x n := KP.succ0_sat_l Z.1 (ξ x) (.bound 0) (.bound 1)
      have dp : ψ.IsDelta0 := KP.succ0_delta_l ..
      have cp : ψ.FreeClosed := KP.succ0_m_freeClosed _ _ rfl rfl
      have same := Spred_s0map_d.base_l I k sx sy f tx ty dp cp (ξ s) (ξ y) (Fin.cases sy' (fun _ => (sat n).mp ih))
      have eq := Structure.SuccessorOf.eq Z.1 ((read y).mp (same.mp ((read s).mpr ns))) ns
      exact (sat s).mpr (eq ▸ sy')
  exact fun n hn => (sat n).mp (all n hn)

variable (k : M.Models KP) in
private set_predicate Ra_fe_d / ra_fe_m (n P G) in M using k,k.1 :=
  ⟪fn0_sat_l(n,P,G) ∧ ∀ x ∈ P, ∃ i ∈ n, rd_entry0_sat_l(i,x,G)⟫

/-- 低层的有界图逐点搬运有限枚举，给出像集的全部成员。 -/
theorem Spred_s0map_d.finite_image_l (Z : M.Models ZF) {ω X A c R Y B d S j P Q : M.Domain}
    (hw : M.IsOmega ω) (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R)
    (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X) (nt : M.MemberSubset ω X)
    (pq : Rd_entry_d P Q j) (fin : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) :
    Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Q ∧ (∀ y, M.mem y Q ↔ ∃ x, M.mem x P ∧ Rd_entry_d x y j) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have nat := f.nat_fixed_l Z hw sx sy tx ty nt
  have pb := f.inject.1.input_mem_of_pairMember pq
  obtain_dep ⟨m,mw,le⟩ := fin
  obtain_dep ⟨n,G,nw,_,bij⟩ := ZF.small_enumeration_l I Z (ZF.omega_cardinal_l I Z hw) mw le
  have gx := rd_finite_seq_mem_l Z hw cl pb nw (bij.1.1.mono_target_l I (tx P pb))
  obtain_dep ⟨H,_,gh⟩ := f.inject.1.2.2 G gx
  let ρ (U F : M.Domain) : Env M 3 := ⟨fun l => [n,U,F].get l,fun _ => n⟩
  let ψ := ra_fe_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have read U F : Formula.satisfies (ρ U F) ψ ↔ Ra_fe_d n U F := readₛ ra_fe_sat_l k ..
  have dp : ψ.IsDelta0 := .conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..)))
  have cp : ψ.FreeClosed := ra_fe_m_freeClosed _ _ _ rfl rfl rfl
  have law := Spred_s0map_d.base_l I k sx sy f tx ty dp cp (ρ P G) (ρ Q H)
    (Fin.cases (nat n nw) (Fin.cases pq (Fin.cases gh (fun l => l.elim0))))
  have dst := (read Q H).mp (law.mp ((read P G).mpr ⟨fn0_of_function_l k bij.1.1,bij.2⟩))
  have arrow {x y i} (ix : Rd_entry_d i x G) (xy : Rd_entry_d x y j) : Rd_entry_d i y H := by
    let η (x F : M.Domain) : Env M 3 := ⟨fun l => [i,x,F].get l,fun _ => i⟩
    let p := rd_entry0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
    have read x F : Formula.satisfies (η x F) p ↔ Rd_entry_d i x F := readₛ rd_entry0_sat_l Z.1 ..
    have iw := hw.transitive k n nw i (bij.1.1.input_mem_of_pairMember ix)
    have dp : p.IsDelta0 := rd_entry0_delta_l ..
    have cp : p.FreeClosed := rd_entry0_m_freeClosed _ _ _ rfl rfl rfl
    have law := Spred_s0map_d.base_l I k sx sy f tx ty dp cp
      (η x G) (η y H) (Fin.cases (nat i iw) (Fin.cases xy (Fin.cases gh (fun l => l.elim0))))
    exact (read y H).mp (law.mp ((read x G).mpr ix))
  have finQ := ZF.finite_image_l I Z hw ⟨n,nw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ (fn0_function_l k dst.1) dst.2
  refine ⟨finQ,fun y => ?_⟩
  constructor
  · intro yq
    obtain_dep ⟨i,in',iy⟩ := dst.2 y yq
    obtain_dep ⟨x,xp,ix⟩ := bij.1.1.2.2 i in'
    obtain_dep ⟨z,_,xz⟩ := f.inject.1.2.2 x (tx P pb x xp)
    have eq := (fn0_function_l k dst.1).1.2 i z y (arrow ix xz) iy
    exact ⟨x,xp,eq ▸ xz⟩
  · rintro ⟨x,xp,xy⟩
    obtain_dep ⟨i,_,ix⟩ := bij.2 x xp
    exact (dst.1.bound_l (arrow ix xy)).2

/-- 有限语法数据与固定程序常数都在 Vω 中，由实际有界嵌入逐点固定。 -/
theorem Spred_s0map_d.hf_fixed_l (Z : M.Models ZF) {ω X A c R Y B d S j V : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) ω V)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cl : Rd_closed_d X) (nt : M.MemberSubset ω X) :
    ∀ x, M.mem x V → Rd_entry_d x x j := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tv := v_transitive_l I rank
  obtain_dep ⟨a,ax⟩ := sx.1.2.1
  let ρ : Env M 2 := ⟨Fin.cases V (fun _ => j),fun _ => V⟩
  let φ : UnarySchema 2 := {code := closedₛ .imp (.mem .newest (.bound 1)) (rd_entry0_m .newest .newest (.bound 2))}
  have sat x : φ.denote ρ x ↔ (M.mem x V → Rd_entry_d x x j) := by
    simp only [φ,schema_read,Formula.satisfies_imp_iff,Formula.satisfies_mem_iff,rd_entry0_sat_l Z.1]
    rfl
  have all := ZF.mem_ind_l M Z I φ ρ (by
    intro x ih
    apply (sat x).mpr
    intro xv
    have fix y (yx : M.mem y x) := (sat y).mp (ih y yx) (tv x xv y yx)
    have fin := ZF.v_omega_member_finite_l Z hw rank xv
    have xx := rd_finite_mem_l Z hw cl ax fin (fun y yx => f.inject.1.input_mem_of_pairMember (fix y yx))
    obtain_dep ⟨y,_,xy⟩ := f.inject.1.2.2 x xx
    have spec := (f.finite_image_l Z hw sx sy tx ty cl nt xy fin).2
    have eq := Z.1.eq_of_same_members y x fun z => (spec z).trans ⟨fun ⟨u,ux,uz⟩ =>
      f.inject.1.1.2 u u z (fix u ux) uz ▸ ux,fun zx => ⟨z,zx,fix z zx⟩⟩
    exact eq ▸ xy)
  exact fun x hx => (sat x).mp (all x) hx

end YesMetaZFC.SetTheory.InnerModel
