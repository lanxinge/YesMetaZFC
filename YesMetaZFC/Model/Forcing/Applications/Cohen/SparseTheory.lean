import YesMetaZFC.Model.Forcing.Applications.Cohen.SparseWorlds
import YesMetaZFC.Model.SetTheory.Multiverse.JointDecision

/-! # 有相同完整标准型的 Cohen 读数仍可两两不能共处 -/
namespace YesMetaZFC.Model.Forcing.Internal.SparseCohen
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Multiverse.SparseTrace
universe u
open YesMetaZFC.SetTheory.Multiverse
variable {M : Structure.{u}} {n : Nat} {ω Y B R o l : M.Domain}

/-- 在实际商扩张中，赋值的第零列是指定实数，其余列是预先给定的地面参数。
T 记录全部外部标准公式的真值。 -/
defₛ Pointed_l (M : Structure.{u}) (Z : M.Models ZF) (ω B R : M.Domain)
    (a : Fin n → M.Domain) (x : M.Domain → Prop) (T : Formula 1 (n+1) → Prop)
    (U : M.Domain → Prop) : Prop :=
  let E := extension_l M Z B R B U
  ∃ e : M.Domain → E.Domain, Function.Injective e ∧
    (∀ d y, E.mem y (e d) ↔ ∃ i, M.mem i d ∧ e i = y) ∧
    (∀ d, Gval_d M B R B U d (e d)) ∧
    ∃ η : Env E (n+1), (∀ i, η.bound i.succ = e (a i)) ∧
      (∀ y, E.mem y (η.bound 0) ↔ ∃ i, M.mem i ω ∧ x i ∧ e i = y) ∧
      ∀ φ, φ.FreeClosed → (Formula.satisfies η φ ↔ T φ)

namespace Coin
variable {Z : M.Models ZF} (c : Coin M Z ω Y B R o l) {U : M.Domain → Prop}
include c

/-- 可在原滤中固定一条条件，令其所有泛型共用一个带参数的完整标准型。 -/
theoremₛ cone_l (sat : Mv_saturated_d (FirstOrderSemantics.model_l M))
    (G : Generic_d M B R B U) (a : Fin n → M.Domain) :
    ∃ q T, U q ∧ ∀ {V}, Generic_d M B R B V → V q → ∀ {x},
      (∀ i, M.mem i ω → (Bit_l M l V i ↔ x i)) → Pointed_l M Z ω B R a x T V := by
  obtain ⟨u,empty,_⟩ := c.nat.1.1
  have ub := (c.cond u).mpr (ZF.fn_empty_l (kp_pair_l (ZF.modelsKP Z)) Z c.nat empty)
  have top {V} (H : Generic_d M B R B V) : V u := by
    obtain ⟨p,v⟩ := H.inhabited
    exact H.upward _ _ v ub ((c.le p u).mpr
      ⟨(H.proper _ v).1,ub,fun x h => (empty x h).elim⟩)
  obtain ⟨t,nt,read⟩ := c.name_l ub
  obtain ⟨ρ,params,names⟩ := check_env_l Z ub a
  let σ := ρ.push t
  have allNames (v : Term (n+1)) : Name_d M B (v.eval σ) := by
    cases v with
    | free i => exact names (.free i)
    | bound i =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact nt
      · exact names (.bound j)
  obtain ⟨q,inG,same⟩ := Joint.in_filter_l Z c.nat sat c.order σ G
  let T (φ : Formula 1 (n+1)) :=
    Formula.satisfies (qenv_l (B := B) (R := R) (z := B) (U := U) Z σ allNames) φ
  have law {V} (H : Generic_d M B R B V) (inV : V q) {x}
      (bits : ∀ i, M.mem i ω → (Bit_l M l V i ↔ x i)) :
      Pointed_l M Z ω B R a x T V := by
    obtain ⟨e,ck,full,inj⟩ := check_map_l c.order Z H (top H)
    let η := qenv_l (R := R) (z := B) (U := V) Z σ allNames
    have val := qenv_val_l (R := R) (z := B) (U := V) Z σ allNames
    refine ⟨e,inj,full,fun d => (gval_check_map_l c.order Z H (top H) e ck d _).mpr rfl,
      η,?_,?_,?_⟩
    · intro i
      exact qval_unique_l (val (.bound i.succ)) (ck _ _ (params i))
    · intro y
      refine (read H (top H) e ck _ (val .newest) y).trans ?_
      exact exists_congr fun i => and_congr_right fun iw => and_congr_left
        (fun _ => bits i iw)
    · intro φ fc
      exact (same H inV _ η (qenv_val_l Z σ allNames) val φ fc).symm
  exact ⟨q,T,inG,fun H v _ b => law H v b⟩

/-- 任取一条实际泛型。固定参数后，所有消息都能保留原实数的标准一阶型。 -/
theoremₛ pointed_l (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (sat : Mv_saturated_d (FirstOrderSemantics.model_l M)) (G : Generic_d M B R B U)
    {b} (bw : M.mem b ω) (a : Fin n → M.Domain) :
    ∃ h T, Marks_l M ω h ∧ (∀ j, M.mem b (h j)) ∧
      Pointed_l M Z ω B R a (Bit_l M l U) T U ∧
      ∀ r : Nat → Prop, ∃ V, Generic_d M B R B V ∧
        (∀ i, M.mem i ω → (Bit_l M l V i ↔ Twist_l h (Bit_l M l U) r i)) ∧
        Pointed_l M Z ω B R a (Twist_l h (Bit_l M l U) r) T V := by
  obtain ⟨q,T,inG,law⟩ := c.cone_l sat G a
  obtain ⟨h,marks,high,all⟩ := c.anchored_l count G inG bw
  refine ⟨h,T,marks,high,law G inG (fun _ _ => Iff.rfl),?_⟩
  intro r
  obtain ⟨V,H,v,rd⟩ := all r
  exact ⟨V,H,rd,law H v rd⟩

end Coin
/-- 同一组旧参数下，给出相同完整型的连续统多个实际读数。
保持原自然数序时，两条可以共同出现当且仅当消息相同。 -/
theoremₛ same_type_family_l (Z : M.Models ZFC)
    (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (sat : Mv_saturated_d (FirstOrderSemantics.model_l M))
    (hw : M.IsOmega ω) {b} (bw : M.mem b ω) (P : M.Domain) (a : Fin n → M.Domain) :
    ∃ Y B R o l, Coin M (ZFC.models_zf_l Z) ω Y B R o l ∧
      ∃ h x T, Marks_l M ω h ∧ (∀ j, M.mem b (h j)) ∧
      (∀ r : Nat → Prop,
        let y := Twist_l h x r
        Agree_l M b y (fun i => M.mem i P) ∧ Added_l M Z ω B R l y ∧
        ∃ V, Generic_d M B R B V ∧ (∀ i, M.mem i ω → (Bit_l M l V i ↔ y i)) ∧
          Pointed_l M (ZFC.models_zf_l Z) ω B R a y T V) ∧
      (∀ r t, Together_l M ω (Twist_l h x r) (Twist_l h x t) ↔ TailEq_l r t) ∧
      (∀ r t, Together_l M ω (Twist_l h x (repeat_l r)) (Twist_l h x (repeat_l t)) ↔ r = t) := by
  let z := ZFC.models_zf_l Z
  let kp := ZF.modelsKP z
  have ns := gh_nonstandard_l kp hw sat
  obtain ⟨Y,B,R,o,l,c,ob⟩ := coin_exists_l z hw
  obtain ⟨d,onto⟩ := count
  have ne : o ≠ B := fun e => KP.mem_irrefl_d kp _ (e ▸ ob)
  obtain ⟨_,G,_⟩ := internal_generic_l c.order d onto ob ne
  obtain ⟨U,u,read⟩ := c.prescribe_l G bw P
  obtain ⟨h,T,marks,above,_,all⟩ := c.pointed_l ⟨d,onto⟩ sat u bw a
  let x := Bit_l M l U
  have added r : Added_l M Z ω B R l (Twist_l h x r) := by
    obtain ⟨V,g,v,_⟩ := all r
    exact c.added_l Z ns g v
  have link r := together_iff_l hw ns marks (added r)
  refine ⟨Y,B,R,o,l,c,h,x,T,marks,above,fun r => ⟨?_,added r,all r⟩,link,
    fun r t => (link _ _).trans (repeat_iff_l r t)⟩
  intro i ib
  have none : ¬ MarksOn_l h r i := by
    rintro ⟨j,_,rfl⟩
    exact KP.mem_irrefl_d kp _ (((hw.isOrdinal kp).mem bw).transitive _ ib _ (above j))
  simp [Twist_l,Diff_l,none,x,read i ib]

end YesMetaZFC.Model.Forcing.Internal.SparseCohen
