import YesMetaZFC.SetTheory.Pmax.Iteration.RelationSuccessorNormalize
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 原后继的单集合记录及有界读法 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
set_predicate Il_succ_row0_d / il_succ_row0_m (p ω L C X R κ J H a₀ B₀ T₀ j₀ w:20) in M using kp, kp.1 :=
  ⟪rt_tuple0_sat_l(w,p) ∧
    w[1] ⊆ X ∧ (∀ x ∈ X, x ∈ w[1] ↔ rd_entry0_sat_l(x,κ,R)) ∧
    (∀ x ∈ w[1] , rd_entry0_sat_l(x,x,w[2])) ∧
    Il_succ0_d(ω,L,C,X,R,κ,J,H,a₀,B₀,T₀,j₀,
      selectₛ(w,fun i : Fin 12 => i.castAdd 8), selectₛ(w,(Fin.natAdd 12 : Fin 8 → Fin 20)))⟫

theorem il_succ_row0_delta_l {n} (p ω L C X R κ J H a₀ B₀ T₀ j₀ : Term n) (w : Fin 20 → Term n) :
    (il_succ_row0_m p ω L C X R κ J H a₀ B₀ T₀ j₀ w).IsDelta0 :=
  .conj (rt_tuple0_delta_l ..) (.conj (.atom _ _ _) (.conj
    (.forallMem _ (.iff (.mem _ _) (rd_entry0_delta_l ..)))
    (.conj (.forallMem _ (rd_entry0_delta_l ..)) (il_succ0_delta_l ..))))

/-- 二十列的原档案共用一条实际记录，读出的所有列都位于同一给定集合。 -/
noncomputable def il_succ_record0_m {n} (S p ω L C X R κ J H a₀ B₀ T₀ j₀ : Term n) : Formula 1 n :=
  rt_bexists_m 20 S (il_succ_row0_m (rt_lift_m 20 p) (rt_lift_m 20 ω) (rt_lift_m 20 L)
    (rt_lift_m 20 C) (rt_lift_m 20 X) (rt_lift_m 20 R) (rt_lift_m 20 κ) (rt_lift_m 20 J)
    (rt_lift_m 20 H) (rt_lift_m 20 a₀) (rt_lift_m 20 B₀) (rt_lift_m 20 T₀) (rt_lift_m 20 j₀)
    (fun i => .bound ⟨i.val,by omega⟩))

theorem il_succ_record0_delta_l {n} (S p ω L C X R κ J H a₀ B₀ T₀ j₀ : Term n) :
    (il_succ_record0_m S p ω L C X R κ J H a₀ B₀ T₀ j₀).IsDelta0 :=
  rt_bexists_delta_l S (il_succ_row0_delta_l ..)

@[simp] theorem il_succ_record0_closed_l {n} (S p ω L C X R κ J H a₀ B₀ T₀ j₀ : Term n)
    (hS : S.freeSupport = []) (hp : p.freeSupport = []) (hw : ω.freeSupport = [])
    (hL : L.freeSupport = []) (hC : C.freeSupport = []) (hX : X.freeSupport = [])
    (hR : R.freeSupport = []) (hk : κ.freeSupport = []) (hJ : J.freeSupport = [])
    (hH : H.freeSupport = []) (ha : a₀.freeSupport = []) (hB : B₀.freeSupport = [])
    (hT : T₀.freeSupport = []) (hj : j₀.freeSupport = []) :
    (il_succ_record0_m S p ω L C X R κ J H a₀ B₀ T₀ j₀).FreeClosed := by
  apply rt_bexists_closed_l _ _ hS
  apply il_succ_row0_m_freeClosed <;> simp [rt_lift_m, *]

noncomputable def Il_succ_record0_d (kp : M.Models KP) (S p ω L C X R κ J H a₀ B₀ T₀ j₀ : M.Domain) : Prop :=
  ∃ w : Fin 20 → M.Domain, (∀ i, M.mem (w i) S) ∧ Il_succ_row0_d kp p ω L C X R κ J H a₀ B₀ T₀ j₀ w

theorem il_succ_record0_sat_l (kp : M.Models KP) {n} (ρ : Env M n)
    (S p ω L C X R κ J H a₀ B₀ T₀ j₀ : Term n) :
    Formula.satisfies ρ (il_succ_record0_m S p ω L C X R κ J H a₀ B₀ T₀ j₀) ↔
      Il_succ_record0_d kp (S.eval ρ) (p.eval ρ) (ω.eval ρ) (L.eval ρ) (C.eval ρ)
        (X.eval ρ) (R.eval ρ) (κ.eval ρ) (J.eval ρ) (H.eval ρ)
        (a₀.eval ρ) (B₀.eval ρ) (T₀.eval ρ) (j₀.eval ρ) := by
  unfold il_succ_record0_m Il_succ_record0_d
  refine (rt_bexists_sat_l ρ S _).trans (exists_congr fun w => and_congr_right fun _ => ?_)
  have read : (fun i : Fin 20 => (.bound ⟨i.val,by omega⟩ : Term (n+20)).eval (rt_push_d ρ 20 w)) = w :=
    funext (rt_push_new_l ρ w)
  simp only [il_succ_row0_sat_l kp,rt_lift_eval_l,read]

set_predicate_rule Il_succ_record0_d := il_succ_record0_sat_l

theorem Il_succ_record0_d.target_l {kp : M.Models KP} {S p ω L C X R κ J H a B T j : M.Domain}
    (h : Il_succ_record0_d kp S p ω L C X R κ J H a B T j) : Smdl0_d a B T := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,target,_⟩ := h
  exact target

variable (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 规范档案可存为一个实际记录，进入任一包含它的实际传递集合后仍通过原检验。 -/
theorem il_succ_record0_exists_l {ω L C P c X R κ J H a₀ B₀ T₀ j₀ : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R) (κX : M.mem κ X)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (th : Sc_theory_d I ω X R) (unif : Sc_uniform_d I ω X R κ)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (sizeX : M.CardinalLessOrEqual I X ω) (h : Il_succ_d I ω c X R κ J H a₀ B₀ T₀ j₀) :
    ∃ p, ∀ S, M.TransitiveSet S → M.mem p S → Il_succ_record0_d kp S p ω L C X R κ J H a₀ B₀ T₀ j₀ := by
  obtain_dep ⟨u,v,_,cut,id,_,check⟩ := (il_succ0_normal_l Z hw src κX kX th unif prod ops codes sizeX).mp h
  let w (i : Fin 20) : M.Domain := Fin.addCases (m := 12) (n := 8) (motive := fun _ => M.Domain) u v i
  obtain_dep ⟨p,rec⟩ := rt_tuple_exists_l kp w
  refine ⟨p,fun S tr hp => ⟨w,Rt_tuple_d.members_l (k := 19) (v := w) rec tr hp,rec,?_,?_,?_,?_⟩⟩
  · exact fun x hx => (src.2.2.2 x κ ((cut x).mp hx)).1
  · exact fun x _ => cut x
  · exact fun x hx => (id x x).mpr ⟨hx,rfl⟩
  · exact check

/-- 检验接受的单集合档案恢复原滤子和原指定后继。 -/
theorem Il_succ_record0_d.read_l {S p ω L C P c X R κ J H a₀ B₀ T₀ j₀ : M.Domain}
    (hw : M.IsOmega ω) (src : Smdl_d I c X R)
    (ext : Extensional (smdl_structure_l I (R := R) src.2.1))
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (h : Il_succ_record0_d kp S p ω L C X R κ J H a₀ B₀ T₀ j₀) :
    Il_succ_d I ω c X R κ J H a₀ B₀ T₀ j₀ := by
  obtain_dep ⟨w,_,_,_,_,_,check⟩ := h
  exact check.read_l Z hw src ext prod ops codes

end YesMetaZFC.SetTheory.Pmax
