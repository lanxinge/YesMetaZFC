import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryDiagramCheck
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryRecordCheck
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationLimitCheck

/-! # 原迭代图、后继档案与极限生成的同一有界检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (kp : M.Models KP) in
set_predicate Il_history0_d / il_history0_m (S ω L C α T Q G z κ J H D W A U B) in M using kp, kp.1 :=
  ⟪Formula.satisfies_isTransitive_iff(S) ∧ Q ∈ S ∧ G ∈ S ∧ H ∈ S ∧
    (∀ p ∈ H, ∃ x ∈ S, ∃ y ∈ S, kpair0_sat_l(p,x,y)) ∧
    (∀ x ∈ S, ∀ y ∈ S, ∀ v ∈ S, rd_entry0_sat_l(x,y,H) → rd_entry0_sat_l(x,v,H) →
      Formula.satisfies_extensionalEq_iff_eq(y,v)) ∧
    Il_history_diagram0_d(S,ω,L,C,α,T,Q,G,U,B) ∧ Il_history_successors0_d(S,ω,L,C,α,Q,G,z,κ,J,H,D,W,A) ∧
    Il_input_limits0_d(α,Q,G)⟫

theorem il_history0_delta_l {n} (S ω L C α T Q G z κ J H D W A U B : Term n) :
    (il_history0_m S ω L C α T Q G z κ J H D W A U B).IsDelta0 := by
  refine .conj (Formula.isTransitive_delta0 S) (.conj (.mem _ _) (.conj (.mem _ _) (.conj (.mem _ _) ?_)))
  refine .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..)))) ?_
  refine .conj (.forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (rd_entry0_delta_l ..) (.atom _ _ _)))))) ?_
  exact .conj (il_history_diagram0_delta_l ..) (.conj (il_history_successors0_delta_l ..) (il_input_limits0_delta_l ..))

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 同一组参数固定原关系码和原图。读回全部后继时只需原根的 KP，
    各源行的 KP 从已核验的原根箭头传递。 -/
theorem Il_history0_d.read_l {S ω L C P α T Q G z κ J H D W A U B c X R : M.Domain}
    (hw : M.IsOmega ω) (root : Rd_entry_d z c Q) (src : Smdl_d I c X R)
    (kX : (smdl_structure_l I (R := R) src.2.1).Models KP)
    (prod : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (h : Il_history0_d kp S ω L C α T Q G z κ J H D W A U B) :
    It_diagram_d I ω α T Q G ∧ (∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T) ∧
      Il_input_successors_d Z ω α Q G z κ J H ∧ Il_input_limits_d Z α Q G := by
  obtain ⟨tr,qS,gS,hS,pairs,unique,diagram,succ,lim⟩ := h
  have fn : M.IsSetFunction I H := by
    refine ⟨fun p pH => ?_,?_⟩
    · obtain ⟨x,_,y,_,xy⟩ := pairs p pH
      exact ⟨x,y,xy⟩
    · intro x y v xy xv
      have l := rd_entry_transitive_l tr hS xy
      have r := rd_entry_transitive_l tr hS xv
      exact unique x l.1 y l.2 v r.2 xy xv
  obtain ⟨diag,lin,_⟩ := (il_history_diagram0_iff_l Z hw tr qS gS prod ops codes).mp diagram
  exact ⟨diag,lin,succ.read_l Z hw diag root src kX fn prod ops codes,(il_input_limits0_iff_l Z).mp lim⟩

variable (ZC : M.Models ZFC)
local notation "Z'" => ZFC.models_zf_l ZC
local notation "kp'" => ZF.modelsKP (ZFC.models_zf_l ZC)
local notation "I'" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))

/-- 从实际可数原迭代取得一份通过完整检验的档案。后继及箭头两表都保留其可数精确值域，
    并在同一个真实传递集合中验证。 -/
theorem il_history0_l {ω L C P α T Q G z c X R κ J H : M.Domain}
    (hw : M.IsOmega ω) (diag : It_diagram_d I' ω α T Q G)
    (linear : ∀ k i, M.mem i α → M.mem k i → Rd_entry_d k i T)
    (hz : M.mem z α) (empty : ∀ x, ¬ M.mem x z)
    (root : Rd_entry_d z c Q) (src : Smdl_d I' c X R) (κX : M.mem κ X) (JX : M.mem J X)
    (kX : (smdl_structure_l I' (R := R) src.2.1).Models KP)
    (theory : Sc_theory_d I' ω X R) (uniform : Sc_uniform_d I' ω X R κ)
    (steps : Il_input_successors_d Z' ω α Q G z κ J H) (limits : Il_input_limits_d Z' α Q G)
    (sizeα : M.CardinalLessOrEqual I' α ω) (sizeX : M.CardinalLessOrEqual I' X ω)
    (prod : M.IsCartesianProduct I' P ω ω) (ops : M.IsCartesianProduct I' L ω P) (codes : Scode_d I' ω C) :
    ∃ S D W A U B, M.IsRangeOf I' W A ∧ M.IsRangeOf I' U B ∧ M.CardinalLessOrEqual I' W ω ∧
      M.CardinalLessOrEqual I' U ω ∧ Il_history0_d kp' S ω L C α T Q G z κ J H D W A U B ∧
      ∀ S', M.TransitiveSet S' → M.mem Q S' → M.mem G S' → M.mem H S' →
        M.MemberSubset W S' → M.MemberSubset U S' → Il_history0_d kp' S' ω L C α T Q G z κ J H D W A U B := by
  obtain ⟨U,B,rB,sizeB,arrows⟩ := il_history_arrows0_l ZC hw diag sizeα codes
  obtain ⟨D,W,A,rA,sizeA,succ⟩ := il_history_successors0_l ZC hw diag linear hz empty root src κX JX kX
    theory uniform steps limits sizeα sizeX prod ops codes
  have verify S (tr : M.TransitiveSet S) (qS : M.mem Q S) (gS : M.mem G S) (hS : M.mem H S)
      (wS : M.MemberSubset W S) (uS : M.MemberSubset U S) :
      Il_history0_d kp' S ω L C α T Q G z κ J H D W A U B := by
    have hstep := succ S tr qS gS hS wS
    have hdiag := (il_history_diagram0_iff_l Z' hw tr qS gS prod ops codes).mpr ⟨diag,linear,arrows S tr uS⟩
    refine ⟨tr,qS,gS,hS,?_,fun x _ y _ v _ xy xv => steps.1.2 x y v xy xv,hdiag,hstep,
      (il_input_limits0_iff_l Z').mpr limits⟩
    intro p pH
    obtain ⟨x,y,xy⟩ := steps.1.1 p pH
    have h := rd_entry_transitive_l tr hS ⟨p,xy,pH⟩
    exact ⟨x,h.1,y,h.2,xy⟩
  let v : Fin 5 → M.Domain := fun i => [Q,G,H,W,U].get i
  obtain ⟨p,tuple⟩ := rt_tuple_exists_l kp' v
  obtain ⟨s,sing⟩ := KP.exists_singleton kp' p
  obtain ⟨S,tc⟩ := ZF.tc_exists_l I' Z' s
  have pS := tc.1 s tc.2.1 p ((sing p).mpr rfl)
  have all := Rt_tuple_d.members_l (k := 4) (v := v) tuple tc.1 pS
  exact ⟨S,D,W,A,U,B,rA,rB,sizeA,sizeB,verify S tc.1 (all 0) (all 1) (all 2)
    (tc.1 W (all 3)) (tc.1 U (all 4)),verify⟩

end YesMetaZFC.SetTheory.Pmax
