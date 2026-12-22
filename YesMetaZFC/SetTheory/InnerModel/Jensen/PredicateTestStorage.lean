import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalEvaluation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMeasuredChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestTables

/-! # 在包含载体、解释谓词和良序的层内形成测试图

原子见证的最小性只需检查给定良序中的前驱。将有序对的中间项也
限制在传递载体内，每次求值和升阶便只需一次有界分离。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω A a X b Y θ κ V Q h L i x y : M.Domain}
variable {α β γ c D E U W C f g : M.Domain}
variable {B P p q r j u v w z ξ η : M.Domain}
variable {H R G t T : M.Domain}

variable {n m O S F : M.Domain}

variable (l : M.Models KP) in
private set_predicate Ra_sw_out_d / ra_sw_out_m (P X O q y) in M using l,l.1 :=
  ⟪∀ x ∈ X, x ∈ y ↔ ∃ u ∈ X, ∃ a ∈ X, ∃ i ∈ X, ∃ s ∈ X, ∃ z ∈ X,
    kpair0_sat_l(z,i,s) ∧ rd_triple0_sat_l(q,u,a,z) ∧ Ra_sw_val0_d(P,X,O,u,a,i,s,x)⟫

private theoremₛ ra_sw_out_delta_l {d} (P X O q y : Term d) : (ra_sw_out_m P X O q y).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (kpair0_delta_l ..) (.conj (rd_triple0_delta_l ..) (ra_sw_val0_delta_l ..)))))))))

variable (e : Extensional M) in
private set_predicate Ra_next_out_d / ra_next_out_m (X O T q y) in M using e :=
  ⟪∀ x ∈ X, x ∈ y ↔ Ra_next_d(X,O,T,q,x)⟫

private theoremₛ ra_next_out_delta_l {d} (X O T q y : Term d) : (ra_next_out_m X O T q y).IsDelta0 :=
  .forallMem _ (.iff (.mem ..) (.disj
    (.existsMem _ (.conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))) (rd_entry0_delta_l ..)))
    (.existsMem _ (.conj (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))) (ra_win_delta_l ..)))))

variable (tr : M.TransitiveSet X)

include tr in
private theoremₛ ra_sw_out_iff_l {l : M.Models KP} (qx : M.mem q X) (yx : M.mem y X) :
    Ra_sw_out_d l P X O q y ↔ Ra_answer_d X y (Ra_sw_query_d l P X O q) := by
  refine Iff.trans ?_ (ra_cut_bounded_l (P := Ra_sw_query_d l P X O q) (A := y) (D := X))
  refine Iff.trans ?_ (and_iff_right (tr y yx)).symm
  refine forall_congr' fun x => imp_congr_right fun _ => iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨u,ux,a,ax,i,ix,s,sx,z,_,tag,code,val⟩
    exact ⟨u,ux,a,ax,i,ix,s,sx,⟨z,tag,code⟩,(ra_sw_val0_iff_l l).mp val⟩
  · rintro ⟨u,ux,a,ax,i,ix,s,sx,⟨z,tag,code⟩,val⟩
    obtain ⟨w,az,uw⟩ := code
    have zx := (az.mem_l M tr (uw.mem_l M tr qx).2).2
    exact ⟨u,ux,a,ax,i,ix,s,sx,z,zx,tag,⟨w,az,uw⟩,(ra_sw_val0_iff_l l).mpr val⟩

variable (oa : M.IsOrdinal α) (ly : Ja_value_d B α Y) (xy : M.mem X Y)
    (oy : M.mem O Y)
include oa ly xy

include tr oy in
private theoremₛ ra_sw_store_l (py : M.mem P Y) (flag : Ra_sw_flag_d k P X O G) : M.mem G Y := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ra_sw_out_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1)
    delta0 := deltaₛ ra_sw_out_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases P (Fin.cases X (fun _ => O)),fun _ => X⟩
  have sat q y (qx : M.mem q X) (yx : M.mem y X) :
      φ.denote ρ y q ↔ Ra_answer_d X y (Ra_sw_query_d k P X O q) :=
    (show φ.denote ρ y q ↔ Ra_sw_out_d k P X O q y from readₛ ra_sw_out_sat_l k ..).trans
      (ra_sw_out_iff_l tr qx yx)
  obtain_dep ⟨F,fy,hf,read⟩ := ja_uniform_l Z oa ly xy xy φ ρ
    (Fin.cases py (Fin.cases xy (fun _ => oy))) (by
      intro q qx
      obtain_dep ⟨y,yx,qy⟩ := flag.1.2.2 q qx
      exact ⟨y,yx,(sat q y qx yx).mpr (flag.2 q y qy)⟩)
  have copy : Ra_sw_flag_d k P X O F := ⟨fn0_function_l k hf,fun q y qy =>
    (sat q y (hf.bound_l qy).1 (hf.bound_l qy).2).mp (read q y qy)⟩
  exact copy.unique_l Z flag ▸ fy

include tr oy in
private theoremₛ ra_jump_store_l (ty : M.mem T Y) (jump : Ra_jump_d k X O T G) : M.mem G Y := by
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ ra_next_out_m (.bound 2) (.bound 3) (.bound 4) .newest (.bound 1)
    delta0 := deltaₛ ra_next_out_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases O (fun _ => T)),fun _ => X⟩
  have sat q y (yx : M.mem y X) :
      φ.denote ρ y q ↔ Ra_answer_d X y (Ra_next_d X O T q) := by
    have read : φ.denote ρ y q ↔ Ra_next_out_d X O T q y := readₛ ra_next_out_sat_l Z.1 ..
    exact read.trans ((and_iff_right (tr y yx)).symm.trans ra_cut_bounded_l)
  obtain_dep ⟨F,fy,hf,read⟩ := ja_uniform_l Z oa ly xy xy φ ρ
    (Fin.cases xy (Fin.cases oy (fun _ => ty))) (by
      intro q qx
      obtain_dep ⟨y,yx,qy⟩ := jump.1.2.2 q qx
      exact ⟨y,yx,(sat q y yx).mpr (jump.2 q y qy)⟩)
  have copy : Ra_jump_d k X O T F := ⟨fn0_function_l k hf,fun q y qy =>
    (sat q y (hf.bound_l qy).2).mp (read q y qy)⟩
  exact copy.unique_l Z jump ▸ fy

include tr in
private theoremₛ ra_eval_store_l (cl : Rd_closed_d X) (gy : M.mem G Y)
    (fn : M.IsSetFunctionFromTo I G X X) (eval : Ra_tm_graph_d k X G H) : M.mem H Y := by
  let φ : Delta0BinarySchema 2 := {
    code := closedₛ ra_tm_at_m (.bound 2) (.bound 3) .newest (.bound 1)
    delta0 := deltaₛ ra_tm_at_delta_l .. }
  let ρ : Env M 2 := ⟨Fin.cases X (fun _ => G),fun _ => X⟩
  have sat q y : φ.denote ρ y q ↔ Ra_tm_at_d k X G q y := readₛ ra_tm_at_sat_l k ..
  obtain_dep ⟨F,fy,hf,read⟩ := ja_uniform_l Z oa ly xy xy φ ρ (Fin.cases xy (fun _ => gy)) (by
    intro q qx
    obtain_dep ⟨y,yx,qy⟩ := eval.1.2.2 q qx
    exact ⟨y,yx,(sat q y).mpr (eval.2 q y qy)⟩)
  have copy : Ra_tm_graph_d k X G F := ⟨fn0_function_l k hf,fun q y qy => (sat q y).mp (read q y qy)⟩
  exact copy.unique_l Z tr cl fn eval ▸ fy

include tr oy in
/-- 包含载体和两份关系的任意 Jensen 层都含给定等级的两张图。 -/
theoremₛ Ra_grade_d.store_l (hw : M.IsOmega ω) (cl : Rd_closed_d X) (py : M.mem P Y)
    (h : Ra_grade_d k ω P X O n G H) : M.mem G Y ∧ M.mem H Y := by
  have finish {n G H} (g : Ra_grade_d k ω P X O n G H) (gy : M.mem G Y) :=
    And.intro gy (ra_eval_store_l Z tr oa ly xy cl gy g.functions_l.1 g.unfold_l.2.1)
  apply hw.induction (fun i => ∀ g h, Ra_grade_d k ω P X O i g h → M.mem g Y ∧ M.mem h Y)
    ?_ ?_ ?_ n h.unfold_l.1 G H h
  · obtainₛ D,read := ⟪i ∈ ω | ∀ g h, Ra_grade_d(ω,P,X,O,i,g,h) → g ∈ Y ∧ h ∈ Y⟫
    exact ⟨D,read⟩
  · intro e empty _ _ g
    exact finish g (ra_sw_store_l Z tr oa ly xy oy py (g.zero_l empty))
  · intro i _ ih j ij _ _ g
    obtain_dep ⟨S,T,prev,jump⟩ := g.prev_l hw ij
    exact finish g (ra_jump_store_l Z tr oa ly xy oy (ih S T prev).2 jump)

include Z in
/-- 已知统一求值表时，收集指定测试截面只需有界分离。 -/
theoremₛ Ra_test_d.store_l (hy : M.mem H Y) (dy : M.mem D Y) (test : Ra_test_d X H D E) : M.mem E Y := by
  obtain_dep ⟨p,px,read⟩ := test
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ ra_pos_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ ra_pos_delta_l .. }
  let ρ : Env M 3 := ⟨Fin.cases X (Fin.cases H (fun _ => p)),fun _ => X⟩
  have sat x : φ.toUnarySchema.denote ρ x ↔ Ra_pos_d X H p x := readₛ ra_pos_sat_l Z.1 ..
  obtain_dep ⟨W,wy,cut⟩ := ja_separation_l Z oa ly dy φ ρ
    (Fin.cases xy (Fin.cases hy (fun _ => ja_value_trans_l K ly X xy p px)))
  have eq := Z.1.eq_of_same_members W E fun x =>
    (cut x).trans ((and_congr_right fun _ => sat x).trans (read x).symm)
  exact eq ▸ wy

end YesMetaZFC.SetTheory.InnerModel
