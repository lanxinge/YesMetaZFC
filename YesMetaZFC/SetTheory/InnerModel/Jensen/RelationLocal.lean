import YesMetaZFC.SetTheory.InnerModel.Separation.LocalParameters
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFibers
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSelection

/-! # 包含整个传递层的非传递闭集中的分离

C 可以是嵌入的不动点集，也可以是小壳。只须 W 本身属于 C，
无需为每个标签假设它属于 C。有限参数各有传递界，即可把分离放在
这些界的并上计算。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project
universe u
variable {M : Structure.{u}} {W C U R F : M.Domain}

/-- W 是作表的载体，C 是储存表的闭集。 -/
structure Rd_local_d (W C : M.Domain) : Prop where
  trans : M.TransitiveSet W
  inner : Rd_closed_d W
  carrier : M.mem W C
  closed : Rd_closed_d C

def Rd_enclosed_d (C x : M.Domain) : Prop :=
  M.mem x C ∧ ∃ T, M.mem T C ∧ M.TransitiveSet T ∧ M.mem x T

variable (k : M.Models KP)
include k

theoremₛ Rd_closed_d.local_filter_l (cl : Rd_closed_d C) (wc : M.mem W C) (tw : M.TransitiveSet W)
    {n} (φ : Delta0UnarySchema n) (ρ : Env M n) (par : ∀ i, Rd_enclosed_d C (ρ.bound i)) :
    ∃ A, M.mem A C ∧ ∀ x, M.mem x A ↔ M.mem x W ∧ φ.denote ρ x := by
  obtain_dep ⟨T,tc,tr,_,all⟩ := rd_finite_enclosed_l k cl wc tw (W :: List.ofFn ρ.bound) (by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | old
    · exact rd_transitive_enclosed_l k cl wc tw
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp old
    exact (par i).2)
  have wt := all W (List.mem_cons_self ..)
  let d : {x // M.mem x T} := ⟨W,wt⟩
  let N := rt_model_l T ⟨d⟩
  let σ : Env N n := ⟨fun i => ⟨ρ.bound i,all _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩,
    fun _ => d⟩
  obtain_dep ⟨D,dc,read⟩ := rt_definable_params_l k cl tc tr d wc φ.toUnarySchema σ fun i => (par i).1
  obtain_dep ⟨B,bc,diff⟩ := cl.exists_l k .diff wc dc wc
  obtain_dep ⟨A,ac,cut⟩ := cl.exists_l k .diff wc bc wc
  refine ⟨A,ac,fun x => (cut x).trans (and_congr_right fun xw => ?_)⟩
  have eq (xt : M.mem x T) : φ.denote σ ⟨x,xt⟩ ↔ φ.denote ρ x := by
    refine (UnarySchema.denote_iff φ.toUnarySchema σ ⟨x,xt⟩).trans ?_
    refine Iff.trans ?_ (UnarySchema.denote_iff φ.toUnarySchema ρ x).symm
    refine (rt_model_delta_l tr ⟨d⟩ φ.delta0 (σ.push ⟨x,xt⟩)).trans ?_
    exact Formula.closed_env_l _ φ.code.closed (funext (Fin.cases rfl (fun _ => rfl)))
  have val : M.mem x D ↔ φ.denote ρ x :=
    (read x).trans ⟨fun ⟨xt,h⟩ => (eq xt).mp h,
      fun h => ⟨tr W wt x xw,(eq _).mpr h⟩⟩
  exact (not_congr ((diff x).trans (and_iff_right xw))).trans (Classical.not_not.trans val)

namespace Rd_local_d
variable (h : Rd_local_d W C)
include h

theoremₛ subset_l (rc : M.mem R C) (rw : M.MemberSubset R W) : Rd_enclosed_d C R := by
  obtain_dep ⟨T,tc,tr,_,rt⟩ := rd_bounded_enclosed_l k h.closed h.carrier h.trans rc rw
  exact ⟨rc,T,tc,tr,rt⟩

theoremₛ self_l : Rd_enclosed_d C W := h.subset_l k h.carrier (fun _ x => x)

theoremₛ graph_l (fc : M.mem F C) (fn : Fn0_d W W F) : Rd_enclosed_d C F := by
  refine h.subset_l k fc ?_
  intro p pf
  obtain_dep ⟨x,xw,y,yw,xy⟩ := fn.1 p pf
  exact h.inner .opair x y x xw yw xw p (rd_opair_value_l k.1 xy)

theoremₛ table_l {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (par : ∀ i, Rd_enclosed_d C (ρ.bound i)) :
    ∃ S, M.mem S C ∧ Rw_rel_d (φ.denote ρ) W S := by
  obtain_dep ⟨S,sc,read⟩ := h.closed.local_filter_l k h.carrier h.trans (rw_slice_s φ) (ρ.push W)
    (Fin.cases (h.self_l k) par)
  refine ⟨S,sc,fun p => (read p).trans ((and_congr_right fun _ => rw_slice_sat_l k.1 φ ρ W p).trans ?_)⟩
  refine ⟨And.right,fun val => ⟨?_,val⟩⟩
  obtain_dep ⟨x,xw,y,yw,xy,_⟩ := val
  exact h.inner .opair x y x xw yw xw p (rd_opair_value_l k.1 xy)

/-- 给出实际矩阵及其单值性，函数图就在 C 内。 -/
theoremₛ function_l {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (par : ∀ i, Rd_enclosed_d C (ρ.bound i)) {P : M.Domain → M.Domain → Prop}
    (sat : ∀ i y, M.mem i W → M.mem y W → (φ.denote ρ y i ↔ P i y))
    (all : ∀ i, M.mem i W → ∃ y, M.mem y W ∧ P i y)
    (one : ∀ ⦃i x y⦄, M.mem i W → M.mem x W → M.mem y W → P i x → P i y → x = y) :
    ∃ F, M.mem F C ∧ Fn0_d W W F ∧ ∀ i y, Rd_entry_d i y F → P i y := by
  let ψ : Delta0BinarySchema n := {
    code := closedₛ binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ) .newest (.bound 1)
    delta0 := deltaₛ φ.delta0.bind_l _ }
  have flip i y : ψ.denote ρ i y ↔ φ.denote ρ y i := by
    simp only [ψ,schema_read,binary_pred_sat_l]
    rfl
  obtain_dep ⟨F,fc,rel⟩ := h.table_l k ψ ρ par
  have read i y : Rd_entry_d i y F ↔ M.mem i W ∧ M.mem y W ∧ P i y :=
    (rel.entry_l k).trans (and_congr_right fun iw => and_congr_right fun yw =>
      (flip i y).trans (sat i y iw yw))
  refine ⟨F,fc,⟨rel.bounded_l,?_,?_⟩,fun i y iy => ((read i y).mp iy).2.2⟩
  · intro i iw
    obtain_dep ⟨y,yw,val⟩ := all i iw
    exact ⟨y,yw,(read i y).mpr ⟨iw,yw,val⟩⟩
  · intro i iw x xw y yw ix iy
    exact one iw xw yw ((read i x).mp ix).2.2 ((read i y).mp iy).2.2

/-- 纤维未必是 W 的成员。先用 W 与纤维族的并包住所有纤维，
再把被 U 接受的那部分族作为一个有界参数。 -/
theoremₛ measured_l (cut : ∀ x, M.mem x C → ∀ y, Ra_cut_d U x y → M.mem y C)
    (rc : M.mem R C) {P : M.Domain → M.Domain → Prop} (rel : Rw_rel_d P W R) :
    ∃ B, M.mem B C ∧ ∀ t, M.mem t B ↔ M.mem t W ∧ ∃ A, M.mem A U ∧ Rd_fiber_d R t A := by
  obtain_dep ⟨D,dc,fibers⟩ := h.closed.exists_l k .fibers rc h.carrier rc
  obtain_dep ⟨Q,tr⟩ := ra_cut_exists_l k U D
  have qc := cut D dc Q tr
  obtain_dep ⟨T,tc,both⟩ := h.closed.union_l k h.carrier dc
  have tt : M.TransitiveSet T := by
    intro x xt i ix
    apply (both i).mpr
    rcases (both x).mp xt with xw | xd
    · exact .inl (h.trans _ xw _ ix)
    obtain_dep ⟨_,_,read⟩ := (fibers x).mp xd
    exact .inl (rel.bounded_l.entry_l ((read i).mp ix)).1
  have qt : M.MemberSubset Q T := fun x xq => (both x).mpr (.inr (tr.1 _ xq).1)
  obtain_dep ⟨S,sc,ts,_,qs⟩ := rd_bounded_enclosed_l k h.closed tc tt qc qt
  have re : Rd_enclosed_d C R := by
    refine h.subset_l k rc ?_
    intro p pr
    obtain_dep ⟨x,xw,y,yw,xy⟩ := rel.bounded_l p pr
    exact h.inner .opair x y x xw yw xw p (rd_opair_value_l k.1 xy)
  let ρ : Env M 2 := ⟨Fin.cases Q (fun _ => R),fun _ => W⟩
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (rd_fiber0_m (.bound 3) (.bound 1) .newest)
    delta0 := deltaₛ .existsMem _ (rd_fiber0_delta_l ..) }
  have sat t : φ.denote ρ t ↔ ∃ A, M.mem A Q ∧ Rd_fiber_d R t A := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,rd_fiber0_sat_l k.1]
    rfl
  obtain_dep ⟨B,bc,read⟩ := h.closed.local_filter_l k h.carrier h.trans φ ρ
    (Fin.cases (show Rd_enclosed_d C Q from ⟨qc,S,sc,ts,qs⟩) (fun _ => re))
  refine ⟨B,bc,fun t => (read t).trans (and_congr_right fun tw => (sat t).trans ?_)⟩
  exact exists_congr fun A =>
    ⟨fun ⟨aq,v⟩ => ⟨(tr.1 _ aq).2,v⟩,fun ⟨au,v⟩ => ⟨tr.2 A ((fibers A).mpr ⟨t,tw,v⟩) au,v⟩⟩

/-- 把单值条件的所有回答同时制表，令失败值为 ∅。 -/
theoremₛ answers_l {n} (φ : Delta0BinarySchema n) (ρ : Env M n)
    (par : ∀ i, Rd_enclosed_d C (ρ.bound i)) {P : M.Domain → M.Domain → Prop}
    (read : ∀ x z, M.mem x W → M.mem z W → (φ.denote ρ z x ↔ P x z))
    (one : ∀ ⦃x y z⦄, M.mem x W → M.mem y W → M.mem z W → P x y → P x z → y = z) :
    ∃ G, M.mem G C ∧ Fn0_d W W G ∧ ∀ x y, Rd_entry_d x y G → Ra_answer_d W y (P x) := by
  let ψ : Delta0BinarySchema (n+1) := {
    code := closedₛ Formula.forallMem (.bound 2) (.iff (.mem .newest (.bound 2))
      (binary_pred_m φ.toBinarySchema (fun i => .bound i.succ.succ.succ.succ) .newest (.bound 1)))
    delta0 := deltaₛ .forallMem _ (.iff (.mem ..) (φ.delta0.bind_l _)) }
  have sat x y : ψ.denote (ρ.push W) y x ↔ ∀ z, M.mem z W → (M.mem z y ↔ φ.denote ρ z x) := by
    simp only [ψ,schema_read,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,
      Formula.satisfies_mem_iff,binary_pred_sat_l]
    rfl
  refine h.function_l k ψ (ρ.push W) (Fin.cases (h.self_l k) par) (P := fun x y => Ra_answer_d W y (P x))
    ?_ (fun x xw => ra_answer_exists_l k h.inner xw (P := P x) fun _ _ => one xw) ?_
  · intro x y xw yw
    refine (sat x y).trans ⟨fun hit z => ⟨fun zy => ?_,fun ⟨zw,ok⟩ => ?_⟩,fun ans z zw => ?_⟩
    · have zw := h.trans y yw z zy
      exact ⟨zw,(read x z xw zw).mp ((hit z zw).mp zy)⟩
    · exact (hit z zw).mpr ((read x z xw zw).mpr ok)
    · exact (ans z).trans ((and_iff_right zw).trans (read x z xw zw).symm)
  · exact fun _ y z _ _ _ a b => k.1.eq_of_same_members y z fun v => (a v).trans (b v).symm

end Rd_local_d
end YesMetaZFC.SetTheory.InnerModel
