import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureShiftStep
import YesMetaZFC.SetTheory.Ord.Code.Parity

/-! # 把任意长迭代中的参数压到指定极限之前

给定起点 β 和更大的极限 δ，参数可由 [β,δ) 中某层经共尾移位送到，
且移位逐点固定 β 阶段的临界点以下。后继只需要把旧代表函数压短，
极限在 β 以后找一个原像。整个归纳在模型内部的实际阶段表上进行。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

private set_predicate Dj_short_d / dj_short_m (β δ γ Q K V j) in M using Z, k, Z.1 :=
  ⟪(esp_eq(β,j) ∨ β ∈ j) → ∀ b Y W d S, Dj_at_d(Q,K,V,j,b,Y,W,d,S) → ∀ y ∈ Y,
    ∃ i ∈ δ, (esp_eq(β,i) ∨ β ∈ i) ∧ ∃ a X U c R f x, Dj_at_d(Q,K,V,i,a,X,U,c,R) ∧
      Dj_shift_d(γ,a,X,U,b,Y,W,f) ∧ rd_entry0_sat_l(x,y,f)⟫

namespace Dj_history_d
variable {ω D X U α L Q G K V β δ γ j b Y W d S : M.Domain}
  (h : Dj_history_d k D X U α L Q G K V)
include h

theorem index_mono_l {i a : M.Domain} (ij : i = j ∨ M.mem i j)
    (ia : Rd_entry_d i a K) (jb : Rd_entry_d j b K) : M.MemberSubset a b := by
  rcases ij with rfl | ij
  · exact h.index_function.2 _ _ _ ia jb ▸ fun _ h => h
  · obtain_dep ⟨B, P, c, R, t⟩ := h.at_index_l jb
    exact (h.stages j b B P c R t).1.ordinal.transitive a (h.index_lt_l Z ij ia jb)

theorem compress_l (hw : M.IsOmega ω) (ux : M.MemberSubset U X) (lim : M.IsLimitOrdinal δ)
    (bd : M.mem β δ) (bg : Rd_entry_d β γ K) (bj : β = j ∨ M.mem β j)
    (sj : Dj_at_d Q K V j b Y W d S) {y : M.Domain} (hy : M.mem y Y) :
    ∃ i, M.mem i δ ∧ (β = i ∨ M.mem β i) ∧ ∃ a A N c R f x,
      Dj_at_d Q K V i a A N c R ∧ Dj_shift_d Z γ a A N b Y W f ∧ Rd_entry_d x y f := by
  let θ : UnarySchema 6 := ⟨closedₛ dj_short_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) .newest⟩
  let ρ : Env M 6 := ⟨fun i => [β, δ, γ, Q, K, V].get i, fun _ => Q⟩
  have sat i : θ.denote ρ i ↔ Dj_short_d Z β δ γ Q K V i := readₛ dj_short_sat_l Z ..
  refine (sat j).mp (ZF.mem_ind_l M Z I θ ρ ?_ j) bj b Y W d S sj y hy
  intro j ih
  apply (sat j).mpr
  intro le b Y W d S sj y hy
  have hj := (h.index_domain j).mpr ⟨b, sj.1⟩
  have ord := h.diagram.order.ordinal
  have oj := ord.mem hj
  have sub := h.index_mono_l Z le bg sj.1
  by_cases jd : M.mem j δ
  · obtain_dep ⟨f, jj⟩ := h.map_l hj hj (.inl rfl)
    obtain_dep ⟨z, _, yz⟩ := (h.arrow_function_l jj sj sj).2.2 y hy
    exact ⟨j, jd, le, b, Y, W, d, S, f, y, sj, h.shift_l Z hw ux jj sj sj sub,
      (h.diagram.identity j f jj y z yz).symm ▸ yz⟩
  have dj : M.MemberSubset δ j := by
    rcases KP.ordinal_trichotomy_l k lim.1 oj with rfl | lt | gt
    · exact fun _ h => h
    · exact oj.transitive δ lt
    · exact (jd gt).elim
  have bj := dj β bd
  have small := ord.transitive j hj
  rcases oj.classify Z.1 with empty | ⟨i, _, ij⟩ | limit
  · exact (empty β bj).elim
  · have hi := small i ij.predecessor_mem
    have bi : β = i ∨ M.mem β i :=
      ((ij β).mp bj).elim Or.inr (fun eq => Or.inl (Z.1.eq_of_same_members _ _ eq))
    obtain_dep ⟨u, B, P, e, T, si⟩ := h.at_l hi
    obtain_dep ⟨g, ig, next⟩ := h.successor i j u B P e T b Y W d S ij si sj
    have p := h.shift_l Z hw ux ig si sj (h.index_mono_l Z bi bg si.1)
    have st := (h.stages i u B P e T si).1
    obtain_dep ⟨H, hb, lift⟩ := Dj_shift_d.lift_l Z st (h.trace_model_l Z ux si).2.2.1 next p hy
    obtain_dep ⟨t, td, bt, a, A, N, c, R, f, F, s, q, fh⟩ :=
      (sat i).mp (ih i ij.predecessor_mem) bi u B P e T si H hb
    obtain_dep ⟨v, _, tv⟩ := KP.ordinal_successor_l k (lim.1.mem td)
    have vd := oc_succ_in_lim_l k lim td tv
    obtain_dep ⟨a', A', N', c', R', s'⟩ := h.at_l (small v (dj v vd))
    obtain_dep ⟨l, _, n⟩ := h.successor t v a A N c R a' A' N' c' R' tv s s'
    obtain_dep ⟨m, shift, x, xy⟩ := lift a A N f a' A' N' l (h.stages t a A N c R s).1
      (h.trace_model_l Z ux s).2.2.1 q ⟨F, fh⟩ n
    have bv := (tv β).mpr (bt.elim (fun eq => .inr (eq ▸ fun _ => Iff.rfl)) Or.inl)
    exact ⟨v, vd, .inr bv, a', A', N', c', R', m, x, s', shift, xy⟩
  · obtain_dep ⟨_, q, _, _, _, P, pref, access, _, legs⟩ := h.limit_access_l Z hj limit sj
    have old := h.prefix_l limit.1 small pref
    obtain_dep ⟨p, jp⟩ := h.map_l (small β bj) hj (.inr bj)
    obtain_dep ⟨c, A, R, bc, sm⟩ := old.diagram.model_l bj
    obtain_dep ⟨_, _, N, _, _, src⟩ := old.measured_l bc sm
    let node : Dj_lim_node_m I q P := ⟨β, c, A, N, R, p, bc, (legs β p).mpr ⟨bj, jp⟩, src.2⟩
    obtain_dep ⟨t, g, x, gt, _, _, xy⟩ := access.lift node y hy
    have bt : β = t.index ∨ M.mem β t.index := old.diagram.order.forward β t.index (old.diagram.map_bound_l gt)
    obtain ⟨tj, leg⟩ := (legs t.index t.map).mp t.map_in
    obtain_dep ⟨a, B, _, st, _, _⟩ := h.measured_l ((pref.2.2.1.2 _ _).mp t.code_in).2 t.stage.1
    obtain_dep ⟨i, id, bi, u, C, E, e, T, f, r, si, shift, rx⟩ :=
      (sat t.index).mp (ih t.index tj) bt a t.carrier B t.code t.rel st x
        ((access.inject t).1.input_mem_of_pairMember xy)
    have toEnd := h.shift_l Z hw ux leg st sj (h.index_mono_l Z bt bg st.1)
    obtain_dep ⟨m, q', comp⟩ := shift.comp_l Z (h.stages i u C E e T si).1.level toEnd
    exact ⟨i, id, bi, u, C, E, e, T, m, r, si, q', comp r x y rx xy⟩

end Dj_history_d
end YesMetaZFC.SetTheory.InnerModel
