import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureIterateTail
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureLowRank
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.Model
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Rank

/-! # 单测度前鼠模型的低部

低部是载体与临界点的累积秩层之交。同步比较后，较大的迭代阶段保留两个
原低部。测度在其临界点以下的纯 Jensen 层上没有迹，故也可容纳普通 L 层。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_iterate_d.low_rank_l (Z : M.Models ZF) {D X U i a Y W r H : M.Domain}
    (p : Dj_iterate_d (ZF.modelsKP Z) D X U i a Y W) (rD : M.mem r D ∨ r = D)
    (rank : V_d (kp_pair_l (ZF.modelsKP Z)) r H) :
    ∀ x, M.mem x H → (M.mem x X ↔ M.mem x Y) := by
  let k := ZF.modelsKP Z
  obtain_dep ⟨α, L, Q, G, K, V, c, R, ha, p, si⟩ := p
  have h := (dj_history0_iff_l k).mp p
  obtain_dep ⟨z, zero⟩ := KP.exists_empty k
  have hi := ha.predecessor_mem
  have hz := h.diagram.order.ordinal.empty_mem_of_nonempty k ⟨i, hi⟩ zero
  have zi : z = i ∨ M.mem z i :=
    (h.diagram.order.ordinal.compare_eq_l Z.1 hz hi).elim Or.inl
      (fun t => t.elim Or.inr (fun iz => (zero i iz).elim))
  obtain_dep ⟨b, A, B, d, S, sz⟩ := h.at_l hz
  obtain ⟨rfl, rfl, rfl⟩ := h.root z b A B d S zero sz
  obtain_dep ⟨f, ij⟩ := h.map_l hz hi zi
  exact fun x hx => (h.low_rank_l Z ij sz si rD rank x hx).1

/-- 临界点高于纯层的序数高度时，整层落在前鼠模型低部。 -/
theorem Dj_stage_d.contains_j_l (Z : M.Models ZF) {ω D X U b Y θ H : M.Domain}
    (s : Dj_stage_d D X U) (hw : M.IsOmega ω) (hb : J_d b Y)
    (mul : M.IsOrdinalMultiplication (kp_pair_l (ZF.modelsKP Z)) θ ω b)
    (lt : M.mem θ D) (hH : V_d (kp_pair_l (ZF.modelsKP Z)) D H) :
    M.MemberSubset Y X ∧ M.MemberSubset Y H := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  let I := kp_pair_l k
  obtain_dep ⟨P, hp⟩ := ja_value_exists_l K U b
  have height := ja_height_l Z hw hb.1 mul hp
  have tr := ja_value_trans_l K hp
  have noMeasure : ∀ A, M.mem A P → ¬ M.mem A U := by
    intro A hA hU
    obtain_dep ⟨B, hB, tail⟩ := s.tails θ lt
    obtain_dep ⟨C, hC, ca, cb⟩ := s.ultra.base.meet A B hU hB
    obtain_dep ⟨i, hi⟩ := s.ultra.proper C hC
    have oi := s.ordinal.mem (s.ultra.base.bounds C hC i hi)
    have small := (height i).mpr ⟨tr A hA i (ca i hi), oi⟩
    balance [KP.mem_irrefl_d, oi.transitive, tail, cb]
  obtain_dep ⟨e, he⟩ := KP.exists_empty k
  have pure := ja_empty_l K he (ja_value_congr_l K hb.1 hp
    fun A hA => iff_of_false (noMeasure A hA) (he A))
  have eq := jh_value_unique_l K pure hb.2
  subst Y
  have pX : M.MemberSubset P X := by
    obtain_dep ⟨a, oa, ha⟩ := s.level
    rcases KP.ordinal_trichotomy_l k hb.1 oa with rfl | ba | ab
    · exact ja_value_mono_l K (fun _ h => h) hp ha
    · exact ja_value_mono_l K (oa.transitive b ba) hp ha
    · have dP := ja_value_mono_l K (hb.1.transitive a ab) ha hp D s.index
      exact (KP.mem_irrefl_d k D (s.ordinal.transitive θ lt D ((height D).mpr ⟨dP, s.ordinal⟩))).elim
  have oθ := s.ordinal.mem lt
  obtain_dep ⟨F, hF⟩ := ZF.v_exists_l I Z oθ
  have pF := (ja_rank_bound_l Z hw hb.1 mul hp hF).1
  exact ⟨pX, fun x hx => ZF.v_mono_l I Z hF hH (s.ordinal.transitive θ lt) x (pF x hx)⟩

variable (k : M.Models KP) in
/-- Dodd–Jensen 定义中的低部表示。 -/
set_predicate Dj_lower_d / dj_lower_m (x) in M using (kp_pair_l k), k, k.1 :=
  ⟪l_sat_l(x) ∨ ∃ D X U H, Dj_iterable_d(D, X, U) ∧ v_sat_l(D, H) ∧ x ∈ X ∧ x ∈ H⟫

/-- 两个低部整体嵌在同一可迭代低部中，包含映射就是实际成员包含。 -/
theorem dj_lower_directed_l (Z : M.Models ZF) {D X U E Y W H F : M.Domain}
    (p : Dj_iterable_d (ZF.modelsKP Z) D X U) (q : Dj_iterable_d (ZF.modelsKP Z) E Y W)
    (hH : V_d (kp_pair_l (ZF.modelsKP Z)) D H) (hF : V_d (kp_pair_l (ZF.modelsKP Z)) E F) :
    ∃ δ T N S, Dj_iterable_d (ZF.modelsKP Z) δ T N ∧ V_d (kp_pair_l (ZF.modelsKP Z)) δ S ∧
      (∀ x, M.mem x X → M.mem x H → M.mem x T ∧ M.mem x S) ∧
      (∀ x, M.mem x Y → M.mem x F → M.mem x T ∧ M.mem x S) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have od := v_ordinal_l I hH
  have oe := v_ordinal_l I hF
  obtain_dep ⟨a, oa, da, ea⟩ :
      ∃ a, M.IsOrdinal a ∧ M.MemberSubset D a ∧ M.MemberSubset E a := by
    rcases KP.ordinal_trichotomy_l k od oe with rfl | de | ed
    · exact ⟨D, od, fun _ h => h, fun _ h => h⟩
    · exact ⟨E, oe, oe.transitive D de, fun _ h => h⟩
    · exact ⟨D, od, fun _ h => h, od.transitive E ed⟩
  obtain_dep ⟨δ, X', U', Y', W', lt, lim, s, t, comp⟩ := dj_compare_l Z oa p q
  obtain_dep ⟨S, hS⟩ := ZF.v_exists_l I Z lim.1
  have dS := ZF.v_mono_l I Z hH hS (fun x hx => lim.1.transitive a lt x (da x hx))
  have eS := ZF.v_mono_l I Z hF hS (fun x hx => lim.1.transitive a lt x (ea x hx))
  have moveX x (hx : M.mem x X) (rank : M.mem x H) :=
    (s.low_rank_l Z (.inr rfl) hH x rank).mp hx
  have moveY x (hy : M.mem x Y) (rank : M.mem x F) :=
    (t.low_rank_l Z (.inr rfl) hF x rank).mp hy
  rcases comp with ⟨_, _, _, _, le, levX, levY, _⟩ | ⟨_, _, _, _, le, levY, levX, _⟩
  · exact ⟨δ, Y', W', S, t.iterable_l Z q, hS,
      fun x hx hr => ⟨ja_value_mono_l K le levX levY x (moveX x hx hr), dS x hr⟩,
      fun x hy hr => ⟨moveY x hy hr, eS x hr⟩⟩
  · exact ⟨δ, X', U', S, s.iterable_l Z p, hS,
      fun x hx hr => ⟨moveX x hx hr, dS x hr⟩,
      fun x hy hr => ⟨ja_value_mono_l K le levY levX x (moveY x hy hr), eS x hr⟩⟩

/-- 只要有一个可迭代前鼠模型，每个纯 Jensen 层也包含在某个可迭代低部中。 -/
theorem dj_lower_contains_j_l (Z : M.Models ZF) {D X U b Y : M.Domain}
    (it : Dj_iterable_d (ZF.modelsKP Z) D X U) (hY : J_d b Y) :
    ∃ δ T N H, Dj_iterable_d (ZF.modelsKP Z) δ T N ∧ V_d (kp_pair_l (ZF.modelsKP Z)) δ H ∧
      M.MemberSubset Y T ∧ M.MemberSubset Y H := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨ω, hw, _⟩ := KPi.exists_omega_l (ZF.models_kpi_l Z)
  obtain_dep ⟨θ, mul, _⟩ := ZF.ordinalMultiplication_existsUnique Z I ω hY.1
  have oθ := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) hY.1 mul
  obtain_dep ⟨δ, T, N, _, _, lt, lim, p, _, _⟩ := dj_compare_l Z oθ it it
  obtain_dep ⟨H, hH⟩ := ZF.v_exists_l I Z lim.1
  exact ⟨δ, T, N, H, p.iterable_l Z it, hH, p.stage_l.contains_j_l Z hw hY mul lt hH⟩

/-- 有可迭代前鼠模型时，定义中的纯 L 析取项已被低部覆盖。 -/
theorem dj_lower_iff_l (Z : M.Models ZF) {D X U x : M.Domain}
    (it : Dj_iterable_d (ZF.modelsKP Z) D X U) :
    Dj_lower_d (ZF.modelsKP Z) x ↔ ∃ δ T N H,
      Dj_iterable_d (ZF.modelsKP Z) δ T N ∧ V_d (kp_pair_l (ZF.modelsKP Z)) δ H ∧
        M.mem x T ∧ M.mem x H := by
  refine ⟨?_, Or.inr⟩
  rintro (⟨b, Y, hY, hx⟩ | hx)
  · obtain_dep ⟨δ, T, N, H, p, hH, yt, yh⟩ := dj_lower_contains_j_l Z it hY
    exact ⟨δ, T, N, H, p, hH, yt x hx, yh x hx⟩
  · exact hx

theorem Dj_lower_d.transitive_l (Z : M.Models ZF) {x y : M.Domain}
    (hx : Dj_lower_d (ZF.modelsKP Z) x) (hy : M.mem y x) :
    Dj_lower_d (ZF.modelsKP Z) y := by
  let K := ZF.models_kpi_l Z
  rcases hx with h | ⟨D, X, U, V, it, hV, xX, xV⟩
  · exact .inl (l_transitive_l K h hy)
  · obtain_dep ⟨_, _, lev⟩ := (it.stage_l Z).level
    exact .inr ⟨D, X, U, V, it, hV, ja_value_trans_l K lev x xX y hy,
      v_transitive_l (kp_pair_l (ZF.modelsKP Z)) hV x xV y hy⟩

theorem dj_lower_ordinal_l (Z : M.Models ZF) {a : M.Domain} (oa : M.IsOrdinal a) :
    Dj_lower_d (ZF.modelsKP Z) a :=
  .inl (l_ordinal_l (ZF.models_kpi_l Z) oa)

/-- 由两个低部的同步比较把有限多个实参放入同一低部，再在其中求基本运算值。 -/
theorem dj_lower_closed_l (Z : M.Models ZF) (g : Rd_sym) {a b c x : M.Domain}
    (ha : Dj_lower_d (ZF.modelsKP Z) a) (hb : Dj_lower_d (ZF.modelsKP Z) b)
    (hc : Dj_lower_d (ZF.modelsKP Z) c) (val : Rd_fun_d g a b c x) :
    Dj_lower_d (ZF.modelsKP Z) x := by
  classical
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  by_cases h : ∃ D X U, Dj_iterable_d k D X U
  · obtain_dep ⟨D, X, U, p⟩ := h
    obtain_dep ⟨δ, T, N, S, i, hS, atT, atS⟩ := (dj_lower_iff_l Z p).mp ha
    obtain_dep ⟨ε, Y, W, F, j, hF, btY, btF⟩ := (dj_lower_iff_l Z p).mp hb
    obtain_dep ⟨ρ, C, P, E, l, hE, ctC, ctE⟩ := (dj_lower_iff_l Z p).mp hc
    obtain_dep ⟨ξ, B, Q, V, r, hV, t, y⟩ := dj_lower_directed_l Z i j hS hF
    obtain_dep ⟨η, A, R, H, s, hH, m, n⟩ := dj_lower_directed_l Z r l hV hE
    have ax := m a (t a atT atS).1 (t a atT atS).2
    have bx := m b (y b btY btF).1 (y b btY btF).2
    have cx := n c ctC ctE
    have st := s.stage_l Z
    obtain_dep ⟨β, ob, lev⟩ := st.level
    exact .inr ⟨η, A, R, H, s, hH, (ja_value_closed_l K ob lev).1 g a b c ax.1 bx.1 cx.1 x val,
      rd_v_limit_closed_l Z st.limit_l hH g a b c ax.2 bx.2 cx.2 x val⟩
  · have pure {y} (hy : Dj_lower_d k y) : L_d y := by
      rcases hy with hy | ⟨D, X, U, _, p, _⟩
      · exact hy
      · exact (h ⟨D, X, U, p⟩).elim
    exact .inl (l_closed_l K g (pure ha) (pure hb) (pure hc) val)

end YesMetaZFC.SetTheory.InnerModel
