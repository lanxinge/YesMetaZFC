import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateOrderSegment
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded
import YesMetaZFC.Model.SetTheory.ProjectBounded

/-! # 相对 Jensen 层的规范 Σ₁ Skolem 见证

先把返回值和局部真值的四个见证装成一个记录。在包含该记录的有序微层上，
用同一谓词迹检查记录，并排除所有更早的候选。这里最小化的是有界可核验的
整个见证记录，所以选值图本身是 Σ₁ 式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u v
variable {M : Structure.{u}}

private def Ra_sw_pack_d (k : M.Models KP) (A V u a i s w : M.Domain) : Prop :=
  ∃ v : Fin 5 → M.Domain, (∀ j, M.mem (v j) V) ∧ Rt_tuple_d v w ∧
    Ra_cut_d A (v 1) (v 2) ∧ Ra_swc_d k (v 0) (v 1) (v 2) (v 3) (v 4) u a i s

private noncomputable def ra_sw_pack_m {d} (A V u a i s w : Term d) : Formula 1 d :=
  rt_bexists_m 5 V (.conj (rt_tuple0_m (fun j : Fin 5 => .bound ⟨j.val, by omega⟩) (rt_lift_m 5 w))
    (.conj (ra_cut_m (rt_lift_m 5 A) (.bound 1) (.bound 2))
      (ra_swc_m (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
        (rt_lift_m 5 u) (rt_lift_m 5 a) (rt_lift_m 5 i) (rt_lift_m 5 s))))

private theoremₛ ra_sw_pack_delta_l {d} (A V u a i s w : Term d) : (ra_sw_pack_m A V u a i s w).IsDelta0 :=
  rt_bexists_delta_l _ (.conj (rt_tuple0_delta_l ..) (.conj (ra_cut_delta_l ..) (ra_swc_delta_l ..)))

@[simp] private theoremₛ ra_sw_pack_closed_l .. (A V u a i s w)
    (hA : A.freeSupport = []) (hV : V.freeSupport = []) (hu : u.freeSupport = []) (ha : a.freeSupport = [])
    (hi : i.freeSupport = []) (hs : s.freeSupport = []) (hw : w.freeSupport = []) :
    (ra_sw_pack_m A V u a i s w).FreeClosed := by
  apply rt_bexists_closed_l _ _ hV
  refine ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) ?_, ra_cut_m_freeClosed _ _ _ ?_ rfl rfl, ?_⟩
  · simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using hw
  · simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using hA
  · refine_balance [ra_swc_m_freeClosed, Eq.refl]
    all_goals simpa only [rt_lift_m, Definitional.Term.freeSupport_rename] using ‹_›

private theoremₛ ra_sw_pack_sat_l (k : M.Models KP) .. (ρ : Env M d) (A V u a i s w) :
    Formula.satisfies ρ (ra_sw_pack_m A V u a i s w) ↔
      Ra_sw_pack_d k (A.eval ρ) (V.eval ρ) (u.eval ρ) (a.eval ρ) (i.eval ρ) (s.eval ρ) (w.eval ρ) := by
  rw [ra_sw_pack_m, rt_bexists_sat_l]
  simp only [Formula.satisfies_conj_iff, rt_tuple0_sat_l k.1, ra_cut_sat_l, ra_swc_sat_l k, rt_lift_eval_l]
  exact exists_congr fun v => and_congr_right fun _ => by
    rw [show (fun j : Fin 5 => (Term.bound ⟨j.val, by omega⟩).eval (rt_push_d ρ 5 v)) = v
      from funext (rt_push_new_l ρ v)]
    rfl

set_predicate_rule sw_pack := ra_sw_pack_sat_l

private set_predicate Ra_sw_first_d / ra_sw_first_m (w x) in M :=
  ⟪∃ t ∈ w, ∃ q ∈ t, kpair0_sat_l(w, x, q)⟫

private theoremₛ ra_sw_first_delta_l {d} (w x : Term d) : (ra_sw_first_m w x).IsDelta0 :=
  .existsMem _ (.existsMem _ (kpair0_delta_l ..))

variable (k : M.Models KP) in
private set_predicate Ra_sw_min_d / ra_sw_min_m (E V S u a i s w x) in M using k, k.1 :=
  ⟪w ∈ V ∧ sw_pack(E, V, u, a, i, s, w) ∧
    (∀ y ∈ V, rd_entry0_sat_l(y, w, S) → ¬ sw_pack(E, V, u, a, i, s, y)) ∧ Ra_sw_first_d(w, x)⟫

private theoremₛ ra_sw_min_delta_l {d} (E V S u a i s w x : Term d) :
    (ra_sw_min_m E V S u a i s w x).IsDelta0 :=
  .conj (.mem ..) (.conj (ra_sw_pack_delta_l ..)
    (.conj (.forallMem _ (.imp (rd_entry0_delta_l ..) (.neg (ra_sw_pack_delta_l ..)))) (ra_sw_first_delta_l ..)))

variable (k : M.Models KP) in
set_predicate Ra_sw_val_d / ra_sw_val_m (A C L u a i s x) in M using k, k.1 :=
  ⟪∃ w ∈ C, sw_pack(A, C, u, a, i, s, w) ∧
    (∀ t, rd_entry0_sat_l(t, w, L) → ¬ sw_pack(A, C, u, a, i, s, t)) ∧ Ra_sw_first_d(w, x)⟫

variable (k : M.Models KP) in
set_predicate Ra_sw_val0_d / ra_sw_val0_m (A C L u a i s x) in M using k, k.1 :=
  ⟪∃ w ∈ C, sw_pack(A, C, u, a, i, s, w) ∧
    (∀ p ∈ L, ∀ v ∈ p, ∀ t ∈ v, kpair0_sat_l(p, t, w) → ¬ sw_pack(A, C, u, a, i, s, t)) ∧
    Ra_sw_first_d(w, x)⟫

theoremₛ ra_sw_val0_delta_l {n} (A C L u a i s x : Term n) : (ra_sw_val0_m A C L u a i s x).IsDelta0 :=
  .existsMem _ (.conj (ra_sw_pack_delta_l ..) (.conj
    (.forallMem _ (.forallMem _ (.forallMem _ (.imp (kpair0_delta_l ..) (.neg (ra_sw_pack_delta_l ..))))))
    (ra_sw_first_delta_l ..)))

theoremₛ ra_sw_val0_iff_l (k) {A C L u a i s x} :
    Ra_sw_val0_d k A C L u a i s x ↔ Ra_sw_val_d k A C L u a i s x := by
  constructor
  · rintro ⟨w, hw, hp, least, hₓ⟩
    refine ⟨w, hw, hp, ?_, hₓ⟩
    rintro t ⟨p, c, hL⟩
    balance [least] via [(kpair_union_l M c t).mpr (.inl rfl)]
  · rintro ⟨w, hw, hp, least, hₓ⟩
    exact ⟨w, hw, hp, fun p hL _ _ t _ hc => least t ⟨p, hc, hL⟩, hₓ⟩

/-- 已有良序中的候选前驱由关系集合界定，故整项规范选值在传递嵌入下绝对。 -/
theoremₛ Ra_sw_val_d.image_iff_l {N : Structure.{v}} (k) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (full : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
    {A C L u a i s x : M.Domain} :
    Ra_sw_val_d k A C L u a i s x ↔ Ra_sw_val_d l (e A) (e C) (e L) (e u) (e a) (e i) (e s) (e x) := by
  transferₛ via e using [ra_sw_val0_iff_l k, ra_sw_val0_iff_l l] reading ra_sw_val0_sat_l

private theoremₛ ra_sw_pack_trace_l (k) {A E C V u a i s w}
    (tr : M.TransitiveSet V) (hV : M.MemberSubset V C) (hw : M.mem w V)
    (same : ∀ y, M.mem y V → (M.mem y A ↔ M.mem y E)) :
    Ra_sw_pack_d k A C u a i s w ↔ Ra_sw_pack_d k E V u a i s w := by
  have cut {U D} (hU : M.mem U V) : Ra_cut_d A U D ↔ Ra_cut_d E U D := by
    simp only [ra_cut_iff_l]
    exact forall_congr' fun y => iff_congr Iff.rfl (and_congr_right fun hy => same y (tr U hU y hy))
  constructor
  · rintro ⟨v, _, pack, h, cert⟩
    have inV := Rt_tuple_d.members_l (k := 4) pack tr hw
    exact ⟨v, inV, pack, (cut (inV 1)).mp h, cert⟩
  · rintro ⟨v, inV, pack, h, cert⟩
    exact ⟨v, fun j => hV (v j) (inV j), pack, (cut (inV 1)).mpr h, cert⟩

/-- 规范选值的有界核验矩阵，见证槽可以与别的有界矩阵共用一个存在前缀。 -/
noncomputable def pr_skw_body_m {d} (v : Fin 8 → Term d) (x u a i s : Term d) : Formula 1 d :=
  .conj (pr_osc_m (v 0) (v 3) (v 2) (v 1) (v 6) (v 5))
    (.conj (pr_cut_m (v 6) (v 4))
      (pr_base_m (ra_sw_min_m (v 4) (v 6) (v 5) u a i s (v 7) x)))

theoremₛ pr_skw_body_closed_l {d} (v : Fin 8 → Term d) (x u a i s)
    (hv : ∀ j, (v j).freeSupport = []) (hx : x.freeSupport = []) (hu ha hi hs) :
    (pr_skw_body_m v x u a i s).FreeClosed :=
  ⟨pr_osc_m_freeClosed _ _ _ _ _ _ (hv 0) (hv 3) (hv 2) (hv 1) (hv 6) (hv 5),
    pr_cut_closed_l _ _ (hv 6) (hv 4),
    pr_base_closed_l _ (ra_sw_min_m_freeClosed _ _ _ _ _ _ _ _ _ (hv 4) (hv 6) (hv 5) hu ha hi hs (hv 7) hx)⟩

theoremₛ pr_skw_body_delta_l {d} (v x u a i s) :
    Pr_delta_d (pr_skw_body_m v x u a i s) :=
  .conj (pr_osc_delta_l ..) (.conj (.cut ..) (.pure (ra_sw_min_delta_l ..)))

/-- 参数槽依次为返回值、默认值、内部公式、待更新的变量及有限赋值。 -/
noncomputable def pr_skw_m : Formula 1 5 :=
  rt_exists_m 8 (pr_skw_body_m (fun j => .bound ⟨j.val, by omega⟩) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12))

theoremₛ pr_skw_closed_l : pr_skw_m.FreeClosed :=
  (rt_exists_closed_l _).mpr (pr_skw_body_closed_l _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl rfl)

theoremₛ pr_skw_sigma1_l : Pr_sigma1_d pr_skw_m :=
  .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <| .existsE <|
    .bounded (pr_skw_body_delta_l ..)

set_option backward.isDefEq.respectTransparency false in
private theoremₛ pr_sw_min_sat_l (k) {c C B R}
    (hs : Spred_d (kp_pair_l k) c C B R) (tr : M.TransitiveSet C) {d}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) d) (E V S u a i s w x) :
    Formula.satisfies ρ (pr_base_m (ra_sw_min_m E V S u a i s w x)) ↔
      Ra_sw_min_d k (E.eval ρ).val (V.eval ρ).val (S.eval ρ).val (u.eval ρ).val (a.eval ρ).val
        (i.eval ρ).val (s.eval ρ).val (w.eval ρ).val (x.eval ρ).val := by
  rw [pr_base_sat_l _ k hs tr _ _ (ra_sw_min_delta_l ..)]
  simpa only [pr_eval_l] using (ra_sw_min_sat_l k (pr_env_l _ (hs := hs) ρ) E V S u a i s w x)

theoremₛ pr_skw_body_congr_l (k) ..
    (hs tr) {m n}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) m)
    (η : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) n)
    {v} {w} {x u a i s} {x' u' a' i' s'}
    (hw : ∀ j, (v j).eval ρ = (w j).eval η) (hx : x.eval ρ = x'.eval η)
    (hu : u.eval ρ = u'.eval η) (ha : a.eval ρ = a'.eval η)
    (hi : i.eval ρ = i'.eval η) (hf : s.eval ρ = s'.eval η) :
    Formula.satisfies ρ (pr_skw_body_m v x u a i s) ↔ Formula.satisfies η (pr_skw_body_m w x' u' a' i' s') := by
  simp only [pr_skw_body_m, Formula.satisfies_conj_iff, pr_osc_sat_l k hs tr, pr_cut_term_sat_l _ k hs tr,
    pr_sw_min_sat_l k hs tr, hw, hx, hu, ha, hi, hf]

/-- 良序使用的谓词与证书使用的谓词可以分别取迹。 -/
private theoremₛ ra_sw_segment_l (Z : M.Models ZF) {A B A' B' α β C L x u a i s : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β C L)
    (old : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y A'))
    (marks : ∀ y, M.mem y C → (M.mem y B ↔ M.mem y B')) (amen : Ra_closed_d B C) :
    let k := ZF.modelsKP Z
    (∃ w V S E b p T D : {y // M.mem y C},
      (Ra_cut_d A' T.val D.val ∧ Ra_osc_d D.val b.val p.val T.val V.val S.val) ∧
      Ra_cut_d B' V.val E.val ∧ Ra_sw_min_d k E.val V.val S.val u a i s w.val x) ↔
      Ra_sw_val_d k B C L u a i s x := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  have trace {V E} (vC : M.mem V C) (h : Ra_cut_d B' V E) (y : M.Domain) (hy : M.mem y V) :
      M.mem y B ↔ M.mem y E :=
    (marks y (tr V vC y hy)).trans (((ra_cut_iff_l.mp h) y).trans (and_iff_right hy)).symm
  dsimp only
  constructor
  · rintro ⟨w, V, S, E, b, p, T, D, hist, cut, hw, check, least, value⟩
    obtain_dep ⟨d, od, hV⟩ := (ja_order_seg_cert_l Z oa hC V.property old).mp ⟨b, p, T, D, hist⟩
    have tv := (ra_order_coherence_l K od hV).1
    have init := ra_order_inside_l K od ob hV ord V.property
    have eq {y} (hy : M.mem y V.val) := ra_sw_pack_trace_l (C := C) (u := u) (a := a) (i := i) (s := s)
      k tv init.1 hy (trace V.property cut)
    refine ⟨w.val, w.property, (eq hw).mpr check, fun y hy => ?_, value⟩
    obtain ⟨yv, h⟩ := (init.2 y w.val hw).mp hy
    exact fun h' => least y yv h ((eq yv).mp h')
  · rintro ⟨w, wC, check, least, value⟩
    obtain_dep ⟨d, V, vC, S, od, hV, wV⟩ := ja_order_cover_l Z oa hC wC
    obtain ⟨b, p, T, D, hist⟩ := (ja_order_seg_cert_l Z oa hC vC old).mpr ⟨d, od, hV⟩
    have sC := (hist.2.2.1.mem_l M tr p.property).2
    obtain ⟨E, cut⟩ := ra_cut_exists_l k B V
    have cut' : Ra_cut_d B' V E := ra_cut_iff_l.mpr fun y => ((ra_cut_iff_l.mp cut) y).trans
      (and_congr_right fun hy => marks y (tr V vC y hy))
    have eC := amen.2 V vC E cut
    have tv := (ra_order_coherence_l K od hV).1
    have init := ra_order_inside_l K od ob hV ord vC
    have eq {y} (hy : M.mem y V) := ra_sw_pack_trace_l (C := C) (u := u) (a := a) (i := i) (s := s)
      k tv init.1 hy (trace vC cut')
    exact ⟨⟨w, wC⟩, ⟨V, vC⟩, ⟨S, sC⟩, ⟨E, eC⟩, b, p, T, D, hist, cut', wV,
      (eq wV).mp check, fun y hy h hy' => least y ((init.2 y w wV).mpr ⟨hy, h⟩) ((eq hy).mpr hy'), value⟩

theoremₛ pr_skw_read_l (Z : M.Models ZF) {A B α β c C R L}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R) (same : ∀ y, M.mem y C → (M.mem y A ↔ M.mem y B))
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 5) :
    Formula.satisfies ρ pr_skw_m ↔ Ra_sw_val_d (ZF.modelsKP Z) A C L
      (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 4).val (ρ.bound 0).val := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K hC
  let u := (ρ.bound 1).val
  let a := (ρ.bound 2).val
  let i := (ρ.bound 3).val
  let s := (ρ.bound 4).val
  let x := (ρ.bound 0).val
  have read : Formula.satisfies ρ pr_skw_m ↔ ∃ w V S E b p T D : {y // M.mem y C},
      (Ra_cut_d B T.val D.val ∧ Ra_osc_d D.val b.val p.val T.val V.val S.val) ∧
      Ra_cut_d B V.val E.val ∧ Ra_sw_min_d k E.val V.val S.val u a i s w.val x := by
    simp only [pr_skw_m, rt_exists_m, pr_skw_body_m, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      pr_osc_sat_l k hs tr, pr_cut_term_sat_l _ k hs tr, pr_sw_min_sat_l k hs tr]
    rfl
  exact read.trans (ra_sw_segment_l Z oa hC ob ord same same (ja_value_closed_l K oa hC))

/-- 任意槽位上的证书等价于同一张选值图的原证书。 -/
theoremₛ pr_skw_body_read_l (Z) {A B α β c C R L}
    (oa hC ob) (hL : Ra_order_value_d A β C L)
    (hs same)
    {d} (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) d)
    (x u a i s) :
    (∃ v : Fin 8 → {y // M.mem y C}, Formula.satisfies (rt_push_d ρ 8 v)
      (pr_skw_body_m (fun j => .bound ⟨j.val, by omega⟩) (rt_lift_m 8 x) (rt_lift_m 8 u)
        (rt_lift_m 8 a) (rt_lift_m 8 i) (rt_lift_m 8 s))) ↔
      Ra_sw_val_d (ZF.modelsKP Z) A C L (u.eval ρ).val (a.eval ρ).val (i.eval ρ).val (s.eval ρ).val (x.eval ρ).val := by
  let k := ZF.modelsKP Z
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  let η : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) 5 :=
    ⟨fun j => [x.eval ρ, u.eval ρ, a.eval ρ, i.eval ρ, s.eval ρ].get j, ρ.free⟩
  refine Iff.trans ?_ (pr_skw_read_l Z oa hC ob hL hs same η)
  rw [pr_skw_m, rt_exists_sat_l]
  apply exists_congr
  intro v
  have eval (t : Term d) := rt_lift_eval_l ρ v t
  have new {m} (σ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) m) (j : Fin 8) :
      (Term.bound (⟨j.val, by omega⟩ : Fin (m+8))).eval (rt_push_d σ 8 v) = v j := rt_push_new_l σ v j
  simp only [pr_skw_body_m, Formula.satisfies_conj_iff, pr_osc_sat_l k hs tr, pr_cut_term_sat_l _ k hs tr,
    pr_sw_min_sat_l k hs tr, eval, new]
  rfl

variable (k : M.Models KP) in
/-- 把谓词迹作为显式集合参数，用有界成员语言核验同一个选值证书。 -/
set_predicate Ra_sw_cert_d / ra_sw_cert_m (A D T p b E S V w x u a i s) in M using k, k.1 :=
  ⟪ra_cut_sat_l(A, T, D) ∧ Ra_osc_d(D, b, p, T, V, S) ∧ ra_cut_sat_l(A, V, E) ∧
    Ra_sw_min_d(E, V, S, u, a, i, s, w, x)⟫

theoremₛ ra_sw_cert_delta_l {d} (A D T p b E S V w x u a i s : Term d) :
    (ra_sw_cert_m A D T p b E S V w x u a i s).IsDelta0 :=
  .conj (ra_cut_delta_l ..) (.conj (ra_osc_delta_l ..) (.conj (ra_cut_delta_l ..) (ra_sw_min_delta_l ..)))

theoremₛ ra_sw_cert_trace_l {k : M.Models KP} {A B : M.Domain} {v : Fin 8 → M.Domain} {x u a i s : M.Domain}
    (hT : ∀ y, M.mem y (v 1) → (M.mem y A ↔ M.mem y B))
    (hV : ∀ y, M.mem y (v 6) → (M.mem y A ↔ M.mem y B)) :
    Ra_sw_cert_d k A (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) x u a i s ↔
      Ra_sw_cert_d k B (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) x u a i s := by
  have cut {T E} (h : ∀ y, M.mem y T → (M.mem y A ↔ M.mem y B)) : Ra_cut_d A T E ↔ Ra_cut_d B T E := by
    simp only [ra_cut_iff_l]
    exact forall_congr' fun y => iff_congr Iff.rfl (and_congr_right fun hy => h y hy)
  exact and_congr (cut hT) (and_congr Iff.rfl (and_congr (cut hV) Iff.rfl))

theoremₛ ra_sw_cert_value_l (Z) {A B α β c C R L x u a i s}
    (oa hC ob hL hs same)
    (xC : M.mem x C) (uC : M.mem u C) (aC : M.mem a C) (iC : M.mem i C) (sC : M.mem s C) :
    (∃ v : Fin 8 → M.Domain, (∀ j, M.mem (v j) C) ∧
      Ra_sw_cert_d (ZF.modelsKP Z) B (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) x u a i s) ↔
      Ra_sw_val_d (ZF.modelsKP Z) A C L u a i s x := by
  let k := ZF.modelsKP Z
  let tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  let ρ := envₛ[(smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) | x, u, a, i, s]
  have cert (v : Fin 8 → {y // M.mem y C}) : Formula.satisfies (rt_push_d ρ 8 v)
      (pr_skw_body_m (fun j => .bound ⟨j.val, by omega⟩) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12)) ↔
      Ra_sw_cert_d k B (v 0).val (v 1).val (v 2).val (v 3).val (v 4).val (v 5).val (v 6).val (v 7).val x u a i s := by
    simp only [pr_skw_body_m, Formula.satisfies_conj_iff, pr_osc_sat_l k hs tr, pr_cut_term_sat_l _ k hs tr,
      pr_sw_min_sat_l k hs tr]
    exact ⟨fun ⟨⟨h, g⟩, q, s⟩ => ⟨h, g, q, s⟩, fun ⟨h, g, q, s⟩ => ⟨⟨h, g⟩, q, s⟩⟩
  refine Iff.trans ?_ (pr_skw_read_l Z oa hC ob hL hs same ρ)
  rw [pr_skw_m, rt_exists_sat_l]
  exact ⟨fun ⟨v, h, g⟩ => ⟨fun j => ⟨v j, h j⟩, (cert _).mpr g⟩,
    fun ⟨v, h⟩ => ⟨fun j => (v j).val, fun j => (v j).property, (cert v).mp h⟩⟩

private theoremₛ ra_sw_first_l {w : M.Domain} {v : Fin 5 → M.Domain} (h : Rt_tuple_d v w) :
    Ra_sw_first_d w (v 0) := by
  obtain ⟨q, hq, _⟩ := h
  balance via [(kpair_union_l M hq q).mpr (.inr rfl)]

/-- 同一规范良序上的最小记录唯一，因而选值图是偏函数。 -/
theoremₛ Ra_sw_val_d.unique_l {k} {A C L u a i s x y}
    (h : Ra_sw_val_d k A C L u a i s x) (g : Ra_sw_val_d k A C L u a i s y)
    (wo : M.IsSetCodedWellOrder (kp_pair_l k) L C) : x = y := by
  obtain_dep ⟨p, pC, hp, pm, hx⟩ := h
  obtain_dep ⟨q, qC, hq, qm, hy⟩ := g
  rcases (wo.linear.2.2 p pC q qC).imp_left (k.1.eq_of_same_members p q) with rfl | lt | lt
  · obtain_dep ⟨_, _, _, _, px⟩ := hx
    obtain_dep ⟨_, _, _, _, py⟩ := hy
    exact (kpair_injective_l M px py).1
  · exact (qm p lt hp).elim
  · exact (pm q lt hq).elim

/-- 对任意良序取最小的整份证书。只要求解释谓词在载体中可截取。 -/
theoremₛ Ra_sw_val_d.realizes_l (Z : M.Models ZF) {ω A α B c C R L u a i s n F r}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R) (closed : Ra_closed_d B C)
    (wo : M.IsSetCodedWellOrder (kp_pair_l (ZF.modelsKP Z)) L C)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (aC : M.mem a C) (uC : M.mem u C) (hi : M.mem i ω) :
    let P := Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C u a i s
    let Q := Ra_sw_val_d (ZF.modelsKP Z) B C L u a i s
    (∀ x : {y // M.mem y C}, Q x.val → P x.val) ∧
      ((∃ x : {y // M.mem y C}, P x.val) → ∃ x : {y // M.mem y C}, Q x.val) := by
  let k := ZF.modelsKP Z
  have cl := closed.1
  let Q := Ra_sw_pack_d k B C u a i s
  have truth_at (x : {y // M.mem y C}) := ja_s1_witness_local_l Z hw oa hC hs closed ha
    aC uC hi x.property (s := s)
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain_dep ⟨w, _, h, _, hx⟩ := hx
    obtain_dep ⟨v, inC, tag, pred, cert⟩ := h
    obtain_dep ⟨_, _, _, _, pair⟩ := ra_sw_first_l tag
    obtain_dep ⟨_, _, _, _, pair'⟩ := hx
    have eq := (kpair_injective_l M pair pair').1
    obtain_dep ⟨tu, hu, hv, rel, truth⟩ := cert
    exact (truth_at x).mpr ⟨v 1, inC 1, tu, hu, eq ▸ hv, v 2, inC 2, pred,
      v 3, v 4, inC 3, inC 4, rel, eq ▸ truth⟩
  · rintro ⟨x, hx⟩
    obtain_dep ⟨U, uC, tu, uU, xU, D, dC, hD, S, W, sC, wC, rel, truth⟩ := (truth_at x).mp hx
    let v : Fin 5 → {y // M.mem y C} := fun j => [x, ⟨U, uC⟩, ⟨D, dC⟩, ⟨S, sC⟩, ⟨W, wC⟩].get j
    obtain_dep ⟨w, tag⟩ := rt_tuple_exists_l k (fun j => (v j).val)
    have check : Q w := ⟨_, fun j => (v j).property, tag, hD, tu, uU, xU, rel, truth⟩
    obtainₛ E, mem := ⟪t ∈ C | ra_sw_pack_sat_l(B, C, u, a, i, s, t)⟫
    obtain_dep ⟨p, hp, least⟩ := wo.least E (fun t ht => ((mem t).mp ht).1)
      ⟨w, (mem w).mpr ⟨rd_tuple_mem_l k cl tag (fun j => (v j).property), check⟩⟩
    obtain ⟨pC, pQ⟩ := (mem p).mp hp
    have strict t (ht : Rd_entry_d t p L) (tQ : Q t) : False := by
      have cert := tQ
      obtain ⟨z, inC, pack, _, _⟩ := cert
      have tC := rd_tuple_mem_l k cl pack inC
      rcases (least t ((mem t).mpr ⟨tC, tQ⟩)).imp_left (k.1.eq_of_same_members p t) with e | lt
      · exact wo.linear.2.1.1 t tC (e ▸ ht)
      · exact wo.linear.2.1.1 t tC (wo.linear.2.1.2 t tC p pC t tC ht lt)
    have cert := pQ
    obtain ⟨z, inC, pack, _, _⟩ := cert
    let y : {y // M.mem y C} := ⟨z 0, inC 0⟩
    have val : Ra_sw_val_d k B C L u a i s y.val :=
      ⟨p, pC, pQ, strict, ra_sw_first_l pack⟩
    exact ⟨y,val⟩

/-- 原生内部 Σ₁ 式有见证时，统一的 Σ₁ 图选出唯一返回值，且该值满足原式。 -/
theoremₛ ja_skw_l (Z) {ω A B α c C R n F r}
    (hw : M.IsOmega ω) (oa hC hs same)
    (ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 4)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω (ρ.bound 1).val n F r) (hi : M.mem (ρ.bound 2).val ω) :
    let P := Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C (ρ.bound 0).val (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val
    (∀ x : {y // M.mem y C}, Formula.satisfies (ρ.push x) pr_skw_m → P x.val) ∧
      ((∃ x : {y // M.mem y C}, P x.val) → ∃ x : {y // M.mem y C}, Formula.satisfies (ρ.push x) pr_skw_m ∧
        ∀ y : {y // M.mem y C}, Formula.satisfies (ρ.push y) pr_skw_m → y = x) := by
  let k := ZF.modelsKP Z
  let K := ZF.models_kpi_l Z
  have level := ja_value_congr_l K oa hC same
  obtain_dep ⟨β, L, ob, hL⟩ := ja_order_rep_l Z oa level
  have wo := (ra_order_coherence_l K ob hL).2.1
  have read (x : {y // M.mem y C}) := pr_skw_read_l Z oa level ob hL hs (fun _ _ => Iff.rfl) (ρ.push x)
  have sk := Ra_sw_val_d.realizes_l Z hw oa level hs (ja_value_closed_l K oa level) wo ha
    (ρ.bound 1).property (ρ.bound 0).property hi (s := (ρ.bound 3).val)
  refine ⟨fun x hx => sk.1 x ((read x).mp hx),fun h => ?_⟩
  obtain_dep ⟨y,val⟩ := sk.2 h
  exact ⟨y,(read y).mpr val,fun z hz => Subtype.ext (((read z).mp hz).unique_l val wo)⟩

private noncomputable def pr_sw_frame_m {n} (A D b p T V S : Term n) : Formula 1 n :=
  .conj (pr_base_m (ra_cut_m A T D)) (pr_base_m (ra_osc_m D b p T V S))

derive_free_closed pr_sw_frame_m

set_option backward.isDefEq.respectTransparency false in
private theoremₛ pr_sw_frame_sat_l (k : M.Models KP) {c C B R}
    (hs : Spred_d (kp_pair_l k) c C B R) (tr : M.TransitiveSet C) {n}
    (ρ : Env (smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1) n) (A D b p T V S : Term n) :
    Formula.satisfies ρ (pr_sw_frame_m A D b p T V S) ↔
      Ra_cut_d (A.eval ρ).val (T.eval ρ).val (D.eval ρ).val ∧
        Ra_osc_d (D.eval ρ).val (b.eval ρ).val (p.eval ρ).val (T.eval ρ).val (V.eval ρ).val (S.eval ρ).val := by
  rw [pr_sw_frame_m,Formula.satisfies_conj_iff,pr_base_sat_l _ k hs tr _ _ (ra_cut_delta_l ..),
    pr_base_sat_l _ k hs tr _ _ (ra_osc_delta_l ..)]
  exact and_congr (by simpa only [pr_eval_l] using
    (ra_cut_sat_l (pr_env_l _ (hs := hs) ρ) A T D)) (by simpa only [pr_eval_l] using
    (ra_osc_sat_l k (pr_env_l _ (hs := hs) ρ) D b p T V S))

/-- 把构造谓词作为第六个实参。前五个槽仍依次为值、默认参数、程序、位置和赋值。 -/
theoremₛ ra_sw_parameter_l (Z : M.Models ZF) {A B α β c C R L : M.Domain}
    (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (ob : M.IsOrdinal β) (ord : Ra_order_value_d A β C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C B R) (amen : Ra_closed_d B C) :
    ∃ φ : Formula 1 6, Pr_sigma1_d φ ∧ φ.FreeClosed ∧
      ∀ ρ : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) 6,
        (ρ.bound 5).val = A → (Formula.satisfies ρ φ ↔ Ra_sw_val_d (ZF.modelsKP Z) B C L
          (ρ.bound 1).val (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 4).val (ρ.bound 0).val) := by
  let k := ZF.modelsKP Z
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  let g : Formula 1 14 :=
    .conj (pr_sw_frame_m (.bound 13) .newest (.bound 3) (.bound 2) (.bound 1) (.bound 6) (.bound 5))
      (.conj (pr_cut_m (.bound 6) (.bound 4)) (pr_base_m (ra_sw_min_m (.bound 4) (.bound 6) (.bound 5)
        (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 7) (.bound 8))))
  have dg : Pr_delta_d g := .conj (.conj (.pure (ra_cut_delta_l ..)) (.pure (ra_osc_delta_l ..)))
    (.conj (.cut ..) (.pure (ra_sw_min_delta_l ..)))
  have cg : g.FreeClosed := ⟨pr_sw_frame_m_freeClosed _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl,
    pr_cut_closed_l _ _ rfl rfl,pr_base_closed_l _ (ra_sw_min_m_freeClosed _ _ _ _ _ _ _ _ _
      rfl rfl rfl rfl rfl rfl rfl rfl rfl)⟩
  refine ⟨rt_exists_m 8 g,.existsE (.existsE (.existsE (.existsE (.existsE (.existsE
    (.existsE (.existsE (.bounded dg)))))))),(rt_exists_closed_l _).mpr cg,?_⟩
  intro ρ eq
  have read : Formula.satisfies ρ (rt_exists_m 8 g) ↔
      ∃ w V S E b p T D : {y // M.mem y C},
        (Ra_cut_d (ρ.bound 5).val T.val D.val ∧ Ra_osc_d D.val b.val p.val T.val V.val S.val) ∧
        Ra_cut_d B V.val E.val ∧ Ra_sw_min_d k E.val V.val S.val (ρ.bound 1).val
          (ρ.bound 2).val (ρ.bound 3).val (ρ.bound 4).val w.val (ρ.bound 0).val := by
    simp only [rt_exists_m,g,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      pr_sw_frame_sat_l k hs tr,pr_cut_term_sat_l _ k hs tr,pr_sw_min_sat_l k hs tr]
    rfl
  rw [eq] at read
  exact read.trans (ra_sw_segment_l Z oa hC ob ord (fun _ _ => Iff.rfl)
    (fun _ _ => Iff.rfl) amen)

end YesMetaZFC.SetTheory.InnerModel
