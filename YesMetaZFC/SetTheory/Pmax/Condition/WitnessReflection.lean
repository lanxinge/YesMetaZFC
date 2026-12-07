import YesMetaZFC.SetTheory.Pmax.Condition.NativeHC
import YesMetaZFC.SetTheory.Pmax.Condition.TraceHistoryHC
import YesMetaZFC.SetTheory.Pmax.Condition.WitnessPrepared

/-! # W3 的有限反射句和地面实际档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

/- 旧坐标依次为 ω、零、原码、输入、原成员码、原高度、原理想、原参数、
   自然数积、字母域、语法码域。新坐标为新码、载体、理想、参数、成员码、
   成员图、高度、实数迹、原根支撑的计数图，另带原 29 列档案。 -/
noncomputable def co_rw_old_l (i : Fin 11) : Fin 49 := ⟨38+i,by omega⟩
noncomputable def co_rw_new_l (i : Fin 9) : Fin 49 := ⟨29+i,by omega⟩
noncomputable def co_rw_hist_l (i : Fin 29) : Fin 49 := ⟨i,by omega⟩

noncomputable def co_rw_source_l {α : Type u} (ω z p x c k J a P L C : α) : Fin 11 → α :=
  fun i => [ω,z,p,x,c,k,J,a,P,L,C].get i

private noncomputable def co_rw_pin_l (i : Fin 11) : Fin 29 :=
  [1,8,25,9,10,26,17,2,3,18,27].get i

private noncomputable def co_rw_anchor_l (i : Fin 11) : Fin 49 :=
  [co_rw_old_l 0,co_rw_old_l 1,co_rw_old_l 4,co_rw_old_l 5,co_rw_old_l 6,co_rw_old_l 7,
    co_rw_old_l 8,co_rw_old_l 9,co_rw_old_l 10,co_rw_new_l 6,co_rw_new_l 3].get i

private noncomputable def co_rw_fixed_l (i : Fin 9) : Fin 29 := [1,17,2,3,8,25,9,10,26].get i

private noncomputable def co_rw_support_m : Formula 1 49 :=
  let D : Term 49 := .bound (co_rw_new_l 1)
  let B : Term 49 := .bound (co_rw_hist_l 28)
  let f : Term 49 := .bound (co_rw_new_l 8)
  rb_conj_m (fun i : Fin 29 => .mem (.bound (co_rw_hist_l i)) D) |>.conj
    (.conj (co_c1_cert0_m (fun i => .bound (co_rw_hist_l i))) (.conj
      (rb_conj_m fun i => Formula.extensionalEq (.bound (co_rw_hist_l (co_rw_pin_l i))) (.bound (co_rw_anchor_l i)))
      (.conj (Formula.isTransitive B) (.conj
        (rb_conj_m fun i : Fin 9 => .mem (.bound (co_rw_hist_l (co_rw_fixed_l i))) B)
        (.conj (.mem (.bound (co_rw_old_l 2)) B) (.conj (.mem f D)
          (.conj (co_inj0_m B (.bound (co_rw_old_l 0)) f) (.conj (.mem (.bound (co_rw_new_l 7)) D)
            (co_ns_trace0_m (.bound (co_rw_hist_l 24)) (.bound (co_rw_hist_l 21)) (.bound (co_rw_new_l 2)))))))))))

private theorem co_rw_support_closed_l : co_rw_support_m.FreeClosed := by
  refine_pack ⟨(rb_conj_closed_l _).mpr (fun _ => ⟨rfl,rfl⟩),
    co_c1_cert0_m_freeClosed _ (fun _ => rfl), (rb_conj_closed_l _).mpr (fun _ =>
      (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩), Formula.isTransitive_freeClosed _ rfl,
    (rb_conj_closed_l _).mpr (fun _ => ⟨rfl,rfl⟩),⟨rfl,rfl⟩,⟨rfl,rfl⟩,
    co_inj0_m_freeClosed _ _ _ rfl rfl rfl,⟨rfl,rfl⟩,co_ns_trace0_m_freeClosed _ _ _ rfl rfl rfl⟩

private theorem co_rw_support_delta_l : co_rw_support_m.IsDelta0 := by
  have δ {n} (f : Fin n → Formula 1 49) (h : ∀ j, (f j).IsDelta0) : (rb_conj_m f).IsDelta0 := by
    induction n with
    | zero => exact .truth
    | succ n ih => exact .conj (h 0) (ih _ (fun i => h i.succ))
  refine .conj (δ _ fun _ => .mem ..) (.conj (co_c1_cert0_delta_l ..) (.conj (δ _ fun _ => .atom ..)
    (.conj (Formula.isTransitive_delta0 ..) (.conj (δ _ fun _ => .mem ..)
    (.conj (.mem ..) (.conj (.mem ..) (.conj (co_inj0_delta_l ..)
      (.conj (.mem ..) (co_ns_trace0_delta_l ..)))))))))

private noncomputable def co_rw_local_l (i : Fin 9) : Fin 49 :=
  [co_rw_old_l 0,co_rw_new_l 0,co_rw_new_l 1,co_rw_new_l 2,co_rw_new_l 3,
    co_rw_new_l 4,co_rw_new_l 5,co_rw_new_l 6,co_rw_old_l 9].get i

private noncomputable def co_rw_iter_l (i : Fin 7) : Fin 49 :=
  [co_rw_old_l 0,co_rw_old_l 9,co_rw_old_l 10,co_rw_old_l 1,co_rw_new_l 6,co_rw_new_l 2,co_rw_new_l 4].get i

noncomputable def co_rw_trace_l (i : Fin 9) : Fin 49 :=
  [co_rw_old_l 0,co_rw_old_l 8,co_rw_old_l 9,co_rw_old_l 10,co_rw_old_l 1,
    co_rw_new_l 6,co_rw_new_l 2,co_rw_new_l 4,co_rw_new_l 7].get i

private noncomputable def co_rw_witness_l (i : Fin 6) : Fin 49 :=
  [co_rw_new_l 1,co_rw_new_l 6,co_rw_hist_l 23,co_rw_new_l 2,co_rw_new_l 7,co_rw_old_l 3].get i

private noncomputable def co_rw_body_m (ψ : Co_matrix_m 2) : Kh_form_m 49 :=
  .conj (Kh_form_m.of_formula_l co_rw_support_m co_rw_support_closed_l)
    (.conj (kh_rename_m co_base_hc_m co_rw_local_l) (.conj (kh_rename_m co_iterable_hc_m co_rw_iter_l)
      (.conj (kh_rename_m co_trace_hc_m co_rw_trace_l) (kh_rename_m (co_witness_hc_m ψ) co_rw_witness_l))))

/-- K5 只反射这一条存在句。原强迫、泛型和未坍塌的见证均未进入自由参数。 -/
noncomputable def co_witness_reflect_m (ψ : Co_matrix_m 2) : Kh_form_m 11 := kh_exists_n_m 38 (co_rw_body_m ψ)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 保留之后再次准备所需的全部实际档案及其原根支撑。 -/
structure Co_rw_support_d (w : Fin 49 → M.Domain) : Prop where
  inside : ∀ i, M.mem (w (co_rw_hist_l i)) (w (co_rw_new_l 1))
  cert : Co_c1_cert0_d K (w ∘ co_rw_hist_l)
  align : ∀ i, w (co_rw_hist_l (co_rw_pin_l i)) = w (co_rw_anchor_l i)
  trans : M.TransitiveSet (w (co_rw_hist_l 28))
  pins : ∀ i, M.mem (co_fixed_slots_l (w ∘ co_rw_hist_l) i) (w (co_rw_hist_l 28))
  seed : M.mem (w (co_rw_old_l 2)) (w (co_rw_hist_l 28))
  count_mem : M.mem (w (co_rw_new_l 8)) (w (co_rw_new_l 1))
  count : M.IsSetInjectionFromTo I (w (co_rw_new_l 8)) (w (co_rw_hist_l 28)) (w (co_rw_old_l 0))
  trace_mem : M.mem (w (co_rw_new_l 7)) (w (co_rw_new_l 1))
  ns : Co_ns_trace0_d (w (co_rw_hist_l 24)) (w (co_rw_hist_l 21)) (w (co_rw_new_l 2))

private theorem co_rw_support_sat_l (w : Fin 49 → M.Domain) :
    Formula.satisfies (⟨w,fun _ => w 0⟩ : Env M 49) co_rw_support_m ↔ Co_rw_support_d CM w := by
  let ρ : Env M 49 := ⟨w,fun _ => w 0⟩
  have p i : w (co_rw_hist_l (co_rw_fixed_l i)) = co_fixed_slots_l (w ∘ co_rw_hist_l) i := by
    exact (List.getElem_map (w ∘ co_rw_hist_l) (l := [1,17,2,3,8,25,9,10,26]) (h := i.isLt)).symm
  simp only [co_rw_support_m,Formula.satisfies_conj_iff,rb_conj_sat_l,Formula.satisfies_mem_iff,
    co_c1_cert0_sat_l K,Formula.satisfies_extensionalEq_iff_eq Z.1,Formula.satisfies_isTransitive_iff,
    co_inj0_sat_l Z.1,co_ns_trace0_sat_l]
  constructor
  · rintro ⟨inside,cert,align,tr,pins,seed,g,inj,b,ns⟩
    exact_pack ⟨inside,cert,align,tr,fun i => p i ▸ pins i,seed,g,(co_inj0_iff_l K).mp inj,b,ns⟩
  · rintro ⟨inside,cert,align,tr,pins,seed,g,inj,b,ns⟩
    exact_pack ⟨inside,cert,align,tr,fun i =>
      (show M.mem (w (co_rw_hist_l (co_rw_fixed_l i))) (w (co_rw_hist_l 28)) from (p i).symm ▸ pins i),
      seed,g,(co_inj0_iff_l K).mpr inj,b,ns⟩

private theorem co_rw_body_truth_l {ω Ω A : M.Domain} (ψ : Co_matrix_m 2) (w : Fin 49 → M.Domain)
    (own : ∀ i, Hmem_d I Ω (w i)) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (ew : w (co_rw_old_l 0) = ω)
    (pair : M.IsCartesianProduct I (w (co_rw_old_l 8)) ω ω)
    (letters : M.IsCartesianProduct I (w (co_rw_old_l 9)) ω (w (co_rw_old_l 8))) :
    Kh_truth_d A (Hmem_d I Ω) (co_rw_body_m ψ) w ↔
      Co_rw_support_d CM w ∧
      Co_condition_base_d Z ω (w (co_rw_new_l 0)) (w (co_rw_new_l 1)) (w (co_rw_new_l 2))
        (w (co_rw_new_l 3)) (w (co_rw_new_l 4)) (w (co_rw_new_l 5)) (w (co_rw_new_l 6)) ∧
      Kh_truth_d A (Hmem_d I Ω) co_iterable_hc_m (w ∘ co_rw_iter_l) ∧
      Kh_truth_d A (Hmem_d I Ω) co_trace_hc_m (w ∘ co_rw_trace_l) ∧
      Co_witness_in_d K ψ (w (co_rw_new_l 1)) (w (co_rw_new_l 6)) (w (co_rw_hist_l 23))
        (w (co_rw_new_l 2)) (w (co_rw_new_l 7)) (w (co_rw_old_l 3)) := by
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z (hΩ.isCardinal Z I)
  have tr x (hx : Hmem_d I Ω x) y (hy : M.mem y x) : Hmem_d I Ω y :=
    (hH y).mp (ZF.h_transitive_l I Z hH x ((hH x).mpr hx) y hy)
  have guard := (kh_delta0_truth_l Z.1 A tr co_rw_support_m co_rw_support_closed_l co_rw_support_delta_l w own
    (own 0)).trans (co_rw_support_sat_l CM w)
  have base := co_base_hc_truth_l CM (A := A) hw hΩ pair letters (p := w (co_rw_new_l 0))
    (X := w (co_rw_new_l 1)) (J := w (co_rw_new_l 2)) (a := w (co_rw_new_l 3)) (c := w (co_rw_new_l 4))
    (R := w (co_rw_new_l 5)) (k := w (co_rw_new_l 6))
  have vEq : (w ∘ co_rw_local_l) = (fun i : Fin 9 =>
      [ω,w (co_rw_new_l 0),w (co_rw_new_l 1),w (co_rw_new_l 2),w (co_rw_new_l 3),
        w (co_rw_new_l 4),w (co_rw_new_l 5),w (co_rw_new_l 6),w (co_rw_old_l 9)].get i) :=
    funext (Fin.cases ew (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun i => i.elim0)))))))))
  have read := (kh_rename_truth_l (A := A) (P := Hmem_d I Ω) co_base_hc_m co_rw_local_l w).trans
    (vEq.symm ▸ base (vEq ▸ fun i => own (co_rw_local_l i)))
  exact and_congr guard (and_congr read (and_congr (kh_rename_truth_l ..)
    (and_congr (kh_rename_truth_l ..) ((kh_rename_truth_l ..).trans
      (co_witness_hc_truth_l CM ψ tr _ (fun i => own (co_rw_witness_l i)))))))

/-- 反射句给出实际普通条件及其原档案。条件各坐标与有界见证共享同一记录。 -/
structure Co_rw_payload_d (ω Ω A : M.Domain) (ψ : Co_matrix_m 2)
    (a : Fin 11 → M.Domain) (w : Fin 49 → M.Domain) : Prop where
  fixed : ∀ i, w (co_rw_old_l i) = a i
  small : ∀ i, Hmem_d I Ω (w i)
  support : Co_rw_support_d CM w
  condition : ∃ Q : Co_pmax_condition_d Z ω Ω (a 1) (w (co_rw_new_l 0)),
    Q.D = w (co_rw_new_l 1) ∧ Q.J.val = w (co_rw_new_l 2) ∧ Q.a.val = w (co_rw_new_l 3) ∧
      Q.c = w (co_rw_new_l 4) ∧ Q.R = w (co_rw_new_l 5) ∧ Q.k.val = w (co_rw_new_l 6)
  trace : Kh_truth_d A (Hmem_d I Ω) co_trace_hc_m (w ∘ co_rw_trace_l)
  witness : Co_witness_in_d K ψ (w (co_rw_new_l 1)) (w (co_rw_new_l 6)) (w (co_rw_hist_l 23))
      (w (co_rw_new_l 2)) (w (co_rw_new_l 7)) (w (co_rw_old_l 3))

/-- 组合句在实际 HC 上双向读回真实条件、迭代档案、参数像检验和见证。 -/
theorem co_witness_reflect_iff_l {ω Ω A : M.Domain} (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (ψ : Co_matrix_m 2) (a : Fin 11 → M.Domain)
    (aw : a 0 = ω) (zero : ∀ y, ¬ M.mem y (a 1)) (own : ∀ i, Hmem_d I Ω (a i))
    (pair : M.IsCartesianProduct I (a 8) ω ω) (letters : M.IsCartesianProduct I (a 9) ω (a 8))
    (codes : Scode_d I ω (a 10)) :
    Kh_truth_d A (Hmem_d I Ω) (co_witness_reflect_m ψ) a ↔
      ∃ w, Co_rw_payload_d CM ω Ω A ψ a w := by
  let ρ : Env M 11 := ⟨a,fun _ => a 0⟩
  have pack (v : Fin 38 → M.Domain) (hv : ∀ i, Hmem_d I Ω (v i)) :
      ∀ j, Hmem_d I Ω ((rt_push_d ρ 38 v).bound j) := by
    intro j
    by_cases h : j.val < 38
    · exact (rt_push_new_l ρ v ⟨j.val,h⟩).symm ▸ hv ⟨j.val,h⟩
    · let i : Fin 11 := ⟨j.val-38,by have := j.isLt; omega⟩
      have eq : co_rw_old_l i = j := Fin.ext (by dsimp [co_rw_old_l,i]; omega)
      exact eq ▸ (rt_push_old_l ρ v i).symm ▸ own i
  have check (w : Fin 49 → M.Domain) (fix : ∀ i, w (co_rw_old_l i) = a i) (small : ∀ i, Hmem_d I Ω (w i)) :=
    co_rw_body_truth_l CM (A := A) ψ w small hw hΩ ((fix 0).trans aw)
      ((fix 8).symm ▸ pair) ((fix 9).symm ▸ (fix 8).symm ▸ letters)
  have iter (w : Fin 49 → M.Domain) (fix : ∀ i, w (co_rw_old_l i) = a i)
      (base : Co_condition_base_d Z ω (w (co_rw_new_l 0)) (w (co_rw_new_l 1)) (w (co_rw_new_l 2))
        (w (co_rw_new_l 3)) (w (co_rw_new_l 4)) (w (co_rw_new_l 5)) (w (co_rw_new_l 6))) :
      Kh_truth_d A (Hmem_d I Ω) co_iterable_hc_m (w ∘ co_rw_iter_l) ↔
        Co_iterable_d Z ω Ω (a 1) (w (co_rw_new_l 4)) (w (co_rw_new_l 6)) (w (co_rw_new_l 2)) := by
    have eq : (w ∘ co_rw_iter_l) = (fun i : Fin 7 =>
        [ω,a 9,a 10,a 1,w (co_rw_new_l 6),w (co_rw_new_l 2),w (co_rw_new_l 4)].get i) :=
      funext (Fin.cases ((fix 0).trans aw) (Fin.cases (fix 9) (Fin.cases (fix 10) (Fin.cases (fix 1)
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)))))))
    exact eq.symm ▸ co_base_iter_hc_l CM wf hw hΩ zero base pair letters codes
  change Kh_truth_d A (Hmem_d I Ω) (kh_exists_n_m 38 (co_rw_body_m ψ)) ρ.bound ↔ _
  rw [kh_exists_n_truth_l]
  constructor
  · rintro ⟨v,hv,truth⟩
    let w := (rt_push_d ρ 38 v).bound
    have fix : ∀ i, w (co_rw_old_l i) = a i := rt_push_old_l ρ v
    have small := pack v hv
    obtain_dep ⟨sup,base,it,trace,wit⟩ := (check w fix small).mp truth
    obtain_dep ⟨Q,qd,qc,qr,qk,qj,qa⟩ := co_condition_base_make_l Z wf hw base ((iter w fix base).mp it)
    exact_pack ⟨w,fix,small,sup,⟨Q,qd,qj,qa,qc,qr,qk⟩,trace,wit⟩
  · rintro ⟨w,fix,small,sup,⟨Q,qd,qj,qa,qc,qr,qk⟩,trace,wit⟩
    let v (i : Fin 38) := w ⟨i,by omega⟩
    have env : (rt_push_d ρ 38 v).bound = w := by
      funext j
      by_cases h : j.val < 38
      · exact rt_push_new_l ρ v ⟨j.val,h⟩
      · let i : Fin 11 := ⟨j.val-38,by have := j.isLt; omega⟩
        have eq : co_rw_old_l i = j := Fin.ext (by dsimp [co_rw_old_l,i]; omega)
        exact eq ▸ (rt_push_old_l ρ v i).trans (fix i).symm
    have base := qd ▸ qj ▸ qa ▸ qc ▸ qr ▸ qk ▸ co_condition_base_of_l Z wf hw Q
    have it := (iter w fix base).mpr (qc ▸ qj ▸ qk ▸ Q.iterable)
    exact ⟨v,fun i => small ⟨i,by omega⟩,env.symm ▸ (check w fix small).mpr ⟨sup,base,it,trace,wit⟩⟩

/-- 原条件码、指定输入和全部原语法对象均是实际 HC 参数。 -/
theorem co_rw_source_hc_l {ω Ω z p x P L C : M.Domain} (hw : M.IsOmega ω)
    (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (Q : Co_pmax_condition_d Z ω Ω z p) (xQ : M.mem x Q.D)
    (pair : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C) :
    ∀ i, Hmem_d I Ω (co_rw_source_l ω z p x Q.c Q.k.val Q.J.val Q.a.val P L C i) := by
  obtain_dep ⟨id,ii⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨id,ii.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,id,ii.1⟩ hΩ
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z reg.isCardinal
  have wH := ZF.h_ordinal_l I Z reg.isLimitOrdinal hH wΩ
  have pH := co_condition_hc_l Z hw reg.isLimitOrdinal wΩ hH Q
  have dH := (hH Q.D).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal Q.transitive (fun _ h => h) wΩ Q.count)
  have inH a (h : M.mem a Q.D) := ZF.h_transitive_l I Z hH Q.D dH a h
  have RH := ZFC.h_relation_l CM hw reg wΩ hH dH dH (R := Q.R) (fun t ht => by
    obtain_dep ⟨a,b,ab⟩ := Q.src.1.2.2.1 t ht
    obtain_dep ⟨ha,hb,_⟩ := (Q.src.2 a b).mp ⟨t,ab,ht⟩
    exact ⟨a,ha,b,hb,ab⟩)
  have cH := ZFC.h_kpair_l CM hw reg wΩ hH Q.src.1.1 dH RH
  have PH := ZFC.h_product_l CM hw reg wΩ hH wH wH pair
  obtain_dep ⟨LH,CH⟩ := co_iter_syntax_hc_l CM hw reg wΩ hH pair ops codes
  obtain_dep ⟨o,ho,ow⟩ := hw.1.1
  have ez := Z.1.eq_of_same_members o z fun a => iff_of_false (ho a) (zero a)
  have zH := ZF.h_transitive_l I Z hH ω wH z (ez ▸ ow)
  intro i
  apply (hH _).mp
  exact Fin.cases wH (Fin.cases zH (Fin.cases pH (Fin.cases (inH x xQ)
    (Fin.cases cH (Fin.cases (inH _ Q.k.property)
      (Fin.cases (inH _ Q.J.property) (Fin.cases (inH _ Q.a.property)
        (Fin.cases PH (Fin.cases LH (Fin.cases CH fun i => i.elim0)))))))))) i

/-- 实际准备输出直接实现反射句，原档案各坐标和见证取值都逐项保留。 -/
theorem Co_prepared_q_d.reflect_sentence_l {ω Ω A z p x q s b P L C : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (zero : ∀ y, ¬ M.mem y z) (Q : Co_pmax_condition_d Z ω Ω z p) (xQ : M.mem x Q.D)
    {v : Fin 29 → M.Domain} (d : Co_prepared_q_d CM ω Ω A z Q.D p s b v)
    (code : Rt_tuple_d (fun i : Fin 3 => [d.D,d.J.val,d.a.val].get i) q)
    (pair : M.IsCartesianProduct I P ω ω) (ops : M.IsCartesianProduct I L ω P) (codes : Scode_d I ω C)
    (hz : v 8 = z) (hk : v 9 = Q.k.val) (hJ : v 10 = Q.J.val) (hc : v 25 = Q.c) (ha : v 26 = Q.a.val)
    (ψ : Co_matrix_m 2) (wit : Co_witness_in_d K ψ d.D d.k.val (v 23) d.J.val d.A₀ x) :
    Kh_truth_d A (Hmem_d I Ω) (co_witness_reflect_m ψ)
      (co_rw_source_l ω z p x Q.c Q.k.val Q.J.val Q.a.val P L C) := by
  let a := co_rw_source_l ω z p x Q.c Q.k.val Q.J.val Q.a.val P L C
  have own : ∀ i, Hmem_d I Ω (a i) := co_rw_source_hc_l CM hw hΩ zero Q xQ pair ops codes
  apply (co_witness_reflect_iff_l CM wf hw hΩ ψ a rfl zero own pair ops codes).mpr
  obtain_dep ⟨inside,cert⟩ := d.archive_read_l CM
  have supp := d.support
  rcases supp with ⟨trans,pins,seed,g,gD,ginj⟩
  let u : Fin 9 → M.Domain := fun i => [q,d.D,d.J.val,d.a.val,d.c,d.R,d.k.val,d.A₀,g].get i
  let t : Fin (29+9) → M.Domain := Fin.addCases (motive := fun _ => M.Domain) v u
  let w : Fin ((29+9)+11) → M.Domain := Fin.addCases (motive := fun _ => M.Domain) t a
  have old (i : Fin 11) : w (co_rw_old_l i) = a i := Fin.addCases_right ..
  have new (i : Fin 9) : w (co_rw_new_l i) = u i := (Fin.addCases_left ..).trans (Fin.addCases_right ..)
  have arch (i : Fin 29) : w (co_rw_hist_l i) = v i := (Fin.addCases_left ..).trans (Fin.addCases_left ..)
  have vEq : w ∘ co_rw_hist_l = v := funext arch
  obtain_dep ⟨id,ii⟩ := ZF.exists_identityBijection Z I ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨id,ii.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,id,ii.1⟩ hΩ
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z reg.isCardinal
  have qH := co_condition_hc_l Z hw reg.isLimitOrdinal wΩ hH (d.condition_l CM code)
  have dH := (hH d.D).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal d.transitive (fun _ h => h) wΩ d.count)
  have inH (x) (hx : M.mem x d.D) := ZF.h_transitive_l I Z hH d.D dH x hx
  have RH := ZFC.h_relation_l CM hw reg wΩ hH dH dH (R := d.R) (fun t ht => by
    obtain_dep ⟨a,b,ab⟩ := d.src.1.2.2.1 t ht
    obtain_dep ⟨ha,hb,_⟩ := (d.src.2 a b).mp ⟨t,ab,ht⟩
    exact ⟨a,ha,b,hb,ab⟩)
  have cH := ZFC.h_kpair_l CM hw reg wΩ hH d.src.1.1 dH RH
  have row : ∀ j, M.mem (u j) H := Fin.cases qH (Fin.cases dH
    (Fin.cases (inH _ d.J.property) (Fin.cases (inH _ d.a.property) (Fin.cases cH
      (Fin.cases RH (Fin.cases (inH _ d.k.property) (Fin.cases (inH _ d.A_mem)
        (Fin.cases (inH _ gD) fun j => j.elim0))))))))
  have small : ∀ i, Hmem_d I Ω (w i) := Fin.addCases (motive := fun i => Hmem_d I Ω (w i))
    (Fin.addCases (motive := fun i => Hmem_d I Ω (w (i.castAdd 11)))
      (fun i => (arch i).symm ▸ (hH _).mp (inH _ (inside i)))
      (fun i => (new i).symm ▸ (hH _).mp (row i))) (fun i => (old i).symm ▸ own i)
  have pp := Z.1.eq_of_same_members (v 17) P fun t => (d.program.1 t).trans (pair t).symm
  have ll := Z.1.eq_of_same_members (v 2) L fun t => ((pp ▸ d.program.2.1) t).trans (ops t).symm
  have cc := scode_unique_l I Z.1 d.program.2.2 codes
  have align (i : Fin 11) :
      v (co_rw_pin_l i) = ([ω,z,Q.c,Q.k.val,Q.J.val,Q.a.val,P,L,C,d.k.val,d.a.val].get i) :=
    Fin.cases d.archive_omega (Fin.cases hz (Fin.cases hc (Fin.cases hk (Fin.cases hJ (Fin.cases ha
      (Fin.cases pp (Fin.cases ll (Fin.cases cc (Fin.cases d.height_eq.symm
        (Fin.cases d.parameter_eq.symm fun i => i.elim0)))))))))) i
  have trEq : (w ∘ co_rw_trace_l) = (fun i : Fin 9 => [ω,P,L,C,z,d.k.val,d.J.val,d.c,d.A₀].get i) :=
    funext (Fin.cases (old 0) (Fin.cases (old 8) (Fin.cases (old 9) (Fin.cases (old 10) (Fin.cases (old 1)
      (Fin.cases (new 6) (Fin.cases (new 2) (Fin.cases (new 4) (Fin.cases (new 7) fun i => i.elim0)))))))))
  refine_pack ⟨w,old,small,?_,⟨d.condition_l CM code,(new 1).symm,(new 2).symm,(new 3).symm,
    (new 4).symm,(new 5).symm,(new 6).symm⟩,
    trEq.symm ▸ d.trace_hc_l CM hw hΩ pair ops codes (trEq ▸ fun i => small (co_rw_trace_l i)),?_⟩
  · refine_pack ⟨fun i => (arch i).symm ▸ (new 1).symm ▸ inside i,vEq.symm ▸ cert,?_,
      (arch 28).symm ▸ trans,fun i => vEq.symm ▸ (arch 28).symm ▸ pins i,
      (old 2).symm ▸ (arch 28).symm ▸ seed,(new 8).symm ▸ (new 1).symm ▸ gD,
      (new 8).symm ▸ (arch 28).symm ▸ (old 0).symm ▸ ginj,(new 7).symm ▸ (new 1).symm ▸ d.A_mem,
      (arch 24).symm ▸ (arch 21).symm ▸ (new 2).symm ▸ d.trace⟩
    intro i
    exact (arch _).trans ((align i).trans
      (Fin.cases (old 0).symm (Fin.cases (old 1).symm (Fin.cases (old 4).symm (Fin.cases (old 5).symm
        (Fin.cases (old 6).symm (Fin.cases (old 7).symm (Fin.cases (old 8).symm (Fin.cases (old 9).symm
          (Fin.cases (old 10).symm (Fin.cases (new 6).symm (Fin.cases (new 3).symm
            fun j => j.elim0)))))))))) i))
  exact (new 1).symm ▸ (new 6).symm ▸ (arch 23).symm ▸ (new 2).symm ▸ (new 7).symm ▸ (old 3).symm ▸ wit

end YesMetaZFC.SetTheory.Pmax
