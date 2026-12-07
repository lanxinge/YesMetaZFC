import YesMetaZFC.SetTheory.Pmax.Condition.FamilyPrepared
import YesMetaZFC.SetTheory.Collapse.EmbeddingFixed
import YesMetaZFC.SetTheory.Pmax.Parameter.HCSourceFormula
import YesMetaZFC.SetTheory.Pmax.Parameter.HCFormulaTruth

section _merged_0_PreparedTraceHistory
/-! # 在实际传递末行读取准备条件的参数像 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 当原历史已经给出传递末行，准备条件的坍塌腿就在该行计算。
    这把整条历史的参数迹落实到原文中用于搬运见证的指定箭头。 -/
theorem Co_prepared_q_d.trace_history_l {ω Ω A z X p s x α T N G H i d Y R j : M.Domain}
    {v : Fin 29 → M.Domain} (q : Co_prepared_q_d CM ω Ω A z X p s x v) (hw : M.IsOmega ω)
    (bound : ∀ u, M.mem u α → u = Ω ∨ M.mem u Ω)
    (diag : It_diagram_d I ω α T N G)
    (lin : ∀ k l, M.mem l α → M.mem k l → Rd_entry_d k l T)
    (root : Rd_entry_d z q.c N) (steps : Il_input_successors_d Z ω α N G z q.k.val q.J.val H)
    (lim : Il_input_limits_d Z α N G)
    (last : Rd_entry_d i d N) (tr : M.TransitiveSet Y) (src : Smem_d I d Y R) (leg : It_map_d G z i j) :
    ∃ B, M.mem B Y ∧ Rd_entry_d q.A₀ B j ∧ (∀ t, M.mem t B ↔ M.mem t A ∧ M.mem t Y) := by
  obtain_dep ⟨D,c,S,k,B,trD,dst,_,collapsed,bD,ab,trace,_⟩ :=
    q.stages α T N G H i bound diag lin root steps lim ((diag.model_domain i).mpr ⟨d,last⟩)
  obtain_dep ⟨a,U,L,p,h,ia,model,map,bij,hm,entries⟩ := collapsed
  have ea := diag.model_function.2 i a d ia last
  subst a
  obtain_dep ⟨eU,eL⟩ := smdl_unique_l I model src.1
  subst U L
  have ep := diag.map_unique_l Z map leg
  subst p
  have rel a b u w (aU : Rd_entry_d a u h) (bW : Rd_entry_d b w h) :=
    hm.member_l I Z hw src dst aU bW
  obtain_dep ⟨sub,fix⟩ := mem_embedding_fixed_l Z tr bij.1 rel trD (fun y hY => (bij.2 y hY).imp fun _ h => h.2)
  have sub' : M.MemberSubset Y D := by
    intro y hy
    obtain_dep ⟨u,hu,yu⟩ := bij.1.1.2.2 y hy
    have eq := bij.1.2 y u u yu (fix u hu)
    exact eq.symm ▸ hu
  have eq := Z.1.eq_of_same_members _ _ fun y => ⟨sub y,sub' y⟩
  subst D
  obtain_dep ⟨a,aa,ba⟩ := (entries q.A₀ B).mp ab
  have eq := bij.1.1.1.2 a a B (fix a (bij.1.1.input_mem_of_pairMember ba)) ba
  exact ⟨B,bD,eq ▸ aa,trace⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_PreparedTraceHistory

section _merged_1_TraceHistoryHC
/-! # 实际加强历史保持实数参数迹的有限 HC 检验 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 固定项依次为 ω、自然数积、字母积、语法码域、零、根高度、根理想与根成员图。 -/
noncomputable def co_trace_slots_l (i : Fin 8) : Fin 29 := [1,17,2,3,8,9,10,25].get i

private noncomputable def co_tr_slot_l (i : Fin 29) : Fin (9+29) := ⟨i,by omega⟩
private noncomputable def co_tr_old_l (i : Fin 9) : Fin (9+29) := ⟨29+i,by omega⟩

private noncomputable def co_tr_guard_m : Formula 1 (9+29) :=
  .conj (co_c1_cert0_m (fun i => .bound (co_tr_slot_l i))) (rb_conj_m fun i =>
    Formula.extensionalEq (.bound (co_tr_slot_l (co_trace_slots_l i))) (.bound (co_tr_old_l (i.castAdd 1))))

private theorem co_tr_guard_closed_l : co_tr_guard_m.FreeClosed :=
  ⟨co_c1_cert0_m_freeClosed _ (fun _ => rfl),
    (rb_conj_closed_l _).mpr fun _ => (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩

private theorem co_tr_guard_delta_l : co_tr_guard_m.IsDelta0 := by
  have finite {n} (φ : Fin n → Formula 1 (9+29)) (δ : ∀ i, (φ i).IsDelta0) :
      (rb_conj_m φ).IsDelta0 := by
    induction n with
    | zero => exact .truth
    | succ n ih => exact .conj (δ 0) (ih _ fun i => δ i.succ)
  exact .conj (co_c1_cert0_delta_l ..) (finite _ fun _ => .atom ..)

private noncomputable def co_tr_value_m : Formula 1 (9+29+1) :=
  .conj (.mem .newest (.bound (co_tr_slot_l 21).succ))
    (rd_entry0_m (.bound (co_tr_old_l 8).succ) .newest (.bound (co_tr_slot_l 23).succ))

private noncomputable def co_tr_match_m : Kh_form_m (9+29+1) :=
  let p : Kh_form_m (9+29+2) := .member 0 1
  let q : Kh_form_m (9+29+2) := .holds 0
  .neg (.existsE (.conj (.member 0 (co_tr_slot_l 21).succ.succ)
    (.neg (.conj (.neg (.conj p (.neg q))) (.neg (.conj q (.neg p)))))))

private noncomputable def co_tr_image_m : Kh_form_m (9+29) :=
  .existsE (.conj (Kh_form_m.of_formula_l co_tr_value_m (by decide)) co_tr_match_m)

/-- 检验所有遗传可数的原档案，最后一个自由参数是根中实际的 A 迹。 -/
noncomputable def co_trace_hc_m : Kh_form_m 9 :=
  .neg (kh_exists_n_m 29 (.conj (Kh_form_m.of_formula_l co_tr_guard_m co_tr_guard_closed_l)
    (.neg co_tr_image_m)))

variable (K : M.Models KP)

/-- 解析该有限句子的语义。其对参数谓词的访问只在原档案指定的末模型中。 -/
theorem co_trace_hc_truth_l {A : M.Domain} {P : M.Domain → Prop}
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) (a : Fin 9 → M.Domain) (own : ∀ i, P (a i)) :
    Kh_truth_d A P co_trace_hc_m a ↔
      ∀ v : Fin 29 → M.Domain, (∀ i, P (v i)) → Co_c1_cert0_d K v →
        (∀ i : Fin 8, v (co_trace_slots_l i) = a (i.castAdd 1)) →
        ∃ B, M.mem B (v 21) ∧ Rd_entry_d (a 8) B (v 23) ∧
          ∀ t, M.mem t B ↔ M.mem t A ∧ M.mem t (v 21) := by
  classical
  let ρ : Env M 9 := ⟨a,fun _ => a 0⟩
  let η (v : Fin 29 → M.Domain) := rt_push_d ρ 29 v
  have arg (v : Fin 29 → M.Domain) (i : Fin 29) := rt_push_new_l ρ v i
  have old (v : Fin 29 → M.Domain) (i : Fin 9) := rt_push_old_l ρ v i
  have env (v : Fin 29 → M.Domain) (h : ∀ i, P (v i)) (i : Fin (9+29)) :
      P ((η v).bound i) := by
    by_cases hi : i.val < 29
    · exact (arg v ⟨i.val,hi⟩).symm ▸ h ⟨i.val,hi⟩
    · let j : Fin 9 := ⟨i.val-29,by have := i.isLt; omega⟩
      have e : co_tr_old_l j = i := Fin.ext (by dsimp [co_tr_old_l,j]; omega)
      exact e ▸ (old v j).symm ▸ own j
  have guard (v : Fin 29 → M.Domain) (h : ∀ i, P (v i)) :
      Kh_truth_d A P (Kh_form_m.of_formula_l co_tr_guard_m co_tr_guard_closed_l) (η v).bound ↔
        Co_c1_cert0_d K v ∧ ∀ i : Fin 8, v (co_trace_slots_l i) = a (i.castAdd 1) := by
    refine (kh_delta0_truth_l K.1 A tr co_tr_guard_m co_tr_guard_closed_l co_tr_guard_delta_l
      (η v).bound (env v h) (own 0)).trans ?_
    refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
    · have slots : (fun i => (η v).bound (co_tr_slot_l i)) = v := funext (arg v)
      exact (co_c1_cert0_sat_l K _ _).trans (Iff.of_eq (congrArg (Co_c1_cert0_d K) slots))
    · refine (rb_conj_sat_l _ _).trans (forall_congr' fun i => ?_)
      refine (Formula.satisfies_extensionalEq_iff_eq K.1 ..).trans ?_
      change ((η v).bound (co_tr_slot_l (co_trace_slots_l i)) = (η v).bound (co_tr_old_l (i.castAdd 1))) ↔ _
      rw [show (η v).bound (co_tr_slot_l (co_trace_slots_l i)) = _ from arg v (co_trace_slots_l i),
        show (η v).bound (co_tr_old_l (i.castAdd 1)) = _ from old v (i.castAdd 1)]
  have image (v : Fin 29 → M.Domain) (h : ∀ i, P (v i)) (cert : Co_c1_cert0_d K v) :
      Kh_truth_d A P co_tr_image_m (η v).bound ↔
        ∃ B, M.mem B (v 21) ∧ Rd_entry_d (a 8) B (v 23) ∧
          ∀ t, M.mem t B ↔ M.mem t A ∧ M.mem t (v 21) := by
    have value B (hB : P B) :
        Kh_truth_d A P (Kh_form_m.of_formula_l co_tr_value_m (by decide)) (Fin.cases B (η v).bound) ↔
          M.mem B (v 21) ∧ Rd_entry_d (a 8) B (v 23) := by
      refine (kh_delta0_truth_l K.1 A tr co_tr_value_m _ (.conj (.mem ..) (rd_entry0_delta_l ..)) _
        (Fin.cases hB (env v h)) hB).trans ?_
      refine (Formula.satisfies_conj_iff ..).trans
        ((and_congr (Formula.satisfies_mem_iff ..) (rd_entry0_sat_l K.1 _ ..)).trans ?_)
      change (M.mem B ((η v).bound (co_tr_slot_l 21)) ∧
        Rd_entry_d ((η v).bound (co_tr_old_l 8)) B ((η v).bound (co_tr_slot_l 23))) ↔ _
      rw [show (η v).bound (co_tr_slot_l 21) = _ from arg v 21,
        show (η v).bound (co_tr_old_l 8) = _ from old v 8,
        show (η v).bound (co_tr_slot_l 23) = _ from arg v 23]
    have read B :
        Kh_truth_d A P co_tr_match_m (Fin.cases B (η v).bound) ↔
          ∀ t, M.mem t (v 21) → (M.mem t B ↔ M.mem t A) := by
      simp only [co_tr_match_m,Kh_truth_d,not_exists,Fin.cases_zero,Fin.cases_succ]
      refine ⟨fun h₀ t ty => ?_,fun h₀ t ⟨_,ty,no⟩ => ?_⟩
      · have yes := Classical.byContradiction fun no => h₀ t ⟨tr _ (h 21) t ty,ty,no⟩
        exact ⟨fun ht => Classical.byContradiction fun n => yes.1 ⟨ht,n⟩,
          fun ht => Classical.byContradiction fun n => yes.2 ⟨ht,n⟩⟩
      · exact no ⟨fun ⟨b,n⟩ => n ((h₀ t ty).mp b),fun ⟨b,n⟩ => n ((h₀ t ty).mpr b)⟩
    constructor
    · rintro ⟨B,hB,chk,yes⟩
      obtain ⟨by₀,entry⟩ := (value B hB).mp chk
      refine ⟨B,by₀,entry,fun t => ⟨fun tb => ?_,fun ⟨ta,ty⟩ => ((read B).mp yes t ty).mpr ta⟩⟩
      have ty : M.mem t (v 21) := by
        obtain_dep ⟨_,_,_,model,_⟩ := cert.2
        exact ((co_member0_iff_l K).mp model).1 B by₀ t tb
      exact ⟨((read B).mp yes t ty).mp tb,ty⟩
    · rintro ⟨B,by₀,entry,yes⟩
      have hB := tr _ (h 21) B by₀
      exact ⟨B,hB,(value B hB).mpr ⟨by₀,entry⟩,(read B).mpr fun t ty =>
        (yes t).trans (and_iff_left ty)⟩
  change ¬ Kh_truth_d A P (kh_exists_n_m 29 _) ρ.bound ↔ _
  rw [kh_exists_n_truth_l]
  constructor
  · intro h v hv cert slots
    apply (image v hv cert).mp
    exact Classical.byContradiction fun no => h ⟨v,hv,(guard v hv).mpr ⟨cert,slots⟩,no⟩
  · rintro h ⟨v,hv,g,no⟩
    obtain_dep ⟨cert,slots⟩ := (guard v hv).mp g
    exact no ((image v hv cert).mpr (h v hv cert slots))

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- 实际准备条件满足有限迹检验。对任意合格档案，直接使用原末腿上的迹，免去反射完整 C3 模式。 -/
theorem Co_prepared_q_d.trace_hc_l {ω Ω A z X p s x P L C : M.Domain}
    {w : Fin 29 → M.Domain} (q : Co_prepared_q_d CM ω Ω A z X p s x w)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber J Ω ω)
    (prod : M.IsCartesianProduct J P ω ω) (ops : M.IsCartesianProduct J L ω P)
    (codes : Scode_d J ω C) :
    let a : Fin 9 → M.Domain := fun i => [ω,P,L,C,z,q.k.val,q.J.val,q.c,q.A₀].get i
    (∀ i, Hmem_d J Ω (a i)) → Kh_truth_d A (Hmem_d J Ω) co_trace_hc_m a := by
  intro a own
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l J Z (hΩ.isCardinal Z J)
  have tr x (hx : Hmem_d J Ω x) y (hy : M.mem y x) : Hmem_d J Ω y :=
    (hH y).mp (ZF.h_transitive_l J Z hH x ((hH x).mpr hx) y hy)
  apply (co_trace_hc_truth_l (ZF.modelsKP Z) tr a own).mpr
  intro v small cert align
  have ew : v 1 = ω := align 0
  have eL : v 2 = L := align 2
  have eC : v 3 = C := align 3
  have ez : v 8 = z := align 4
  have ek : v 9 = q.k.val := align 5
  have ej : v 10 = q.J.val := align 6
  have ec : v 25 = q.c := align 7
  obtain_dep ⟨_,root,last,Y,map,_⟩ := cert.2
  have start : Rd_entry_d z q.c (v 6) := ez ▸ ec ▸ root
  have history : Il_history0_d (ZF.modelsKP Z) (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)
      (v 7) (v 8) (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) (v 15) (v 16) := cert.1
  rw [ew,eL,eC,ez,ek,ej] at history
  obtain_dep ⟨diag,lin,steps,lim⟩ := Il_history0_d.read_l Z hw start q.src.1 q.kpD prod ops codes history
  have aΩ := Prep.h_ordinal_lt_of_mem_l CM (hΩ.isCardinal Z J) hH diag.order.ordinal ((hH _).mpr (small 4))
  have bound i (hi : M.mem i (v 4)) : i = Ω ∨ M.mem i Ω := .inr (hΩ.1.transitive _ aΩ _ hi)
  obtain_dep ⟨trY,src⟩ := (co_member0_iff_l (ZF.modelsKP Z)).mp Y
  exact q.trace_history_l CM hw bound diag lin start steps lim last trY src
    (ez ▸ it_map0_iff_l.mp map)

/-- 用同一背景的实际再次准备来兑现已反射的迹检验。
    末端用的箭头就是新准备档案中的原箭头。 -/
theorem Co_prepared_q_d.trace_read_hc_l {ω Ω A z p s x P L C A₀ : M.Domain}
    (Q : Co_pmax_condition_d Z ω Ω z p) {v : Fin 29 → M.Domain}
    (q : Co_prepared_q_d CM ω Ω A z Q.D p s x v)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber J Ω ω)
    (prod : M.IsCartesianProduct J P ω ω) (ops : M.IsCartesianProduct J L ω P)
    (codes : Scode_d J ω C)
    (hz : v 8 = z) (hk : v 9 = Q.k.val) (hJ : v 10 = Q.J.val) (hc : v 25 = Q.c) :
    let a : Fin 9 → M.Domain := fun i => [ω,P,L,C,z,Q.k.val,Q.J.val,Q.c,A₀].get i
    (∀ i, Hmem_d J Ω (a i)) → Kh_truth_d A (Hmem_d J Ω) co_trace_hc_m a →
      ∃ B, M.mem B (v 21) ∧ Rd_entry_d A₀ B (v 23) ∧
        ∀ t, M.mem t B ↔ M.mem t A ∧ M.mem t (v 21) := by
  intro a own truth
  let K := ZF.modelsKP Z
  obtain_dep ⟨e,ee⟩ := ZF.exists_identityBijection Z J ω
  have wΩ := (hΩ.2 ω (hw.isOrdinal K)).mpr ⟨e,ee.1⟩
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l J Z (hΩ.isCardinal Z J)
  have tr t (ht : Hmem_d J Ω t) y (hy : M.mem y t) :
      Hmem_d J Ω y := (hH y).mp (ZF.h_transitive_l J Z hH t ((hH t).mpr ht) y hy)
  obtain_dep ⟨inside,cert⟩ := q.archive_read_l CM
  have size i := ZF.hmem_of_transitive_l J Z q.transitive (inside i) wΩ q.count
  have eP := Z.1.eq_of_same_members (v 17) P fun u => (q.program.1 u).trans (prod u).symm
  have eL := Z.1.eq_of_same_members (v 2) L fun u => ((eP ▸ q.program.2.1) u).trans (ops u).symm
  have eC := scode_unique_l J Z.1 q.program.2.2 codes
  exact (co_trace_hc_truth_l K tr a own).mp truth v size cert
    (Fin.cases q.archive_omega (Fin.cases eP (Fin.cases eL (Fin.cases eC
      (Fin.cases hz (Fin.cases hk (Fin.cases hJ (Fin.cases hc fun i => i.elim0))))))))

end YesMetaZFC.SetTheory.Pmax
end _merged_1_TraceHistoryHC
