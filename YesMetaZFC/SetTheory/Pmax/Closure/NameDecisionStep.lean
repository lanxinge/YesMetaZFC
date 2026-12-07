import YesMetaZFC.SetTheory.Pmax.Closure.NameDecisionReflect
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport

/-! # 准备行的名称决定后继与实际高度约束 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive
universe u
variable {M : Structure.{u}}

/-- 把使用同一谓词的有限公式放入公共参数列。 -/
noncomputable def co_decision_rename_m : {n m : Nat} → Kh_form_m n → (Fin n → Fin m) → Kh_form_m m
  | _, _, .falsum, _ => .falsum
  | _, _, .equal i j, t => .equal (t i) (t j)
  | _, _, .member i j, t => .member (t i) (t j)
  | _, _, .holds i, t => .holds (t i)
  | _, _, .neg φ, t => .neg (co_decision_rename_m φ t)
  | _, _, .conj φ ψ, t => .conj (co_decision_rename_m φ t) (co_decision_rename_m ψ t)
  | _, _, .existsE φ, t => .existsE (co_decision_rename_m φ (Fin.cases 0 (fun i => (t i).succ)))

theorem co_decision_rename_sat_l (A : M.Domain) (P : M.Domain → Prop)
    {n m} (φ : Kh_form_m n) (t : Fin n → Fin m) (v : Fin m → M.Domain) :
    Kh_truth_d A P (co_decision_rename_m φ t) v ↔ Kh_truth_d A P φ (fun i => v (t i)) := by
  induction φ generalizing m with
  | falsum | equal | member | holds => rfl
  | neg _ ih => exact not_congr (ih t v)
  | conj _ _ ih jh => exact and_congr (ih t v) (jh t v)
  | existsE ψ ih =>
    exact exists_congr fun a => and_congr_right fun _ =>
      (ih _ _).trans (by rw [show (fun i => Fin.cases a v (Fin.cases 0 (fun k => (t k).succ) i)) =
        Fin.cases a (fun k => v (t k)) from funext (Fin.cases rfl (fun _ => rfl))])

private noncomputable def co_name_height_slots_l : Fin 3 → Term 7 := fun j => [Term.bound 3,Term.bound 2,Term.bound 1].get j

private noncomputable def co_name_height_body_l : Formula 1 7 :=
  .conj (rt_tuple0_m co_name_height_slots_l (.bound 6))
    (.conj (cl_upper_height_m (.bound 3) (.bound 4) .newest) (.mem (.bound 5) .newest))

private theorem co_name_height_closed_l : co_name_height_body_l.FreeClosed :=
  ⟨rt_tuple0_closed_l _ _ (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))) rfl,
    cl_upper_height_m_freeClosed _ _ _ rfl rfl rfl,rfl,rfl⟩

private noncomputable def co_name_height_form_l : Kh_form_m 3 :=
  .existsE (.existsE (.existsE (.existsE (Kh_form_m.of_formula_l co_name_height_body_l co_name_height_closed_l))))

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

include Z in
private theorem co_name_height_sat_l {P : M.Domain → Prop} (A ω α q : M.Domain)
    (tr : ∀ x, P x → ∀ y, M.mem y x → P y) (w : P ω) (hα : P α) (hq : P q) :
    Kh_truth_d A P co_name_height_form_l (fun j : Fin 3 => [ω,α,q].get j) ↔
      ∃ D, P D ∧ ∃ J, P J ∧ ∃ a, P a ∧ ∃ δ, P δ ∧
        Rt_tuple_d (fun j : Fin 3 => [D,J,a].get j) q ∧ Cl_upper_height_d D ω δ ∧ M.mem α δ := by
  have read D J a δ (d : P D) (j : P J) (b : P a) (k : P δ) :
      let v := Fin.cases δ (Fin.cases a (Fin.cases J (Fin.cases D (fun i : Fin 3 => [ω,α,q].get i))))
      Kh_truth_d A P (Kh_form_m.of_formula_l co_name_height_body_l co_name_height_closed_l) v ↔
        Rt_tuple_d (fun j : Fin 3 => [D,J,a].get j) q ∧ Cl_upper_height_d D ω δ ∧ M.mem α δ := by
    let v : Fin 7 → M.Domain := Fin.cases δ (Fin.cases a (Fin.cases J (Fin.cases D (fun i : Fin 3 => [ω,α,q].get i))))
    let ρ : Env M 7 := ⟨v,fun _ => ω⟩
    have own : ∀ i, P (v i) :=
      Fin.cases k (Fin.cases b (Fin.cases j (Fin.cases d
        (Fin.cases w (Fin.cases hα (Fin.cases hq (fun i => i.elim0)))))))
    have ev : (fun i => (co_name_height_slots_l i).eval ρ) = (fun i : Fin 3 => [D,J,a].get i) :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    have tuple := rt_tuple0_sat_l Z.1 ρ co_name_height_slots_l (.bound 6)
    rw [ev] at tuple
    exact (kh_delta0_truth_l Z.1 A tr co_name_height_body_l co_name_height_closed_l
      (.conj (rt_tuple0_delta_l ..) (.conj (cl_height0_delta_l ..) (.mem ..))) v own w).trans
      ((Formula.satisfies_conj_iff ..).trans (and_congr tuple
        ((Formula.satisfies_conj_iff ..).trans (and_congr (cl_upper_height_sat_l K ρ ..)
          (Formula.satisfies_mem_iff ..)))))
  exact exists_congr fun D => and_congr_right fun d =>
    exists_congr fun J => and_congr_right fun j =>
    exists_congr fun a => and_congr_right fun b =>
    exists_congr fun δ => and_congr_right fun k => read D J a δ d j b k

private noncomputable def co_name_step_ord_slots_l : Fin 7 → Fin 9 := fun j => [1,2,3,4,0,5,8].get j
private noncomputable def co_name_step_yes_slots_l : Fin 7 → Fin 9 := fun j => [1,2,3,4,0,6,7].get j
private noncomputable def co_name_step_no_slots_l : Fin 7 → Fin 9 := fun j => [1,2,3,4,0,6,2].get j
private noncomputable def co_name_step_high_slots_l : Fin 3 → Fin 9 := fun j => [1,6,0].get j

private noncomputable def co_name_step_body_l : Kh_form_m 9 :=
  .conj (.neg (.equal 0 5))
    (.conj (co_decision_rename_m co_name_stage_form_l co_name_step_ord_slots_l)
      (.conj (.neg (.conj (.neg (co_decision_rename_m co_name_stage_form_l co_name_step_yes_slots_l))
        (.neg (co_decision_rename_m co_name_stage_form_l co_name_step_no_slots_l))))
        (co_decision_rename_m co_name_height_form_l co_name_step_high_slots_l)))

private noncomputable def co_name_step_form_l : Kh_form_m 8 := .existsE co_name_step_body_l

include Z in
private theorem co_name_step_sat_l {P : M.Domain → Prop} (tr : ∀ x, P x → ∀ y, M.mem y x → P y)
    (A ω z f g p α o i : M.Domain)
    (w : P ω) (zz : P z) (ff : P f) (gg : P g) (pp : P p) (hα : P α) (oo : P o) (ii : P i) :
    Kh_truth_d A P co_name_step_form_l (fun j : Fin 8 => [ω,z,f,g,p,α,o,i].get j) ↔
      ∃ q, P q ∧ q ≠ p ∧ Co_name_stage_bit_d P A ω z f g q p i ∧
        (Co_name_stage_bit_d P A ω z f g q α o ∨ Co_name_stage_bit_d P A ω z f g q α z) ∧
        ∃ D, P D ∧ ∃ J, P J ∧ ∃ a, P a ∧ ∃ δ, P δ ∧
          Rt_tuple_d (fun j : Fin 3 => [D,J,a].get j) q ∧ Cl_upper_height_d D ω δ ∧ M.mem α δ := by
  have bit q b t (hq : P q) (hb : P b) (ht : P t) :
      Kh_truth_d A P co_name_stage_form_l (fun j => [ω,z,f,g,q,b,t].get j) ↔
        Co_name_stage_bit_d P A ω z f g q b t :=
    co_name_stage_bit_truth_l Z.1 tr A ω z f g q b t
      (Fin.cases w (Fin.cases zz (Fin.cases ff (Fin.cases gg
        (Fin.cases hq (Fin.cases hb (Fin.cases ht (fun j => j.elim0))))))))
  have disj (P Q : Prop) : ¬ (¬ P ∧ ¬ Q) ↔ P ∨ Q :=
    ⟨fun h => (Classical.em P).elim Or.inl (fun np => .inr (Classical.byContradiction fun nq => h ⟨np,nq⟩)),
      fun h ⟨np,nq⟩ => h.elim np nq⟩
  change (∃ q, P q ∧ Kh_truth_d A P co_name_step_body_l (Fin.cases q (fun j => [ω,z,f,g,p,α,o,i].get j))) ↔ _
  apply exists_congr
  intro q
  apply and_congr_right
  intro hq
  let v : Fin 9 → M.Domain := Fin.cases q (fun j => [ω,z,f,g,p,α,o,i].get j)
  have matchBit {b t : M.Domain} (s : Fin 7 → Fin 9) (hb : P b) (ht : P t)
      (eq : (fun j => v (s j)) = (fun j : Fin 7 => [ω,z,f,g,q,b,t].get j)) :
      Kh_truth_d A P (co_decision_rename_m co_name_stage_form_l s) v ↔ Co_name_stage_bit_d P A ω z f g q b t := by
    have h := co_decision_rename_sat_l A P co_name_stage_form_l s v
    rw [eq] at h
    exact h.trans (bit q b t hq hb ht)
  have slots {s : Fin 7 → Fin 9} {b t : M.Domain}
      (h₀ : v (s 0) = ω) (h₁ : v (s 1) = z) (h₂ : v (s 2) = f) (h₃ : v (s 3) = g)
      (h₄ : v (s 4) = q) (h₅ : v (s 5) = b) (h₆ : v (s 6) = t) :
      (fun j => v (s j)) = (fun j : Fin 7 => [ω,z,f,g,q,b,t].get j) :=
    funext (Fin.cases h₀ (Fin.cases h₁ (Fin.cases h₂ (Fin.cases h₃
      (Fin.cases h₄ (Fin.cases h₅ (Fin.cases h₆ (fun j => j.elim0))))))))
  have ord := matchBit co_name_step_ord_slots_l pp ii (slots rfl rfl rfl rfl rfl rfl rfl)
  have yes := matchBit co_name_step_yes_slots_l hα oo (slots rfl rfl rfl rfl rfl rfl rfl)
  have no := matchBit co_name_step_no_slots_l hα zz (slots rfl rfl rfl rfl rfl rfl rfl)
  have height := co_decision_rename_sat_l A P co_name_height_form_l co_name_step_high_slots_l v
  have eq : (fun j => v (co_name_step_high_slots_l j)) = (fun j : Fin 3 => [ω,α,q].get j) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))))
  rw [eq] at height
  change (q ≠ p ∧ _) ↔ _
  exact and_congr_right fun _ => and_congr ord (and_congr
    ((not_congr (and_congr (not_congr yes) (not_congr no))).trans (disj ..))
    (height.trans (co_name_height_sat_l Z A ω α q tr w hα hq)))

/-- 同一 C3 证书把已有真实后继的条件、决定和高度同时反射到行内。 -/
theorem co_name_stage_step_l {ω Ω X H A A' B z o i f g V W R p α q : M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal Ω) (wΩ : M.mem ω Ω) (hΩ : M.IsHartogsNumber I Ω ω)
    (hH : H_d I Ω H) (baire : Baire_d I ω B) (sub : M.MemberSubset A B)
    (zw : M.mem z ω) (ow : M.mem o ω) (iw : M.mem i ω) (index : Kc_index_d I ω f g)
    (codes : ∀ b c, (Rd_entry_d b c V ↔ ∃ r, M.mem r A ∧ Co_name_label_d H ω z f g r b c o) ∧
      (Rd_entry_d b c W ↔ ∃ r, M.mem r A ∧ Co_name_label_d H ω z f g r b c z) ∧
      (Rd_entry_d b c R ↔ ∃ r, M.mem r A ∧ Co_name_label_d H ω z f g r b c i))
    (elem : ∀ n (φ : Kh_form_m n) (v : Fin n → M.Domain), (∀ j, Kh_counted_in_d X ω (v j)) →
      (Kh_truth_d A' (Kh_counted_in_d X ω) φ v ↔ Kh_truth_d A (Hmem_d I Ω) φ v))
    (pp : Kh_counted_in_d X ω p) (hα : Kh_counted_in_d X ω α)
    (C : Co_pmax_condition_d Z ω Ω z q) (qH : M.mem q H) (ne : q ≠ p)
    (qp : Rd_entry_d q p R) (dec : Rd_entry_d q α V ∨ Rd_entry_d q α W) (high : M.mem α C.k.val)
    (carrier : ∀ r, Rd_entry_d r p R → Nonempty (Co_pmax_condition_d Z ω Ω z r)) :
    ∃ r, Kh_counted_in_d X ω r ∧ r ≠ p ∧ Rd_entry_d r p R ∧
      (Rd_entry_d r α V ∨ Rd_entry_d r α W) ∧ ∃ D : Co_pmax_condition_d Z ω Ω z r, M.mem α D.k.val := by
  obtain_dep ⟨wh,fh,gh⟩ := co_name_stage_index_l Z hw lim wΩ hH index elem
  have tr : M.TransitiveSet H := ZF.h_transitive_l I Z hH
  have trH : ∀ x, Hmem_d I Ω x → ∀ y, M.mem y x → Hmem_d I Ω y :=
    fun x hx y hy => (hH y).mp (tr x ((hH x).mpr hx) y hy)
  have hc {x : M.Domain} (h : Kh_counted_in_d X ω x) : Hmem_d I Ω x := by
    obtain_dep ⟨T,_,a,_,cover⟩ := h
    exact (kc_cover_hmem_l Z hΩ wΩ).mp ⟨T,a,cover⟩
  have label {b c t : M.Domain} (h : ∃ r, M.mem r A ∧ Co_name_label_d H ω z f g r b c t) :
      Co_name_stage_bit_d (Hmem_d I Ω) A ω z f g b c t :=
    (co_name_ground_label_l Z hw lim wΩ hH baire sub).mpr h
  have slots := Rt_tuple_d.members_l C.code tr qH
  have D := (hH _).mp (slots 0)
  have J := (hH _).mp (slots 1)
  have a := (hH _).mp (slots 2)
  have k := trH _ D _ C.k.property
  let v : Fin 8 → M.Domain := fun j => [ω,z,f,g,p,α,o,i].get j
  have zv := wh.transitive_l zw
  have ov := wh.transitive_l ow
  have iv := wh.transitive_l iw
  have own : ∀ j, Kh_counted_in_d X ω (v j) :=
    Fin.cases wh (Fin.cases zv (Fin.cases fh (Fin.cases gh
      (Fin.cases pp (Fin.cases hα (Fin.cases ov (Fin.cases iv (fun j => j.elim0))))))))
  have sat := (co_name_step_sat_l Z trH A ω z f g p α o i (hc wh) (hc zv) (hc fh) (hc gh)
    (hc pp) (hc hα) (hc ov) (hc iv)).mpr
      ⟨q,(hH q).mp qH,ne,label ((codes q p).2.2.mp qp),
        dec.imp (fun h => label ((codes q α).1.mp h)) (fun h => label ((codes q α).2.1.mp h)),
        C.D,D,C.J.val,J,C.a.val,a,C.k.val,k,C.code,cl_condition_height_l Z C,high⟩
  obtain_dep ⟨r,rh,nr,rp,rd,D₀,_,J₀,_,a₀,_,δ,_,code,height,above⟩ :=
    (co_name_step_sat_l Z (fun _ h _ m => h.transitive_l m) A' ω z f g p α o i wh zv fh gh pp hα ov iv).mp
      ((elem 8 co_name_step_form_l v own).mpr sat)
  have read := co_name_stage_label_l Z hw lim wΩ hΩ hH baire sub zw index elem
  have rp' := (codes r p).2.2.mpr ((read r p i rh pp iw).mp rp)
  obtain ⟨P⟩ := carrier r rp'
  have same : D₀ = P.D := congrFun (rt_tuple_inj_l code P.code) 0
  have δk := cl_upper_height_unique_l Z (same ▸ height) (cl_condition_height_l Z P)
  exact_pack ⟨r,rh,nr,rp',rd.imp (fun b => (codes r α).1.mpr ((read r α o rh hα ow).mp b))
    (fun b => (codes r α).2.1.mpr ((read r α z rh hα zw).mp b)),P,δk ▸ above⟩

end YesMetaZFC.SetTheory.Pmax
