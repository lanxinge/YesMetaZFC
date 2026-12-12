import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportEvaluation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSubstitution

/-! # 有限序数名字的联合取值

把每个名字和剩余名字的支持两两合并。原层以同一组有界核验逐行恢复名字及其
规范值，再用这些值解释原查询的实参。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

private theorem pr_na_pack_unique_l (Z : M.Models ZF) {ω : M.Domain} (hw : M.IsOmega ω) {n}
    {P Q U V : Fin n → M.Domain} {S T : Fin (n+1) → M.Domain}
    (p : ∀ i, Ra_np_d (U i) (P i) (S i.succ) (S i.castSucc))
    (q : ∀ i, Ra_np_d (V i) (Q i) (T i.succ) (T i.castSucc)) (e : S 0 = T 0) : P = Q := by
  have row (i : Fin n) (h : S i.castSucc = T i.castSucc) : P i = Q i ∧ S i.succ = T i.succ :=
    (show Ra_np_d (U i) (P i) (S i.succ) (T i.castSucc) from h ▸ p i).unique_l Z hw (q i)
  have same : ∀ j : Fin (n+1), S j = T j := Fin.induction e (fun i hi => (row i hi).2)
  exact funext fun i => (row i (same i.castSucc)).1

-- 每行依次放取值的十二个证书、取值结果、名字支持和配对界；随后放支持的各个尾部。
private abbrev pr_na_arity_l (n : Nat) := 15*n+(n+1)

private def pr_na_slot_l {n} (i : Fin n) (j : Fin 15) : Fin (pr_na_arity_l n) :=
  ⟨15*i.val+j.val,by unfold pr_na_arity_l; omega⟩

private def pr_na_tail_l {n} (i : Fin (n+1)) : Fin (pr_na_arity_l n) :=
  ⟨15*n+i.val,by unfold pr_na_arity_l; omega⟩

private def pr_na_row_t {n} (i : Fin n) (j : Fin 15) : Term (pr_na_arity_l n+3) :=
  .bound ((pr_na_slot_l i j).castAdd 3)

private def pr_na_tail_t {n} (i : Fin (n+1)) : Term (pr_na_arity_l n+3) :=
  .bound ((pr_na_tail_l i).castAdd 3)

private def pr_na_arg_t (n : Nat) (i : Fin 3) : Term (pr_na_arity_l n+3) := .bound (Fin.natAdd _ i)

private noncomputable def pr_na_guard_m (n : Nat) : Formula 1 (pr_na_arity_l n+3) :=
  .conj (pr_base_m (Formula.extensionalEq (pr_na_tail_t 0) (pr_na_arg_t n 1)))
    (rb_conj_m (fun i : Fin n => .conj
      (pr_base_m (ra_np_m (pr_na_row_t i 14) (pr_na_row_t i 13) (pr_na_tail_t i.succ) (pr_na_tail_t i.castSucc)))
      (pr_nv_eval_m (fun j => pr_na_row_t i ⟨j.val,by omega⟩) (pr_na_row_t i 12) (pr_na_arg_t n 2) (pr_na_row_t i 13))))

private theorem pr_na_guard_delta_l (n : Nat) : Pr_delta_d (pr_na_guard_m n) :=
  .conj (.pure (.atom ..)) (.rb_conj_l (fun _ => .conj (.pure (ra_np_delta_l ..)) (pr_nv_eval_delta_l ..)))

private theorem pr_na_guard_closed_l (n : Nat) : (pr_na_guard_m n).FreeClosed :=
  ⟨pr_base_closed_l _ ((Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩),
    (rb_conj_closed_l _).mpr (fun _ => ⟨pr_base_closed_l _ (ra_np_m_freeClosed _ _ _ _ rfl rfl rfl rfl),
      pr_nv_eval_closed_l _ _ _ _ (fun _ => rfl) rfl rfl rfl⟩)⟩

private def pr_na_env_l {N : Structure.{u}} {n} (ρ : Env N 3) (a : Fin (pr_na_arity_l n) → N.Domain) :
    Env N (pr_na_arity_l n+3) := ⟨Fin.addCases a ρ.bound,ρ.free⟩

private def pr_na_row_data_l {D : Type u} {n} (a : Fin n → Fin 15 → D) (b : Fin (n+1) → D) :
    Fin (pr_na_arity_l n) → D := Fin.addCases (fun i : Fin (15*n) => a ⟨i.val/15,by omega⟩ ⟨i.val%15,by omega⟩) b

private theorem pr_na_row_data_row_l {D : Type u} {n} (a : Fin n → Fin 15 → D) (b : Fin (n+1) → D)
    (i : Fin n) (j : Fin 15) : pr_na_row_data_l a b (pr_na_slot_l i j) = a i j := by
  have eq : pr_na_slot_l i j = (⟨15*i.val+j.val,by omega⟩ : Fin (15*n)).castAdd (n+1) := rfl
  rw [eq,pr_na_row_data_l,Fin.addCases_left]
  congr 1 <;> apply Fin.ext <;> dsimp <;> omega

private theorem pr_na_row_data_tail_l {D : Type u} {n} (a : Fin n → Fin 15 → D) (b : Fin (n+1) → D)
    (i : Fin (n+1)) : pr_na_row_data_l a b (pr_na_tail_l i) = b i := by
  change Fin.addCases _ b (Fin.natAdd (15*n) i) = b i
  exact Fin.addCases_right ..

private theorem pr_na_eval_row_l {N : Structure.{u}} {n} (ρ : Env N 3) (a : Fin (pr_na_arity_l n) → N.Domain)
    (i : Fin n) (j : Fin 15) : (pr_na_row_t i j).eval (pr_na_env_l ρ a) = a (pr_na_slot_l i j) := by
  change Fin.addCases (motive := fun _ => N.Domain) a ρ.bound ((pr_na_slot_l i j).castAdd 3) = _
  exact Fin.addCases_left ..

private theorem pr_na_eval_tail_l {N : Structure.{u}} {n} (ρ : Env N 3) (a : Fin (pr_na_arity_l n) → N.Domain)
    (i : Fin (n+1)) : (pr_na_tail_t i).eval (pr_na_env_l ρ a) = a (pr_na_tail_l i) := by
  change Fin.addCases (motive := fun _ => N.Domain) a ρ.bound ((pr_na_tail_l i).castAdd 3) = _
  exact Fin.addCases_left ..

private theorem pr_na_eval_arg_l {N : Structure.{u}} {n} (ρ : Env N 3) (a : Fin (pr_na_arity_l n) → N.Domain)
    (i : Fin 3) : (pr_na_arg_t n i).eval (pr_na_env_l ρ a) = ρ.bound i := by
  change Fin.addCases (motive := fun _ => N.Domain) a ρ.bound (Fin.natAdd _ i) = _
  exact Fin.addCases_right ..

set_option backward.isDefEq.respectTransparency false in
/-- 将任意 Σ₁ 查询编译为三个参数的查询，实参由同一份序数支持恢复。 -/
theorem pr_na_query_l (Z : M.Models ZF) {ω A α c C R γ L : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) {n} {φ : Formula 1 (n+1)}
    (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed) :
    let k := ZF.modelsKP Z
    let N := smdl_structure_l (kp_pair_l k) (R := R) hs.1.2.1
    ∃ ψ : Formula 1 3, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ (p : N.Domain) (P U x : Fin n → N.Domain) (S : Fin (n+1) → N.Domain),
        (∀ i, Ra_np_d (U i).val (P i).val (S i.succ).val (S i.castSucc).val) →
        (∀ i, Ra_nv_val_d k A C L p.val (P i).val (x i).val) → ∀ z : N.Domain,
        Formula.satisfies (⟨fun j => [z,S 0,p].get j,fun _ => p⟩ : Env N 3) ψ ↔
          Formula.satisfies ((⟨x,fun _ => p⟩ : Env N n).push z) φ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hC
  let t : Fin (n+1) → Term (pr_na_arity_l n+3) := Fin.cases (pr_na_arg_t n 0) (fun i => pr_na_row_t i 12)
  obtain_dep ⟨θ,hθ,cθ,run⟩ := pr_s1_guard_l (pr_na_guard_delta_l n) (pr_na_guard_closed_l n) (hφ.bind_l t)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed t (Fin.cases rfl fun _ => rfl) φ).mpr cφ)
  let r : Fin (pr_na_arity_l n+3) → Fin (3+pr_na_arity_l n) := fun i => ⟨i.val,by omega⟩
  refine ⟨rb_exists_m θ,(hθ.bind_l (fun i => .bound (r i))).rt_exists_l,(rb_exists_closed_l θ).mpr cθ,?_⟩
  intro p P U x S pack val z
  let ρ : Env N 3 := ⟨fun j => [z,S 0,p].get j,fun _ => p⟩
  change Formula.satisfies ρ (rb_exists_m θ) ↔ _
  rw [rb_exists_sat_l]
  have guard (a : Fin (pr_na_arity_l n) → N.Domain) : Formula.satisfies (pr_na_env_l ρ a) (pr_na_guard_m n) ↔
      (a (pr_na_tail_l 0)).val = (S 0).val ∧
      ∀ i, Ra_np_d (a (pr_na_slot_l i 14)).val (a (pr_na_slot_l i 13)).val
        (a (pr_na_tail_l i.succ)).val (a (pr_na_tail_l i.castSucc)).val ∧
        Formula.satisfies (pr_na_env_l ρ a) (pr_nv_eval_m (fun j => pr_na_row_t i ⟨j.val,by omega⟩)
          (pr_na_row_t i 12) (pr_na_arg_t n 2) (pr_na_row_t i 13)) := by
    have de : Formula.IsDelta0 (Formula.extensionalEq (pr_na_tail_t (0 : Fin (n+1))) (pr_na_arg_t n 1)) := .atom ..
    rw [pr_na_guard_m,Formula.satisfies_conj_iff, pr_base_sat_l I k hs tr _ _ de,Formula.satisfies_extensionalEq_iff_eq Z.1,
      pr_eval_l,pr_eval_l,pr_na_eval_tail_l,pr_na_eval_arg_l,rb_conj_sat_l]
    refine and_congr_right fun _ => forall_congr' fun i => ?_
    rw [Formula.satisfies_conj_iff, pr_base_sat_l I k hs tr _ _ (ra_np_delta_l ..),ra_np_sat_l k]
    simp only [pr_eval_l,pr_na_eval_row_l,pr_na_eval_tail_l]
  have read (a : Fin (pr_na_arity_l n) → N.Domain) : Formula.satisfies (pr_na_env_l ρ a) (φ.bind t) ↔
      Formula.satisfies ((⟨fun i => a (pr_na_slot_l i 12),fun _ => p⟩ : Env N n).push z) φ := by
    rw [Formula.satisfies_bind]
    apply Formula.closed_env_l φ cφ
    apply funext
    exact Fin.cases (pr_na_eval_arg_l ρ a 0) (fun i => pr_na_eval_row_l ρ a i 12)
  let η (y Q : N.Domain) : Env N 3 := ⟨fun i => [y,p,Q].get i,fun _ => p⟩
  let eval (y Q : N.Domain) (w : Fin 12 → N.Domain) := Formula.satisfies (rt_push_d (η y Q) 12 w)
    (pr_nv_eval_m (fun j => .bound ⟨j.val,by omega⟩) (.bound 12) (.bound 13) (.bound 14))
  have cert (y Q : N.Domain) : (∃ w, eval y Q w) ↔ Ra_nv_val_d k A C L p.val Q.val y.val :=
    pr_nv_eval_read_l Z oa hC og hL hs (η y Q) (.bound 0) (.bound 1) (.bound 2)
  have row (a : Fin (pr_na_arity_l n) → N.Domain) (i : Fin n) := pr_nv_eval_congr_l k hs tr
    (pr_na_env_l ρ a) (rt_push_d (η (a (pr_na_slot_l i 12)) (a (pr_na_slot_l i 13))) 12 (fun j => a (pr_na_slot_l i ⟨j.val,by omega⟩)))
    (v := fun j => pr_na_row_t i ⟨j.val,by omega⟩) (w := fun j => .bound ⟨j.val,by omega⟩)
    (x := pr_na_row_t i 12) (p := pr_na_arg_t n 2) (P := pr_na_row_t i 13)
    (y := .bound 12) (q := .bound 13) (Q := .bound 14)
    (fun j => (pr_na_eval_row_l ρ a i _).trans (rt_push_new_l (η (a (pr_na_slot_l i 12)) (a (pr_na_slot_l i 13)))
      (fun j : Fin 12 => a (pr_na_slot_l i ⟨j.val,by omega⟩)) j).symm)
    ((pr_na_eval_row_l ρ a i 12).trans (by rfl))
    ((pr_na_eval_arg_l ρ a 2).trans (by rfl))
    ((pr_na_eval_row_l ρ a i 13).trans (by rfl))
  have wo := (ra_order_coherence_l (ZF.models_kpi_l Z) og hL).2.1
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨ha,hv⟩ := (run (pr_na_env_l ρ a)).mp h
    obtain ⟨start,rows⟩ := (guard a).mp ha
    have names := pr_na_pack_unique_l Z hw (S := fun i => (a (pr_na_tail_l i)).val) (T := fun i => (S i).val)
      (P := fun i => (a (pr_na_slot_l i 13)).val) (Q := fun i => (P i).val) (fun i => (rows i).1) pack start
    have values : (fun i => a (pr_na_slot_l i 12)) = x := by
      funext i
      apply Subtype.ext
      have ok := (cert ..).mp ⟨_,(row a i).mp (rows i).2⟩
      have e := congrFun names i
      exact (e ▸ ok : Ra_nv_val_d k A C L p.val (P i).val _).unique_l Z hw wo (val i)
    exact values ▸ (read a).mp hv
  · intro h
    classical
    let w i := Classical.choose ((cert (x i) (P i)).mpr (val i))
    let data (i : Fin n) : Fin 15 → N.Domain := fun l =>
      Fin.addCases (motive := fun _ => N.Domain) (w i) (fun j : Fin 3 => [x i,P i,U i].get j) l
    let a := pr_na_row_data_l data S
    have s i j : a (pr_na_slot_l i j) = data i j := pr_na_row_data_row_l data S i j
    have b i : a (pr_na_tail_l i) = S i := pr_na_row_data_tail_l data S i
    refine ⟨a,(run (pr_na_env_l ρ a)).mpr ⟨(guard a).mpr ⟨congrArg Subtype.val (b 0),fun i => ?_⟩,(read a).mpr ?_⟩⟩
    · refine ⟨?_,(row a i).mpr ?_⟩
      · rw [s i 14,s i 13,b,b]
        exact pack i
      · have e : (fun j : Fin 12 => a (pr_na_slot_l i ⟨j.val,by omega⟩)) = w i := by
          exact funext fun j => (s i (j.castAdd 3)).trans (Fin.addCases_left ..)
        change eval (a (pr_na_slot_l i 12)) (a (pr_na_slot_l i 13)) _
        rw [e,s i 12,s i 13]
        exact Classical.choose_spec ((cert (x i) (P i)).mpr (val i))
    · have e : (fun i => a (pr_na_slot_l i 12)) = x := funext fun i => s i 12
      exact e.symm ▸ h

private theorem pr_na_pack_l (Z : M.Models ZF)
    {ω A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ B Q d S j : M.Domain}
    (hw : M.IsOmega ω) (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (low₀ : M.MemberSubset ρ₀ B₀) (tr : M.TransitiveSet B)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀) (s : Spred_d (kp_pair_l (ZF.modelsKP Z)) d B Q S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 s.1)
    {n} {P P' : Fin n → M.Domain}
    (pp : ∀ i, Rd_entry_d (P i) (P' i) j) (pf : ∀ i, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω (P i))
    (pr : ∀ i, M.MemberSubset (P i) ρ₀) :
    ∃ (U' : Fin n → M.Domain) (T T' : Fin (n+1) → M.Domain),
      (∀ i, M.mem (U' i) B ∧ Ra_np_d (U' i) (P' i) (T' i.succ) (T' i.castSucc)) ∧
      (∀ i, Finite_d (kp_pair_l (ZF.modelsKP Z)) ω (T i) ∧ M.MemberSubset (T i) ρ₀ ∧ Rd_entry_d (T i) (T' i) j) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr₀ := ja_value_trans_l (ZF.models_kpi_l Z) h₀
  have ωρ₀ := ra_limit_omega_l Z hw lim₀
  have nat₀ x (hx : M.mem x ω) := low₀ x (ωρ₀ x hx)
  induction n with
  | zero =>
    obtain_dep ⟨e,empty,ew⟩ := hw.1.1
    exact ⟨Fin.elim0,fun _ => e,fun _ => e,fun i => i.elim0,
      fun _ => ⟨ZF.finite_empty_l I Z hw empty,fun x hx => (empty x hx).elim,f.nat_fixed_l Z hw s₀ s tr₀ tr nat₀ e ew⟩⟩
  | succ n ih =>
    obtain_dep ⟨U',T,T',packs,tails⟩ := ih (fun i => pp i.succ) (fun i => pf i.succ) (fun i => pr i.succ)
    obtain ⟨tf,ts,tt⟩ := tails 0
    obtain_dep ⟨W,J,wB,jB,jf,jr,pack⟩ := ja_np_exists_l Z hw ob₀ h₀ lim₀ nat₀ low₀
      (f.inject.1.input_mem_of_pairMember (pp 0)) (f.inject.1.input_mem_of_pairMember tt) (pf 0) tf (pr 0) ts
    obtain_dep ⟨W',w'B,ww⟩ := f.inject.1.2.2 W wB
    obtain_dep ⟨J',_,jj⟩ := f.inject.1.2.2 J jB
    have pack' := (Ra_np_d.image_l k s₀ s f tr₀ tr ww (pp 0) tt jj).mp pack
    exact ⟨Fin.cases W' U',Fin.cases J T,Fin.cases J' T',Fin.cases ⟨w'B,pack'⟩ (fun i => packs i),
      Fin.cases ⟨jf,jr,jj⟩ (fun i => tails i)⟩

/-- 所有实参都有源归约的名字时，为原查询的规范见证也构造一个源名字。 -/
theorem Ra_r1_d.pullback_family_l (Z : M.Models ZF)
    {ω A α c C R L γ ρ p β B Q d S A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ j : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R) (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S) (pc : M.mem p C)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    {n} {φ : Formula 1 (n+1)} (hφ : Pr_sigma1_d φ) (cφ : φ.FreeClosed)
    (η : Env (smdl_structure_l (kp_pair_l (ZF.modelsKP Z)) (R := R) hs.1.2.1) n)
    (names : ∀ i, ∃ P P', Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P ρ₀ ∧ Rd_entry_d P P' j ∧
      Ra_nv_val_d (ZF.modelsKP Z) A C L p P' (η.bound i).val)
    (ex : ∃ z, Formula.satisfies (η.push z) φ) :
    ∃ (P P' : M.Domain) (z : {y // M.mem y C}), Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P ρ₀ ∧
      Rd_entry_d P P' j ∧ Ra_nv_val_d (ZF.modelsKP Z) A C L p P' z.val ∧ Formula.satisfies (η.push z) φ := by
  classical
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let N := smdl_structure_l I (R := R) hs.1.2.1
  let P i := Classical.choose (names i)
  let P' i := Classical.choose (Classical.choose_spec (names i))
  have ps i : Finite_d I ω (P i) ∧ M.MemberSubset (P i) ρ₀ ∧ Rd_entry_d (P i) (P' i) j ∧
      Ra_nv_val_d k A C L p (P' i) (η.bound i).val := Classical.choose_spec (Classical.choose_spec (names i))
  have low₀ x (hx : M.mem x ρ₀) := ((ht₀ x).mp hx).1
  obtain_dep ⟨U',T,T',pack,tails⟩ := pr_na_pack_l Z hw ob₀ h₀ lim₀ low₀ (ja_value_trans_l (ZF.models_kpi_l Z) h.level)
    s₀ h.model f (fun i => (ps i).2.2.1) (fun i => (ps i).1) (fun i => (ps i).2.1)
  let Pu (i : Fin n) : N.Domain := ⟨P' i,h.initial _ (f.inject.1.output_mem_of_pairMember (ps i).2.2.1)⟩
  let Uu (i : Fin n) : N.Domain := ⟨U' i,h.initial _ (pack i).1⟩
  let Tu (i : Fin (n+1)) : N.Domain := ⟨T' i,h.initial _ (f.inject.1.output_mem_of_pairMember (tails i).2.2)⟩
  obtain_dep ⟨ψ,hψ,cψ,read⟩ := pr_na_query_l Z hw oa hC og hL hs hφ cφ
  have test (z : N.Domain) : Formula.satisfies (⟨fun i => [z,Tu 0,⟨p,pc⟩].get i,fun _ => ⟨p,pc⟩⟩ : Env N 3) ψ ↔
      Formula.satisfies (η.push z) φ :=
    (read ⟨p,pc⟩ Pu Uu η.bound Tu (fun i => (pack i).2) (fun i => (ps i).2.2.2) z).trans (Formula.closed_env_l φ cφ rfl)
  obtain_dep ⟨P,P',z,pf,pr,pp,val,sat⟩ := h.pullback_witness_l Z hw oa hC hs og hL pc ob₀ h₀ ht₀ lim₀ s₀ f
    (tails 0).2.2 (tails 0).1 (tails 0).2.1 hψ cψ (ex.imp fun z hz => (test z).mpr hz)
  exact ⟨P,P',z,pf,pr,pp,val,(test z).mp sat⟩

end YesMetaZFC.SetTheory.InnerModel
