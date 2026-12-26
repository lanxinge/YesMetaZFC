import YesMetaZFC.SetTheory.InnerModel.Relative.BasisCertificate
open scoped YesMetaZFC.Tactic.Slim

/-! # 最小实数集的两条存在查询 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

include hZF in
/-- 一个存在块下的有界矩阵等价于在某个传递集合中成立。 -/
theoremₛ st_block_delta_l {n d} (φ : Formula 1 (n+d)) (hc : φ.FreeClosed) (hd : φ.IsDelta0)
    (z : Fin d → M.Domain) (a : M.Domain) (hn : 0 < n+d) :
    (∃ Q, M.TransitiveSet Q ∧ St_d Q (rb_exists_m (n := n) φ) z) ↔
    ∃ v : Fin n → M.Domain, Formula.satisfies
      (⟨Fin.addCases (m := n) (n := d) (motive := fun _ => M.Domain) v z,fun _ => a⟩ : Env M (n+d)) φ := by
  constructor
  · rintro ⟨Q,tq,sat⟩
    obtain ⟨v,block⟩ := (st_exists_block_l (n := n) φ z).mp sat
    let ρ : Env M (n+d) := ⟨Fin.addCases (m := n) (n := d) (motive := fun _ => M.Domain) v z,fun _ => a⟩
    have inside i : M.mem (ρ.bound i) Q := by
      obtain ⟨_,η,h,_⟩ := block
      exact (congrArg (fun y => M.mem y Q) (h i)).mp (η.bound i).property
    exact ⟨v,(st_delta_l tq ⟨_,inside ⟨0,hn⟩⟩ _ hc hd ρ inside).mp block⟩
  · rintro ⟨v,h⟩
    let ρ : Env M (n+d) := ⟨Fin.addCases (m := n) (n := d) (motive := fun _ => M.Domain) v z,fun _ => a⟩
    obtain ⟨U,cover⟩ := kp_finite_cover_l (ZF.modelsKP hZF) (List.ofFn ρ.bound)
    obtain ⟨Q,tc⟩ := ZF.tc_exists_l I hZF U
    have inside i := tc.1 U tc.2.1 (ρ.bound i) (cover _ (List.mem_ofFn.mpr ⟨i,rfl⟩)).2
    exact ⟨Q,tc.1,(st_exists_block_l (n := n) φ z).mpr
      ⟨v,(st_delta_l tc.1 ⟨U,tc.2.1⟩ _ hc hd ρ inside).mpr h⟩⟩

variable (hKP : M.Models KP) (θ : Formula 1 3) (p : Bool) (hc : θ.FreeClosed) in
set_predicate Bg_matrix_d / bg_matrix_m (ω S t γ q D H W Y X A B a x) bound in M
    using hKP, hKP.1, θ, hc satisfies bg_matrix_read_l :=
  ⟪omega0_sat_l(ω) ∧ Rf_lar_seed0_d(ω,A,B,S) ∧ Bg_check_d(A,B,S,a,t,γ,q,D,H,W,Y,X) ∧
    (if p then x ∈ X else x ∉ X)⟫

theoremₛ bg_matrix_delta_l (θ : Formula 1 3) (p : Bool) : (bg_matrix_m θ p).IsDelta0 := by
  refine .conj (omega0_delta_l ..) (.conj (rf_lar_seed0_delta_l ..) (.conj (bg_check_delta_l ..) ?_))
  cases p
  · exact .neg (.mem ..)
  · exact .mem ..

noncomputable def bg_signed_m (θ : Formula 1 3) (p : Bool) : Formula 1 4 :=
  rb_exists_m (n := 10) (bg_matrix_m θ p)

@[simp] theoremₛ bg_signed_closed_l {θ : Formula 1 3} (hc : θ.FreeClosed) (p : Bool) :
    (bg_signed_m θ p).FreeClosed :=
  (rb_exists_closed_l _).mpr (bg_matrix_m_freeClosed θ p hc)

/-- 当实数域完整时，任一传递见证给出的结果都与唯一的被选中集合一致。 -/
theoremₛ bg_signed_iff_l {θ : Formula 1 3} (hc : θ.FreeClosed) {ω A B S}
    (seed : Lar_seed_d hZF ω A B S) (sub : M.MemberSubset A B) (a x : M.Domain) (p : Bool) :
    (∃ Q, M.TransitiveSet Q ∧ St_d Q (bg_signed_m θ p) (Fin.cases A (Fin.cases B (Fin.cases a (fun _ => x))))) ↔
    ∃ X, Bg_select_d θ A B S a X ∧ Jp_sign_d p x X := by
  let z : Fin 4 → M.Domain := Fin.cases A (Fin.cases B (Fin.cases a (fun _ => x)))
  let ρ (v : Fin 10 → M.Domain) : Env M 14 :=
    ⟨Fin.addCases (m := 10) (n := 4) (motive := fun _ => M.Domain) v z,fun _ => a⟩
  have shape (T : M.Domain) := rf_lar_seed0_iff_l (S := T) (ZF.modelsKP hZF) (seed.1.1.transitive (ZF.modelsKP hZF))
    (fun r hr => fn0_of_function_l (ZF.modelsKP hZF) ((seed.1.2 r).mp hr)) (lar_baire_ne_l hZF seed.1) sub
  refine (st_block_delta_l hZF (n := 10) _ (bg_matrix_m_freeClosed θ p hc)
    (bg_matrix_delta_l θ p) z a (by decide)).trans ?_
  constructor
  · rintro ⟨v,sat⟩
    have data := (bg_matrix_read_l (ZF.modelsKP hZF) θ p hc (ρ v)).mp sat
    change Bg_matrix_d θ p (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) (v 9) A B a x at data
    obtain ⟨w,s,check,sign⟩ := data
    have ew := (omega0_iff_l (ZF.models_kpi_l hZF) seed.1.1).mp w
    rw [ew] at s
    have es := lar_tc_unique_l hZF.1 ((shape _).mp s) seed.2
    exact ⟨v 9,es ▸ check.sound_l hZF,sign⟩
  · rintro ⟨X,selected,sign⟩
    obtain ⟨t,γ,q,D,H,W,Y,check⟩ := selected.check_l hZF
    let v : Fin 10 → M.Domain := [ω,S,t,γ,q,D,H,W,Y,X].get
    refine ⟨v,(bg_matrix_read_l (ZF.modelsKP hZF) θ p hc (ρ v)).mpr ?_⟩
    exact ⟨(omega0_iff_l (ZF.models_kpi_l hZF) seed.1.1).mpr rfl,(shape S).mpr seed.2,check,sign⟩

end YesMetaZFC.SetTheory.InnerModel.Relative

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "K" => ZF.models_kpi_l hZF

/-- 外部的传递见证恰是并类自身的传递见证。无需并类与背景初等。 -/
theoremₛ dr_lar_inner_l {A B S} (seed : Lar_tc_d A B S) (sub : M.MemberSubset A B)
    (u b : (la_model_l S K).Domain) (hu : u.val = A) (hb : b.val = B)
    {n} {φ : Formula 1 (n+2)} (hc : φ.FreeClosed)
    (x : Fin n → (la_model_l S K).Domain) (hx : ∀ i, M.mem (x i).val B) :
    Dr_lar_truth_d A B φ (fun i => (x i).val) ↔
    ∃ Q, (la_model_l S K).TransitiveSet Q ∧ St_d Q φ (Fin.cases u (Fin.cases b x)) := by
  let N := la_model_l S K
  let e : N.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := la_full_l S K seed.1
  have image (Q : N.Domain) : St_d Q φ (Fin.cases u (Fin.cases b x)) ↔
      St_d Q.val φ (Fin.cases A (Fin.cases B (fun i => (x i).val))) := by
    rw [st_image_l e ei ef Q φ hc]
    exact iff_of_eq (congrArg (St_d Q.val φ) (funext (Fin.cases hu (Fin.cases hb (fun i => rfl)))))
  constructor
  · rintro ⟨_,_,S',tc,Q,hq,tq,sat⟩
    have eq := lar_tc_unique_l hZF.1 tc seed
    subst S'
    exact ⟨⟨Q,hq⟩,fun a ha c hh => tq a.val ha c.val hh,(image ⟨Q,hq⟩).mpr sat⟩
  · rintro ⟨Q,tq,sat⟩
    exact ⟨hx,sub,S,seed,Q.val,Q.property,image_transitive_l e ef tq,(image Q).mp sat⟩

/-- 以固定公式和一个实数参数同时定义选中集合的正负成员性。 -/
theoremₛ bg_dual_l {ω A B S} (base : Lar_seed_d hZF ω A B S) (sub : M.MemberSubset A B)
    {θ : Formula 1 3} (hc : θ.FreeClosed) {X R} (hx : La_d S X) (hr : La_d S R)
    (h : Bg_witness_d θ A B X R) :
    ∃ a X' R', M.mem a B ∧ La_d S X' ∧ La_d S R' ∧ Bg_witness_d θ A B X' R' ∧
      ∀ x, M.mem x B → ∀ p, Dr_lar_truth_d A B (bg_signed_m θ p) (Fin.cases a (fun _ => x)) ↔
        Jp_sign_d p x X' := by
  let N := la_model_l S K
  have native := la_model_zf_l S hZF base.2.1
  obtain ⟨w,u,b,s,_,hu,hb,_,seed,all⟩ := lar_native_l hZF base
  have inside (Y Q : N.Domain) : Bg_witness_d θ u b Y Q ↔ Bg_witness_d θ A B Y.val Q.val := by
    let ρ : Env N 4 := envₛ[u,b,Y,Q]
    have eq := la_model_delta_l S K base.2.1
      (bg_witness_delta_l θ (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ
    rw [bg_witness_sat_l θ hc,bg_witness_sat_l θ hc] at eq
    change Bg_witness_d θ u b Y Q ↔ Bg_witness_d θ u.val b.val Y.val Q.val at eq
    exact hu ▸ hb ▸ eq
  have sub' : N.MemberSubset u b := fun x hx => show M.mem x.val b.val from
    hb.symm ▸ sub x.val (hu ▸ show M.mem x.val u.val from hx)
  obtain ⟨a,Y,Q,ha,chosen,witness⟩ :=
    bg_select_l native seed sub' all hc ((inside ⟨X,hx⟩ ⟨R,hr⟩).mpr h)
  have aa : M.mem a.val B := hb ▸ show M.mem a.val b.val from ha
  refine ⟨a.val,Y.val,Q.val,aa,Y.property,Q.property,(inside Y Q).mp witness,?_⟩
  intro y hy p
  obtain ⟨x,hx,rfl⟩ := (la_full_l S K base.2.1 b y).mp (hb.symm ▸ hy)
  let t : Fin 2 → N.Domain := Fin.cases a (fun _ => x)
  have real : ∀ i, M.mem (t i).val B := Fin.cases aa (fun _ => hy)
  have eq : (fun i => (t i).val) = Fin.cases a.val (fun _ => x.val) := by rowₛ
  rw [← eq,dr_lar_inner_l hZF base.2 sub u b hu hb (bg_signed_closed_l hc p) t real]
  refine (bg_signed_iff_l native hc seed sub' a x p).trans ?_
  have literal : Jp_sign_d p x Y ↔ Jp_sign_d p x.val Y.val := by cases p <;> exact Iff.rfl
  refine ⟨?_,fun h => ⟨Y,chosen,literal.mpr h⟩⟩
  rintro ⟨Z,choose,sign⟩
  exact literal.mp (choose.unique_l native chosen ▸ sign)

end YesMetaZFC.SetTheory.InnerModel.Relative
