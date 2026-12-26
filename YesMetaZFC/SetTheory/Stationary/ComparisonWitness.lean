import YesMetaZFC.SetTheory.Descriptive.Scale.QueryImage
import YesMetaZFC.SetTheory.Stationary.CountableSharpBadShell
import YesMetaZFC.Model.Forcing.Order.NameComplete
open scoped YesMetaZFC.Tactic.Slim

/-! # 比较查询的带符号名字见证

底层图和符号判定都由同一实际传递壳内的力迫关系给出。逐位读回实数
只需要每行有一个接受条件，不需要名字的外部良基性。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

noncomputable defₛ mq_root_m (s : Bool) : Formula 1 4 :=
  let φ := set! (_ ω a x) ⟪⌜mq_query_m⌝ₚ(ω,a,x)⟫
  if s then φ else .neg φ

theoremₛ mq_root_closed_l (s) : (mq_root_m s).FreeClosed := by
  cases s <;> closedₛ [mq_root_m]

theoremₛ mq_root_sat_l (s) (ρ : Env M 4) :
    Formula.satisfies ρ (mq_root_m s) ↔
      if s then Mq_query_d Z (ρ.bound 1) (ρ.bound 2) (ρ.bound 3)
      else ¬ Mq_query_d Z (ρ.bound 1) (ρ.bound 2) (ρ.bound 3) := by
  cases s <;> simp only [mq_root_m,Bool.false_eq_true,ite_false,ite_true,
    Formula.satisfies_neg_iff,mq_query_sat_l Z] <;> rfl

variable (s : Bool) in
private theoremₛ mq_check_sat_l {n} (ρ : Env M n) (X Q T w a b τ p : Term n) :
    Formula.satisfies ρ (qs_check_m (mq_root_m s) X Q T τ w a b τ p) ↔
      Qs_check_d (mq_root_m s) (X.eval ρ) (Q.eval ρ) (T.eval ρ) (τ.eval ρ) (w.eval ρ) (a.eval ρ)
        (b.eval ρ) (τ.eval ρ) (p.eval ρ) := qs_check_sat_l (mq_root_closed_l s) ρ ..

attribute [local simp] mq_root_closed_l

variable (s : Bool) in
set_predicate Mq_claim_d / mq_claim_m (X Q T w a H x) in M :=
  ⟪∃ τ ∈ X, ∃ b ∈ H, ∃ p ∈ H, ∃ r ∈ H,
    nr_base_sat_l(X,Q,T,w,b,τ,p) ∧ mq_check_sat_l[s] (X,Q,T,w,a,b,τ,r) ∧
    ∀ i ∈ w, ∀ y ∈ w, Rd_entry_d(i,y,x) → ∃ d ∈ H, nr_edge_sat_l(X,Q,T,b,τ,i,y,d)⟫

set_predicate Mq_counter_d / mq_counter_m (X Q T w a A) in M using Z, Z.1 :=
  ⟪∃ H x, gset_sat_l(Q,T,Q,X,H) ∧ Fn0_d(w,w,x) ∧
    ((Mq_claim_d[true] (X,Q,T,w,a,H,x) ∧ ¬ Mq_query_d(w,A,x)) ∨
     (Mq_claim_d[false] (X,Q,T,w,a,H,x) ∧ Mq_query_d(w,A,x)))⟫

set_predicate Mq_bad_d / mq_bad_m (ω X P R a A Y) in M using I, Z, Z.1 :=
  ⟪Bh_elem_d(ω,X,Y) ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,ω) ∧
    ∃ B F w Q T b, cr_shell_iso_sat_l(Y,B,F) ∧ Rd_entry_d(ω,w,F) ∧
      Rd_entry_d(P,Q,F) ∧ Rd_entry_d(R,T,F) ∧ Rd_entry_d(a,b,F) ∧ Mq_counter_d(B,Q,T,w,b,A)⟫

variable {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
local_alias "H₀" => smdl_structure_l I (R := R) src.1.2.1

include tr in
theoremₛ mq_claim_l (native : (H₀).Models ZF) (w a Q T b τ σ r : (H₀).Domain)
    (O : Cond_order_d (H₀) Q T Q) {H x} (coded : Gset_d Q.val T.val Q.val X H)
    (hb : M.mem b.val H) (hr : M.mem r.val H) (name : Name_d (H₀) Q σ)
    (named : Fn_value_d native Subtype.val Q T Q w τ (fun p => M.mem p.val H) x)
    (s : Bool) (force : Qs_force_d (mq_root_m s) Q T σ w a τ b r) :
    Mq_claim_d s X Q.val T.val w.val a.val H x := by
  let G : (H₀).Domain → Prop := fun p => M.mem p.val H
  have g := ((src.generic_code_l I Z.1 tr (ZF.modelsKP native) Q T Q H).mp coded).2
  have ni : Function.Injective (Subtype.val : (H₀).Domain → M.Domain) := fun _ _ e => Subtype.ext e
  have digits := named.entry_l native O g ni (b := b) hb
  obtain ⟨j,y,value,ground,fy,_⟩ := named
  obtain ⟨p,t,u,hp,ct,cu,typed⟩ := fn_name_of_value_l native O g (b := b) hb j ground value fy
  obtain rfl := check_unique_l (H₀) native.1 (check_ind_l (H₀) native) b w u t cu ct
  obtain ⟨z,zv⟩ := name_value_l (R := T) (z := Q) (U := G) name
  have ZL := preserves_zf_l O native g
  have raw := (qs_truth_l native O g (mq_root_closed_l s) (ω := w) (a := a) hb j ground zv value).mp
    ⟨r,hr,force⟩
  have sg := (mq_root_sat_l ZL s _).mp raw
  obtain ⟨q,hq,qf⟩ := (qs_truth_l native O g (mq_root_closed_l s) (ω := w) (a := a) (b := b)
    hb j ground value value).mpr ((mq_root_sat_l ZL s _).mpr sg)
  refine ⟨τ.val,τ.property,b.val,hb,p.val,hp,q.val,hq,
    (nr_base_read_l I src tr native.1 Q T w b τ p).mpr ⟨_,ct,typed⟩,
    (qs_check_read_l I src tr native.1 (mq_root_closed_l s) Q T τ w a b τ q).mpr qf,?_⟩
  intro i iw v vw iv
  let i₀ : (H₀).Domain := ⟨i,tr w.val w.property i iw⟩
  let v₀ : (H₀).Domain := ⟨v,tr w.val w.property v vw⟩
  obtain ⟨d,hd,edge⟩ := (digits i₀ v₀).mp iv
  exact ⟨d.val,hd,(nr_edge_read_l I src tr native.1 Q T b τ i₀ v₀ d).mpr edge⟩

end YesMetaZFC.SetTheory.Stationary
