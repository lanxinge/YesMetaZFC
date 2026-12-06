import YesMetaZFC.SetTheory.LargeCardinal.Determinacy.TwinTreeOutward

/-! # 原真实返回秩层排除最小坏代码的一阶形式 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

private def nm_payoff_slot_l (i : Fin 12) : Fin 12 :=
  [3,4,5,6,7,8,9,10,11,2,1,0].get i

/-- 固定原乘积、实数名字和初始段，量化全部最小坏代码及其检查名字。 -/
def nm_payoff_safe_m (φ : Formula 1 4) : Formula 1 9 :=
  .forallE (.forallE (.forallE (.neg ((qs_source_m φ).rename nm_payoff_slot_l))))

theorem nm_payoff_safe_closed_l {φ : Formula 1 4} (hc : φ.FreeClosed) : (nm_payoff_safe_m φ).FreeClosed := by
  simp -implicitDefEqProofs [nm_payoff_safe_m,Definitional.Formula.FreeClosed,qs_source_closed_l hc]

def nm_payoff_env_l (ρ : Env M 9) (q a b : M.Domain) : Env M 12 :=
  (((ρ.push q).push a).push b).reindex nm_payoff_slot_l

theorem nm_payoff_safe_sat_l (hZF : M.Models ZF) {φ : Formula 1 4} (hc : φ.FreeClosed) (ρ : Env M 9) :
    Formula.satisfies ρ (nm_payoff_safe_m φ) ↔ ∀ q a b, ¬ Qs_source_d hZF φ (nm_payoff_env_l ρ q a b) := by
  simp only [nm_payoff_safe_m,Formula.satisfies_forall_iff,Formula.satisfies_neg_iff,Formula.satisfies_rename,nm_payoff_env_l,
    qs_source_sat_l hZF hc]

variable (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在原真实秩层逐个排除顶条件见证，得到可以沿整个尾图搬运的单个公式。 -/
theorem nm_payoff_safe_rank_l {φ : Formula 1 4} (hc : φ.FreeClosed) {c X R θ α Vα : M.Domain}
    (src : Smem_d I c X R) (rank : V_d I θ X)
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 9)
    (hw : M.IsOmega (ρ.bound 0).val) (cert : Zc_model_d I (ρ.bound 0).val c X R)
    (hK : M.IsUncountableCardinal I (ρ.bound 0).val (ρ.bound 8).val)
    (seq : Wd_sequence_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l (cert.native_l I Z hw)))) (ρ.bound 0) (ρ.bound 1))
    (hα : Woodin_d I α) (rankα : V_d I α Vα) (inside : M.mem (ρ.bound 0).val Vα)
    (bound : M.MemberSubset α (ρ.bound 8).val) :
    Formula.satisfies ρ (nm_payoff_safe_m φ) := by
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  apply (nm_payoff_safe_sat_l native hc ρ).mpr
  intro q sa sq data
  let η := nm_payoff_env_l ρ q sa sq
  let ν : Env _ 3 := ⟨fun i => [η.bound 5,η.bound 10,η.bound 11].get i,η.free⟩
  let ν' : Env _ 3 := ⟨ν.bound,fun _ => η.bound 5⟩
  have forced := (forces_env_l (B := η.bound 2) (R := η.bound 3) (z := η.bound 2)
    native.1 (dm_min_m φ) (dm_min_closed_l hc) ν ν' (fun _ => rfl) (η.bound 7)).mp data.minimum
  exact qs_no_minimum_l hZFC hc src (v_transitive_l I rank) rank (ρ.bound 0) hw cert
    (A₀ := ρ.bound 1) (P := ρ.bound 2) (V := ρ.bound 3) (W₀ := ρ.bound 4) (σ := ρ.bound 5)
    (a₀ := ρ.bound 6) (o := ρ.bound 7) (κ := ρ.bound 8) (q₀ := q) (sa := sa) (sq := sq) data.function
    data.product data.name data.binary data.empty data.alphabet hK data.a_check data.q_check forced seq hα rankα inside bound

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Model.Forcing.Internal
universe u
variable {N : Structure.{u}}

/-- 已搬到尾模型的同一排除句直接约束其泛型扩张里的实际派生收益。 -/
theorem nm_payoff_derived_l (native : N.Models ZF) {φ : Formula 1 4} (hc : φ.FreeClosed)
    (ρ : Env N 9) (safe : Formula.satisfies ρ (nm_payoff_safe_m φ))
    (clock : N.IsOmega (ρ.bound 0))
    (fa : N.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP native)) (ρ.bound 1) (ρ.bound 0) (ρ.bound 4))
    (product : Fp_product_d native (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 3))
    (name : Rp_name_d native (ρ.bound 0) (ρ.bound 1) (ρ.bound 2) (ρ.bound 5))
    (binary : Bc_binary_d (ρ.bound 0) (ρ.bound 6)) (empty : ∀ x, ¬ N.mem x (ρ.bound 7))
    (first : Entry_d N (ρ.bound 7) (ρ.bound 8) (ρ.bound 1))
    {H : N.Domain → Prop} (generic : Generic_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H)
    {Z S : (extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H).Domain}
    (value : Qval_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H (ρ.bound 5) Z)
    (tc : Tc_d Z S) :
    let E := extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H
    let hE := preserves_zf_l (product.order_l native) native generic
    let D := Relative.la_model_l S (ZF.models_kpi_l hE)
    let hD := Relative.la_model_zf_l S hE tc.1
    let I := kp_pair_l (ZF.modelsKP hD)
    ∃ k : N.Domain → E.Domain, (∀ x, Gval_d N (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H x (k x)) ∧
      ∃ w b s T a : D.Domain, w.val = k (ρ.bound 0) ∧ b.val = Z ∧ s.val = S ∧ a.val = k (ρ.bound 6) ∧
        Lr_seed_d hD w b s ∧ Fseq_space_d I w w T ∧
        ∀ q A, Jp_d I φ s b a q A → Det_d I w b T A := by
  let E := extension_l N native (ρ.bound 2) (ρ.bound 3) (ρ.bound 2) H
  let hE := preserves_zf_l (product.order_l native) native generic
  let D := Relative.la_model_l (M := E) S (ZF.models_kpi_l hE)
  let hD := Relative.la_model_zf_l (M := E) S hE tc.1
  let I := kp_pair_l (ZF.modelsKP hD)
  obtain ⟨k,ground,_,models⟩ := name.derived_model_l native (G := H) (Z := Z) clock fa product generic value
  obtain ⟨w,b,s,ew,eb,es,seed,_⟩ := models S tc
  obtain ⟨T,finite⟩ := ZF.fseq_space_exists_l I hD seed.1.1 w
  have ha := name.ground_real_l native clock fa product generic k ground value binary.1
  let a : D.Domain := ⟨k (ρ.bound 6),Relative.la_transitive_l (M := E) S (ZF.models_kpi_l hE) tc.1 b.property (eb.symm ▸ ha)⟩
  have real : D.mem a b := by
    change E.mem (k (ρ.bound 6)) b.val
    exact eb.symm ▸ ha
  refine ⟨k,ground,w,b,s,T,a,ew,eb,es,rfl,seed,finite,?_⟩
  intro q A jp
  apply Classical.byContradiction
  intro no
  obtain ⟨x,min⟩ := jp_min_l hD (φ := φ) (ω := w) (S := s) (B := b) (T := T) (a := a) (c := q)
    hc ⟨A,jp,no⟩
  have bad : Dm_min_d hE φ Z (k (ρ.bound 6)) x.val :=
    ⟨S,tc,b,a,x,eb,rfl,rfl,real,w,s,T,seed.1,seed.2,finite,min⟩
  obtain ⟨q₀,o,sa,sq,_,eo,ca,cq,_,forced,_⟩ := name.minimum_top_l native hc clock fa.1 product generic k ground value bad
  have eq := native.1.eq_of_same_members o (ρ.bound 7) (fun x => iff_of_false (eo x) (empty x))
  subst o
  let η := nm_payoff_env_l ρ q₀ sa sq
  let ν : Env N 3 := ⟨fun i => [η.bound 5,η.bound 10,η.bound 11].get i,fun _ => η.bound 5⟩
  let ν' : Env N 3 := ⟨ν.bound,η.free⟩
  have f := (forces_env_l (B := η.bound 2) (R := η.bound 3) (z := η.bound 2) native.1 (dm_min_m φ)
    (dm_min_closed_l hc) ν ν' (fun _ => rfl) (η.bound 7)).mp forced
  exact (nm_payoff_safe_sat_l native hc ρ).mp safe q₀ sa sq ⟨fa,product,name,binary,empty,first,ca,cq,f⟩

end YesMetaZFC.SetTheory.LargeCardinal
