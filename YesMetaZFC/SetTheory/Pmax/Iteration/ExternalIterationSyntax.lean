import YesMetaZFC.SetTheory.Pmax.Iteration.ExternalIterability

/-! # 原迭代反证的有限参数公式 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) in
set_predicate Il_native_ideal_d / il_native_ideal_m (ω κ J) in M using hE :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Formula.satisfies_isOrdinal_iff(κ) ∧
    Id_ideal_d(κ,J) ∧ Id_nonprincipal_d(κ,J) ∧ Id_precipitous_d(ω,κ,J)⟫

/-- 分割判据和理想性质在同一原根内解释，自然数和临界点是指定的根成员。 -/
def il_root_ideal_m {n} (N R ω κ J : Term n) : Formula 1 n :=
  rr_truth_m (𝒞 := kpair_convention_l)
    (il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)) N R
    (Fin.cases ω (Fin.cases κ (fun _ => J)))

private theorem il_native_ideal_closed_l :
    (il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)).FreeClosed :=
  il_native_ideal_m_freeClosed _ _ _ rfl rfl rfl

@[simp] theorem il_root_ideal_m_freeClosed {n} (N R ω κ J : Term n)
    (hN : N.freeSupport = []) (hR : R.freeSupport = []) (hw : ω.freeSupport = [])
    (hk : κ.freeSupport = []) (hj : J.freeSupport = []) : (il_root_ideal_m N R ω κ J).FreeClosed :=
  rr_truth_closed_l _ il_native_ideal_closed_l N R _ hN hR (Fin.cases hw (Fin.cases hk (fun _ => hj)))

variable (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

theorem il_root_ideal_sat_l {n} (ρ : Env M n) (N R ω κ J : Term n) :
    Formula.satisfies ρ (il_root_ideal_m N R ω κ J) ↔
      Rr_truth_d I (N.eval ρ) (R.eval ρ) (il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2))
        (Fin.cases (ω.eval ρ) (Fin.cases (κ.eval ρ) (fun _ => J.eval ρ))) := by
  let v : Fin 3 → Term n := Fin.cases ω (Fin.cases κ (fun _ => J))
  let w : Fin 3 → M.Domain := Fin.cases (ω.eval ρ) (Fin.cases (κ.eval ρ) (fun _ => J.eval ρ))
  refine (rr_truth_sat_l I ρ _ il_native_ideal_closed_l N R v).trans ?_
  have eq : (fun i => (v i).eval ρ) = w :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  exact eq ▸ Iff.rfl

/-- 成员关系根上的统一化证书使用同一实际函数图和原满足关系。 -/
set_predicate Il_uniform_mem_d / il_uniform_mem_m (ω N R κ) in M using I, Z.1 :=
  ⟪∀ E F n r i j f A, Formula.satisfies_isFunctionSpace_iff(E,ω,N) → sfm_sat_l(ω,n,F) →
    r ∈ n → i ∈ ω → j ∈ ω → ¬ Formula.satisfies_extensionalEq_iff_eq(i,j) → f ∈ E →
    A ∈ N → A ⊆ κ → (∀ x ∈ A, ∃ y ∈ N, sbin_sat_l(N,R,E,F,n,r,i,j,f,x,y)) →
    ∃ B ∈ N, ∃ C ∈ N, fn0_sat_l(A,C,B) ∧ ∀ x y, rd_entry0_sat_l(x,y,B) →
      sbin_sat_l(N,R,E,F,n,r,i,j,f,x,y)⟫

theorem il_uniform_mem_iff_l {ω N R c κ : M.Domain} (src : Smem_d I c N R) (tr : M.TransitiveSet N)
    (kN : M.mem κ N) : Il_uniform_mem_d Z ω N R κ ↔ Sc_uniform_d I ω N R κ := by
  rw [sc_uniform_mem_l I Z.1 tr src kN]
  constructor
  · intro h E F n r i j f A space code rn iw jw ij fe aN sub total
    obtain ⟨B,bN,C,cN,fn,val⟩ := h E F n r i j f A space code rn iw jw ij fe aN sub total
    exact ⟨B,C,bN,cN,fn,val⟩
  · intro h E F n r i j f A space code rn iw jw ij fe aN sub total
    obtain ⟨B,C,bN,cN,fn,val⟩ := h E F n r i j f A space code rn iw jw ij fe aN sub total
    exact ⟨B,bN,C,cN,fn,val⟩

set_predicate_rule il_root_ideal := il_root_ideal_sat_l

/-- 有限参数记录实际大根、原理想及后继所需的统一化。 -/
set_predicate Il_iter_root_d / il_iter_root_m (ω N c R κ J) in M using Z, I, K, Z.1 :=
  ⟪Formula.satisfies_isOmega_iff(ω) ∧ Smem_d(c,N,R) ∧
    Formula.satisfies_isTransitive_iff(N) ∧ il_root_ideal(N,R,ω,κ,J) ∧
    il_uniform_mem_sat_l(ω,N,R,κ)⟫

/-- 任意原大史、指定行和该行内的实际坏窗口构成一个可反射的公式。 -/
set_predicate Il_iter_descent_d / il_iter_descent_m (ω κ J N c α T Q G H z i b B S a f) in M using Z, I, K, Z.1 :=
  ⟪it_diagram_sat_l(ω,α,T,Q,G) ∧ il_linear0_sat_l(α,T) ∧ (∀ x ∈ z, ⊥) ∧
    rd_entry0_sat_l(z,c,Q) ∧ Il_input_successors_d(ω,α,Q,G,z,κ,J,H) ∧ Il_input_limits_d(α,Q,G) ∧
    i ∈ N ∧ rd_entry0_sat_l(i,b,Q) ∧ Smdl_d(b,B,S) ∧ Il_descent0_d(ω,B,S,a,f)⟫

theorem il_ideal_native_read_l {ω N R c κ J : M.Domain} (src : Smem_d I c N R)
    (tr : M.TransitiveSet N) (wN : M.mem ω N) (kN : M.mem κ N) (jN : M.mem J N) :
    Rr_truth_d I N R (il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2))
      (Fin.cases ω (Fin.cases κ (fun _ => J))) ↔
      Il_native_ideal_d (M := smdl_structure_l I (R := R) src.1.2.1) ⟨ω,wN⟩ ⟨κ,kN⟩ ⟨J,jN⟩ := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let v : Fin 3 → L.Domain := Fin.cases ⟨ω,wN⟩ (Fin.cases ⟨κ,kN⟩ (fun _ => ⟨J,jN⟩))
  have eq : (fun i => (v i).val) = (Fin.cases ω (Fin.cases κ (fun _ => J))) :=
    funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))
  let φ := il_native_ideal_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  rw [← eq]
  have read := rr_truth_native_l I src.1.2.1 φ il_native_ideal_closed_l v
  have ext := smem_ext_l I src.1 src.2 tr Z.1
  exact read.trans (il_native_ideal_sat_l ext ⟨v,fun _ => v 0⟩ (.bound 0) (.bound 1) (.bound 2))

end YesMetaZFC.SetTheory.Pmax
