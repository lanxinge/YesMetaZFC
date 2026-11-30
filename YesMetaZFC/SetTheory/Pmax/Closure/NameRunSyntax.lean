import YesMetaZFC.SetTheory.Pmax.Closure.NameRunCount

/-! # 名称运行的原生阶段判据 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
universe u
variable {M : Structure.{u}}

theorem cl_name_counted_sat_l (ext : Extensional M) {d} (ρ : Env M d) (ω x : Term d) :
    Formula.satisfies ρ (kh_counted_m ω x) ↔ Kh_counted_d (ω.eval ρ) (x.eval ρ) := by
  simp only [kh_counted_m,Kh_counted_d,Formula.satisfies_exists_iff,kc_cover_sat_l ext,
    Definitional.Term.eval_weaken,Term.eval_bound_one_push,Definitional.Term.eval_newest]
  rfl

private theorem cl_name_hc_truth_l (ext : Extensional M) {n d} (φ : Kh_form_m n)
    (ρ : Env M d) (v : Fin n → Term d) (ω A : Term d) :
    Formula.satisfies ρ (φ.native_l v ω A) ↔
      Kh_truth_d (A.eval ρ) (Kh_counted_d (ω.eval ρ)) φ (fun i => (v i).eval ρ) := by
  induction φ generalizing d with
  | falsum => exact Formula.satisfies_falsum_iff ..
  | equal i j => exact Formula.satisfies_extensionalEq_iff_eq ext ρ ..
  | member i j => exact Formula.satisfies_mem_iff ..
  | holds i => exact Formula.satisfies_mem_iff ..
  | neg _ ih => exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ρ v ω A))
  | conj _ _ ih jh => exact (Formula.satisfies_conj_iff ..).trans (and_congr (ih ρ v ω A) (jh ρ v ω A))
  | existsE ψ ih =>
    let w := Fin.cases (motive := fun _ => Term (d+1)) .newest (fun i => (v i).weaken)
    refine (Formula.satisfies_exists_iff ..).trans (exists_congr fun x => ?_)
    have slots : (fun i => (w i).eval (ρ.push x)) = Fin.cases x (fun i => (v i).eval ρ) :=
      funext (Fin.cases rfl (fun i => Definitional.Term.eval_weaken ..))
    exact (Formula.satisfies_conj_iff ..).trans (and_congr
      (by simpa only [Definitional.Term.eval_weaken,Definitional.Term.eval_newest] using
        cl_name_counted_sat_l ext (ρ.push x) ω.weaken .newest)
      (by simpa only [Definitional.Term.eval_weaken,slots] using ih (ρ.push x) w ω.weaken A.weaken))

def cl_name_bit_m {n} (ω A z f g p α i : Term n) : Formula 1 n :=
  co_name_stage_form_l.native_l (fun j => [ω,z,f,g,p,α,i].get j) ω A

theorem cl_name_bit_m_freeClosed {n} (ω A z f g p α i : Term n)
    (hω : ω.freeSupport = []) (hA : A.freeSupport = []) (hz : z.freeSupport = [])
    (hf : f.freeSupport = []) (hg : g.freeSupport = []) (hp : p.freeSupport = [])
    (hα : α.freeSupport = []) (hi : i.freeSupport = []) : (cl_name_bit_m ω A z f g p α i).FreeClosed :=
  co_name_stage_form_l.native_closed_l _ _ _
    (Fin.cases hω (Fin.cases hz (Fin.cases hf (Fin.cases hg (Fin.cases hp (Fin.cases hα
      (Fin.cases hi (fun j => j.elim0)))))))) hω hA

theorem cl_name_bit_sat_l (ext : Extensional M) {d} (ρ : Env M d) (ω A z f g p α i : Term d) :
    Formula.satisfies ρ (cl_name_bit_m ω A z f g p α i) ↔
      Kh_truth_d (A.eval ρ) (Kh_counted_d (ω.eval ρ)) co_name_stage_form_l
        (fun j => [ω.eval ρ,z.eval ρ,f.eval ρ,g.eval ρ,p.eval ρ,α.eval ρ,i.eval ρ].get j) := by
  have vals : (fun j : Fin 7 => ([ω,z,f,g,p,α,i].get j).eval ρ) =
      (fun j : Fin 7 => [ω.eval ρ,z.eval ρ,f.eval ρ,g.eval ρ,p.eval ρ,α.eval ρ,i.eval ρ].get j) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun j => j.elim0))))))))
  simpa only [cl_name_bit_m,vals] using cl_name_hc_truth_l ext co_name_stage_form_l ρ
    (fun j => [ω,z,f,g,p,α,i].get j) ω A

attribute [local simp] kh_counted_closed_l cl_name_bit_m_freeClosed

variable (k : M.Models KP)
local notation "I" => kp_pair_l k

set_predicate Cl_name_coords_d / cl_name_coords_m (ω p D J a κ) in M using k,k.1 :=
  ⟪rt_tuple0_sat_l(consₛ(D,consₛ(J,constₛ(1,a))),p) ∧ Cl_upper_height_d(D,ω,κ)⟫

theorem cl_name_coords_delta_l {n} (ω p D J a κ : Term n) : (cl_name_coords_m ω p D J a κ).IsDelta0 :=
  .conj (rt_tuple0_delta_l ..) (cl_height0_delta_l ..)

set_predicate Cl_name_read_d / cl_name_read_m (F i p e) in M :=
  ⟪∃ r, rd_entry0_sat_l(i,r,F) ∧ kpair0_sat_l(r,p,e)⟫

/-- 到期正集读取原准备行的同一份调度表及旧运行值。 -/
set_predicate Cl_name_tape_request_d / cl_name_tape_request_m (ω S F δ i p b) in M :=
  ⟪∃ n ∈ ω, ∃ t U e, kpair0_sat_l(t,i,n) ∧ rd_entry0_sat_l(t,U,S) ∧ δ ∈ U ∧
    Cl_name_read_d(F,i,p,e) ∧ rd_entry0_sat_l(n,b,e)⟫

set_predicate Cl_name_height_union_d / cl_name_height_union_m (ω F β δ) in M using k :=
  ⟪∀ x, x ∈ δ ↔ ∃ i ∈ β, ∃ p e D J a κ,
    Cl_name_read_d(F,i,p,e) ∧ Cl_name_coords_d(ω,p,D,J,a,κ) ∧ x ∈ κ⟫

/-- 极限步的旧正集兑现以实际上行中保存的普通档案为证。 -/
set_predicate Cl_name_hit_d / cl_name_hit_m (ω z δ D J a κ p b) in M using k,k.1 :=
  ⟪∃ v : 19, (⋀ᶠ j : 19, v[j] ∈ D) ∧ Cl_limit_record_d(ω,z,κ,a,p,v) ∧
    Formula.satisfies_extensionalEq_iff_eq(v[18] ,J) ∧ ∃ y, rd_entry0_sat_l(b,y,v[14] ) ∧ δ ∈ y⟫

set_predicate Cl_name_limit_law_d / cl_name_limit_law_m (ω z K S F β D J a κ) in M using k,k.1 :=
  ⟪KP.limit0_sat_l(β) → ∃ δ ∈ K, Cl_name_height_union_d(ω,F,β,δ) ∧
    ∀ i p b, Cl_name_tape_request_d(ω,S,F,δ,i,p,b) → Cl_name_hit_d(ω,z,δ,D,J,a,κ,p,b)⟫

/-- 一步同时登记条件和正集枚举。旧前段通过原递归图的限制读入。 -/
set_predicate Cl_name_run_step_d / cl_name_run_step_m (ω K z A f g o t S p₀ F r) in M using k,k.1,I :=
  ⟪∃ β ∈ K, ∃ p e D J a κ T, esp_domain(β,F) ∧ kpair0_sat_l(r,p,e) ∧
    cl_name_counted_sat_l(ω,p) ∧ cl_name_counted_sat_l(ω,e) ∧
    Cl_name_coords_d(ω,p,D,J,a,κ) ∧ β ∈ κ ∧ Cl_name_enum_d(ω,D,κ,J,T,e) ∧
    cl_name_bit_sat_l(ω,A,z,f,g,p,p,t) ∧
    (Formula.satisfies_extensionalEq_iff_eq(β,z) → Formula.satisfies_extensionalEq_iff_eq(p,p₀)) ∧
    (∀ i q h, Cl_name_read_d(F,i,q,h) →
      ¬ Formula.satisfies_extensionalEq_iff_eq(p,q) ∧ cl_name_bit_sat_l(ω,A,z,f,g,p,q,t)) ∧
    (∀ i ∈ β, KP.succ0_sat_l(β,i) →
      cl_name_bit_sat_l(ω,A,z,f,g,p,i,o) ∨ cl_name_bit_sat_l(ω,A,z,f,g,p,i,z)) ∧
    Cl_name_limit_law_d(ω,z,K,S,F,β,D,J,a,κ)⟫

/-- 递归只使用在模型内部可直接求值的一条公式。 -/
def cl_name_run_schema_l : BinarySchema 10 where
  code := closedₛ[cl_name_run_step_m_freeClosed _ _ _ _ _ _ _ _ _ _ _ _
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl] cl_name_run_step_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
    (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 1) .newest

theorem cl_name_run_schema_sat_l (ρ : Env M 10) (F r : M.Domain) :
    cl_name_run_schema_l.denote ρ F r ↔ Cl_name_run_step_d k (ρ.bound 0) (ρ.bound 1)
      (ρ.bound 2) (ρ.bound 3) (ρ.bound 4) (ρ.bound 5) (ρ.bound 6) (ρ.bound 7) (ρ.bound 8)
      (ρ.bound 9) F r := by
  simp only [cl_name_run_schema_l, schema_read]
  exact cl_name_run_step_sat_l k (ρ.push F |>.push r) ..

end YesMetaZFC.SetTheory.Pmax
