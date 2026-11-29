import YesMetaZFC.SetTheory.Pmax.Condition.WitnessOuter
import YesMetaZFC.SetTheory.Pmax.Condition.WitnessBudgetSyntax
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.Forcing.Truth.ClosedReading

/-! # 可数反射保留原条件及有限 HC 见证句 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private def Kh_form_m.guard_l : {n : Nat} → Kh_form_m n → Rt_form_m n
  | _, .falsum => .falsum
  | _, .equal i j => .equal i j
  | _, .member i j => .member i j
  | _, .holds i => .holds i
  | _, .conj φ ψ => .conj φ.guard_l ψ.guard_l
  | _, .neg φ => .neg φ.guard_l
  | _, .existsE φ => .existsR φ.guard_l

private theorem Kh_form_m.guard_truth_l {n} (φ : Kh_form_m n) (A H : M.Domain) (v : Fin n → M.Domain) :
    Rt_truth_d A H φ.guard_l v ↔ Kh_truth_d A (fun x => M.mem x H) φ v := by
  induction φ with
  | falsum | equal | member | holds => exact Iff.rfl
  | neg _ h => exact not_congr (h v)
  | conj _ _ h k => exact and_congr (h v) (k v)
  | existsE _ h => exact exists_congr fun x => and_congr_right fun _ => h (Fin.cases x v)

section
variable (Z : M.Models ZF) (W : N.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)
local notation "J" => kp_pair_l (ZF.modelsKP W)

/-- 初等子结构保留各自实际 HC 上的任意带参数有限句。这里只编译有限句本身。 -/
theorem kh_hmem_elem_l (e : N.Domain → M.Domain)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env N n,
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e ρ) φ)
    {Ω : N.Domain} (card : N.IsCardinal J Ω) (A : N.Domain) {n} (φ : Kh_form_m n) (v : Fin n → N.Domain) :
    Kh_truth_d A (Hmem_d J Ω) φ v ↔ Kh_truth_d (e A) (Hmem_d I (e Ω)) φ (e ∘ v) := by
  obtain ⟨H,hH⟩ := ZF.h_exists_l J W card
  let σ : Env N 2 := ⟨Fin.cases Ω (fun _ => H),fun _ => Ω⟩
  have hH' : H_d I (e Ω) (e H) := (h_sat_l I Z.1 (image_env_l e σ) (.bound 0) (.bound 1)).mp
    ((elem (h_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)) (h_m_freeClosed _ _ rfl rfl) σ).mp
      ((h_sat_l J W.1 σ (.bound 0) (.bound 1)).mpr hH))
  let ρ : Env N (n+2) := ⟨Fin.cases A (Fin.cases H v),fun _ => A⟩
  let t (i : Fin n) : Term (n+2) := .bound i.succ.succ
  let θ : Formula 1 (n+2) := rt_lower_m φ.guard_l (.bound 0) (.bound 1) t
  have lo := (rt_lower_sat_l W.1 φ.guard_l ρ (.bound 0) (.bound 1) t).trans (φ.guard_truth_l A H v)
  have hi := (rt_lower_sat_l Z.1 φ.guard_l (image_env_l e ρ) (.bound 0) (.bound 1) t).trans
    (φ.guard_truth_l (e A) (e H) (e ∘ v))
  have en := lo.symm.trans ((elem θ (rt_lower_closed_l φ.guard_l _ _ t rfl rfl (fun _ => rfl)) ρ).trans hi)
  have a : (fun x => N.mem x H) = Hmem_d J Ω := funext fun x => propext (hH x)
  have b : (fun x => M.mem x (e H)) = Hmem_d I (e Ω) := funext fun x => propext (hH' x)
  rwa [a,b] at en

end

/-- 逐公式初等性也保留指定正规名称赋值上的原力迫句。 -/
theorem co_force_elem_l (e : N.Domain → M.Domain) (hM : Extensional M) (hN : Extensional N)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env N n,
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e ρ) φ)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (B R b : N.Domain) (t : Fin n → N.Domain) :
    Forces_d N B R B φ ⟨t,fun _ => B⟩ b ↔ Forces_d M (e B) (e R) (e B) φ ⟨e ∘ t,fun _ => e B⟩ (e b) := by
  let ρ : Env N (n+3) := ⟨Fin.cases B (Fin.cases R (Fin.cases b t)),fun _ => B⟩
  let v (i : Fin n) : Term (n+3) := .bound i.succ.succ.succ
  let ψ := force_at_m φ v (.bound 0) (.bound 1) (.bound 0) (.bound 2)
  have cls : ψ.FreeClosed := force_at_closed_l _ _ _ _ _ _ closed (fun _ => rfl) rfl rfl rfl rfl
  have ev (i : Fin n) : (v i).eval ρ = t i := by
    change Fin.cases B (Fin.cases R (Fin.cases b t)) i.succ.succ.succ = t i
    simp only [Fin.cases_succ]
  have vr : (fun i => (v i).eval (image_env_l e ρ)) = e ∘ t := funext fun i => congrArg e (ev i)
  have a : Formula.satisfies ρ ψ ↔ Forces_d N B R B φ ⟨t,fun _ => B⟩ b :=
    funext ev ▸ force_closed_read_l hN ⟨φ,closed⟩ ρ v (.bound 0) (.bound 1) (.bound 0) (.bound 2) (.bound 0)
  have c : Formula.satisfies (image_env_l e ρ) ψ ↔ Forces_d M (e B) (e R) (e B) φ ⟨e ∘ t,fun _ => e B⟩ (e b) :=
    vr ▸ force_closed_read_l hM ⟨φ,closed⟩ (image_env_l e ρ) v (.bound 0) (.bound 1) (.bound 0) (.bound 2) (.bound 0)
  exact a.symm.trans ((elem ψ cls ρ).trans c)

variable (CM : M.Models ZFC) (CN : N.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "W" => ZFC.models_zf_l CN
local notation "K" => ZF.modelsKP Z
local notation "k" => ZF.modelsKP W
local notation "I" => kp_pair_l K
local notation "J" => kp_pair_l k

/-- 原条件资格和普通可迭代性分别由有限 HC 句读取，故可在同一个初等子结构中恢复原条件。 -/
theorem co_witness_root_pull_l (e : N.Domain → M.Domain)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env N n,
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e ρ) φ)
    {ω Ω z p x A D J₀ a c R κ P L C : N.Domain}
    (wf : WellFounded M.mem) (wf' : WellFounded N.mem) (hw : M.IsOmega (e ω)) (hw' : N.IsOmega ω)
    (hΩ : M.IsHartogsNumber I (e Ω) (e ω)) (hΩ' : N.IsHartogsNumber J Ω ω)
    (zero : ∀ y, ¬ M.mem y (e z)) (zero' : ∀ y, ¬ N.mem y z)
    (S : Co_pmax_condition_d Z (e ω) (e Ω) (e z) (e p)) (xS : M.mem (e x) S.D)
    (id : e D = S.D) (ij : e J₀ = S.J.val) (ia : e a = S.a.val)
    (ic : e c = S.c) (ir : e R = S.R) (ik : e κ = S.k.val)
    (pr : M.IsCartesianProduct I (e P) (e ω) (e ω)) (ops : M.IsCartesianProduct I (e L) (e ω) (e P))
    (codes : Scode_d I (e ω) (e C)) (pr' : N.IsCartesianProduct J P ω ω)
    (ops' : N.IsCartesianProduct J L ω P) (codes' : Scode_d J ω C) :
    ∃ S' : Co_pmax_condition_d W ω Ω z p,
      S'.D = D ∧ S'.c = c ∧ S'.R = R ∧ S'.k.val = κ ∧ S'.J.val = J₀ ∧ S'.a.val = a := by
  let v : Fin 9 → N.Domain := fun i => [ω,p,D,J₀,a,c,R,κ,L].get i
  let s : Fin 9 → M.Domain := fun i => [e ω,e p,S.D,S.J.val,S.a.val,S.c,S.R,S.k.val,e L].get i
  have align : e ∘ v = s := funext (Fin.cases rfl (Fin.cases rfl (Fin.cases id (Fin.cases ij (Fin.cases ia
    (Fin.cases ic (Fin.cases ir (Fin.cases ik (Fin.cases rfl fun i => i.elim0)))))))))
  obtain ⟨g,gg⟩ := ZF.exists_identityBijection Z I (e ω)
  have wΩ := (hΩ.2 _ (hw.isOrdinal K)).mpr ⟨g,gg.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,g,gg.1⟩ hΩ
  obtain ⟨H,hH⟩ := ZF.h_exists_l I Z reg.isCardinal
  have dH := (hH S.D).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal S.transitive (fun _ h => h) wΩ S.count)
  have rH := ZFC.h_relation_l CM hw reg wΩ hH dH dH (R := S.R) (fun t ht => by
    obtain ⟨b,d,bd⟩ := S.src.1.2.2.1 t ht
    obtain ⟨hb,hd,_⟩ := (S.src.2 b d).mp ⟨t,bd,ht⟩
    exact ⟨b,hb,d,hd,bd⟩)
  have own := co_rw_source_hc_l CM hw hΩ zero S xS pr ops codes
  have size : ∀ i, Hmem_d I (e Ω) (s i) := Fin.cases (own 0) (Fin.cases (own 2)
    (Fin.cases ((hH _).mp dH) (Fin.cases (own 6) (Fin.cases (own 7) (Fin.cases (own 4)
      (Fin.cases ((hH _).mp rH) (Fin.cases (own 5) (Fin.cases (own 9) fun i => i.elim0))))))))
  have hc (i : Fin 9) : Hmem_d J Ω (v i) := by
    let ρ : Env N 2 := ⟨Fin.cases Ω (fun _ => v i),fun _ => Ω⟩
    apply (hmem_sat_l J W.1 ρ (.bound 0) (.bound 1)).mp
    apply (elem (hmem_m (𝒞 := kpair_convention_l) (.bound 0) (.bound 1)) (hmem_m_freeClosed _ _ rfl rfl) ρ).mpr
    apply (hmem_sat_l I Z.1 (image_env_l e ρ) (.bound 0) (.bound 1)).mpr
    change Hmem_d I (e Ω) (e (v i))
    rw [show e (v i) = s i from congrFun align i]
    exact size i
  have oom := (co_base_hc_truth_l CM (A := e A) hw hΩ pr ops size).mpr (co_condition_base_of_l Z wf hw S)
  have bo := (kh_hmem_elem_l Z W e elem (hΩ'.isCardinal W J) A co_base_hc_m v).mpr (align.symm ▸ oom)
  have base := (co_base_hc_truth_l CN hw' hΩ' pr' ops' hc).mp bo
  let v' : Fin 7 → N.Domain := fun i => [ω,L,C,z,κ,J₀,c].get i
  have align' : e ∘ v' = (fun i : Fin 7 => [e ω,e L,e C,e z,S.k.val,S.J.val,S.c].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases ik (Fin.cases ij (Fin.cases ic fun i => i.elim0)))))))
  have it := (co_base_iter_hc_l CM (A := e A) wf hw hΩ zero (co_condition_base_of_l Z wf hw S) pr ops codes).mpr S.iterable
  have it' := (kh_hmem_elem_l Z W e elem (hΩ'.isCardinal W J) A co_iterable_hc_m v').mpr (align'.symm ▸ it)
  exact co_condition_base_make_l W wf' hw' base ((co_base_iter_hc_l CN wf' hw' hΩ' zero' base pr' ops' codes').mp it')

end YesMetaZFC.SetTheory.Pmax
