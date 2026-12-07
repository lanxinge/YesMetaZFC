import YesMetaZFC.SetTheory.Pmax.Condition.WitnessPrepared
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.SetTheory.Pmax.Condition.WitnessOuter
import YesMetaZFC.SetTheory.Pmax.Condition.WitnessBudgetSyntax
import YesMetaZFC.Model.SetTheory.ProjectReflection
import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.Model.Forcing.TwoStep.Basic

section _merged_0_WitnessForceTruth
/-! # 原小偏序力迫句与同一实际扩张中的 W2 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private noncomputable def co_w2_matrix_m {n} (ψ : Co_matrix_m 2) (J A x y : Term n) : Formula 1 n :=
  co_matrix_lower_m ψ J A (Fin.cases x (fun _ => y))

@[local simp] private theorem co_w2_matrix_closed_l {n} (ψ : Co_matrix_m 2) (J A x y : Term n)
    (hJ : J.freeSupport = []) (hA : A.freeSupport = []) (hx : x.freeSupport = []) (hy : y.freeSupport = []) :
    (co_w2_matrix_m ψ J A x y).FreeClosed :=
  co_matrix_closed_l ψ J A _ hJ hA (Fin.cases hx fun _ => hy)

private theorem co_w2_matrix_sat_l (hE : Extensional M) {n} (ψ : Co_matrix_m 2) (ρ : Env M n) (J A x y : Term n) :
    Formula.satisfies ρ (co_w2_matrix_m ψ J A x y) ↔
      Co_matrix_truth_d (J.eval ρ) (A.eval ρ) ψ (Fin.cases (x.eval ρ) (fun _ => y.eval ρ)) := by
  refine (co_matrix_sat_l hE ψ ρ J A (Fin.cases x (fun _ => y))).trans ?_
  exact Iff.of_eq (congrArg (Co_matrix_truth_d (J.eval ρ) (A.eval ρ) ψ)
    (funext (Fin.cases rfl fun _ => rfl)))

set_predicate_rule co_w2_matrix := co_w2_matrix_sat_l

variable (K : M.Models KP) (ψ : Co_matrix_m 2) in
/-- W2 的四个固定项是自然数集、坐标积、有限列域和正投影树。 -/
set_predicate Co_w2_d[ψ] / co_w2_m[ψ] (ω Q F T) in M using (kp_pair_l K), K.1 :=
  ⟪∀ ν μ A NS, hartogs_sat_l(ν,ω) → hartogs_sat_l(μ,ν) →
    (∀ x, x ∈ A ↔ Tp_projection_d(ω,ω,Q,F,T,x)) → Ns_ideal_d(ν,NS) →
    ∀ u, Hmem_d(μ,u) → ∃ y, Hmem_d(μ,y) ∧ co_w2_matrix[ψ] (NS,A,u,y)⟫

/-- 真值引理读取同一条实际泛型。原树的四个坐标都取指定基条件的规范名称。 -/
theorem co_w2_forces_l (Z : M.Models ZF) {B R b ω Q F T : M.Domain}
    (O : Cond_order_d M B R B) {G : M.Domain → Prop} (gen : Generic_d M B R B G) (gb : G b)
    (e : M.Domain → (extension_l M Z B R B G).Domain)
    (ec : ∀ a t, Check_d M b a t → Qval_d M B R B G t (e a))
    (ψ : Co_matrix_m 2) (t : Fin 4 → M.Domain)
    (names : ∀ i, Check_d M b ([ω,Q,F,T].get i) (t i))
    (forces : Forces_d M B R B (co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ⟨t,fun _ => B⟩ b) :
    Co_w2_d (ZF.modelsKP (preserves_zf_l O Z gen)) ψ (e ω) (e Q) (e F) (e T) := by
  let E := extension_l M Z B R B G
  let ZE := preserves_zf_l O Z gen
  let K := ZF.modelsKP ZE
  let η : Env E 4 := ⟨fun i => e ([ω,Q,F,T].get i),fun _ => e B⟩
  let φ : Formula 1 4 := co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have closed : φ.FreeClosed := co_w2_m_freeClosed ψ _ _ _ _ rfl rfl rfl rfl
  have vals i : Qval_d M B R B G (t i) (η.bound i) := ec _ _ (names i)
  have sat := (forcing_closed_truth_l Z O gen φ closed ⟨t,fun _ => B⟩ η vals).mp ⟨b,gb,forces⟩
  exact (co_w2_sat_l K ψ η (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp sat

end YesMetaZFC.SetTheory.Pmax
end _merged_0_WitnessForceTruth

section _merged_1_WitnessElementary
/-! # 可数反射保留原条件及有限 HC 见证句 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

private noncomputable def Kh_form_m.guard_l : {n : Nat} → Kh_form_m n → Rt_form_m n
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
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP W)

/-- 初等子结构保留各自实际 HC 上的任意带参数有限句。这里只编译有限句本身。 -/
theorem kh_hmem_elem_l (e : N.Domain → M.Domain)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ ρ : Env N n,
      Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l e ρ) φ)
    {Ω : N.Domain} (card : N.IsCardinal J Ω) (A : N.Domain) {n} (φ : Kh_form_m n) (v : Fin n → N.Domain) :
    Kh_truth_d A (Hmem_d J Ω) φ v ↔ Kh_truth_d (e A) (Hmem_d I (e Ω)) φ (e ∘ v) := by
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l J W card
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
local_alias "Z" => ZFC.models_zf_l CM
local_alias "W" => ZFC.models_zf_l CN
local_alias "K" => ZF.modelsKP Z
local_alias "k" => ZF.modelsKP W
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l k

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
  obtain_dep ⟨g,gg⟩ := ZF.exists_identityBijection Z I (e ω)
  have wΩ := (hΩ.2 _ (hw.isOrdinal K)).mpr ⟨g,gg.1⟩
  have reg := ZFC.hartogs_regular_l I CM hw ⟨ZF.omega_cardinal_l I Z hw,g,gg.1⟩ hΩ
  obtain_dep ⟨H,hH⟩ := ZF.h_exists_l I Z reg.isCardinal
  have dH := (hH S.D).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal S.transitive (fun _ h => h) wΩ S.count)
  have rH := ZFC.h_relation_l CM hw reg wΩ hH dH dH (R := S.R) (fun t ht => by
    obtain_dep ⟨b,d,bd⟩ := S.src.1.2.2.1 t ht
    obtain_dep ⟨hb,hd,_⟩ := (S.src.2 b d).mp ⟨t,bd,ht⟩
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
end _merged_1_WitnessElementary

section _merged_2_WitnessForceReflection
/-! # 用可数初等反射从原力迫句取得地面的有限见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
open Definitional.Project.FirstOrderSemantics
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
private set_predicate Co_w_forcing_input_d / co_w_forcing_input_m (a:25 η β) in M using K, K.1, (kp_pair_l K) :=
  ⟪Formula.satisfies_isOmega_iff(a[0] ) ∧ hartogs_sat_l(a[1] ,a[0] ) ∧
    (∀ y, ¬ y ∈ a[4] ) ∧ a[6] ∈ a[7] ∧
    Formula.satisfies_isCartesianProduct_iff(a[13] ,a[0] ,a[0] ) ∧
    Formula.satisfies_isCartesianProduct_iff(a[14] ,a[0] ,a[13] ) ∧ Scode_d(a[0] ,a[15] ) ∧
    cond_order_sat_l(a[16] ,a[17] ,a[16] ) ∧ a[18] ∈ a[16] ∧ v_sat_l(η,a[19] ) ∧
    a[16] ∈ a[19] ∧ a[17] ∈ a[19] ∧ Formula.satisfies_isOrdinal_iff(β) ∧
    Formula.satisfies_isPowerSet_iff(a[20] ,a[0] ) ∧ Formula.satisfies_cardinalLessOrEqual_iff(a[20] ,a[21] ) ∧ a[21] ∈ β ∧
    Formula.satisfies_isCartesianProduct_iff(a[22] ,a[0] ,a[16] ) ∧ Formula.satisfies_isPowerSet_iff(a[23] ,a[22] ) ∧
    Formula.satisfies_cardinalLessOrEqual_iff(a[23] ,a[24] ) ∧ a[24] ∈ β⟫

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在含指定旧坐标的可数初等子结构中构造小泛型，再将 W3 的有限句反射回母模型。 -/
theorem co_witness_forced_reflect_l {ω Ω Λ A z p x S L C B R b V W τ Y W' ρ : M.Domain}
    (d : Co_family_budget_d CM ω Ω Λ A) (wf : WellFounded M.mem)
    (hw : M.IsOmega ω) (hΩ : M.IsHartogsNumber I Ω ω) (zero : ∀ y, ¬ M.mem y z)
    (P : Co_pmax_condition_d Z ω Ω z p) (xP : M.mem x P.D) (ψ : Co_matrix_m 2)
    (pair : M.IsCartesianProduct I S ω ω) (letters : M.IsCartesianProduct I L ω S) (codes : Scode_d I ω C)
    (rank : V_d I d.η V) (bV : M.mem B V) (rV : M.mem R V)
    (oβ : M.IsOrdinal d.β) (pow : M.IsPowerSetOf W ω) (size : M.CardinalLessOrEqual I W τ) (τβ : M.mem τ d.β)
    (prod : M.IsCartesianProduct I Y ω B) (pow' : M.IsPowerSetOf W' Y)
    (size' : M.CardinalLessOrEqual I W' ρ) (ρβ : M.mem ρ d.β)
    (O : Cond_order_d M B R B) (hb : M.mem b B) (t : Fin 4 → M.Domain)
    (names : ∀ i, Check_d M b ([ω,d.Q,d.F,d.Tpos].get i) (t i))
    (forces : Forces_d M B R B (co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ⟨t,fun _ => B⟩ b) :
    Kh_truth_d A (Hmem_d I Ω) (co_witness_reflect_m ψ)
      (co_rw_source_l ω z p x P.c P.k.val P.J.val P.a.val S L C) := by
  let a : Fin 25 → M.Domain := fun i => [ω,Ω,Λ,A,z,p,x,P.D,P.c,P.R,P.k.val,P.J.val,P.a.val,S,L,C,B,R,b,V,W,τ,Y,W',ρ].get i
  let args : Fin 49 → M.Domain := Fin.addCases (motive := fun _ => M.Domain)
    (Fin.addCases (motive := fun _ => M.Domain) a (d.fields_l CM)) t
  obtain_dep ⟨D,hD,own,ext,f,onto⟩ := countable_parameters_l M CM.1 args
  let N := reduct D.structure_m
  let e : N.Domain → M.Domain := Subtype.val
  let CN : N.Models ZFC := (submodel_models_l D hD Z.1 ZFC).mpr CM
  let ZN := ZFC.models_zf_l CN
  let KN := ZF.modelsKP ZN
  let J := kp_pair_l KN
  have elem {n} (φ : Formula 1 n) (fc : φ.FreeClosed) (ξ : Env N n) :
      Formula.satisfies ξ φ ↔ Formula.satisfies (image_env_l e ξ) φ :=
    submodel_formula_l D hD Z.1 ext φ fc ξ
  have wfN : WellFounded N.mem := Subrelation.wf (fun h => h) (InvImage.wf e wf)
  let a' (i : Fin 25) : N.Domain := ⟨a i,by
    simpa only [args,Fin.addCases_left] using own ((i.castAdd 20).castAdd 4)⟩
  let v (i : Fin 20) : N.Domain := ⟨d.fields_l CM i,by
    simpa only [args,Fin.addCases_left,Fin.addCases_right] using own ((i.natAdd 25).castAdd 4)⟩
  let t' (i : Fin 4) : N.Domain := ⟨t i,by simpa only [args,Fin.addCases_right] using own (i.natAdd 45)⟩
  obtain_dep ⟨d',fields⟩ := co_family_budget_pull_l CM CN e (@elem) (ω := a' 0) (Ω := a' 1)
    (Λ := a' 2) (A := a' 3) d v (fun _ => rfl)
  have ηeq : d'.η = v 0 := congrFun fields 0
  have βeq : d'.β = v 2 := congrFun fields 2
  have qeq : d'.Q = v 9 := congrFun fields 9
  have feq : d'.F = v 10 := congrFun fields 10
  have teq : d'.Tpos = v 13 := congrFun fields 13
  let ζ : Env N 27 := ⟨Fin.cases d'.η (Fin.cases d'.β a'),fun _ => a' 0⟩
  let k (i : Fin 25) : Term 27 := .bound i.succ.succ
  let α := co_w_forcing_input_m k (.bound 0) (.bound 1)
  have inM : Co_w_forcing_input_d K a (e d'.η) (e d'.β) := by
    rw [show e d'.η = d.η from congrArg e ηeq,show e d'.β = d.β from congrArg e βeq]
    exact_pack ⟨hw,hΩ,zero,xP,pair,letters,codes,O,hb,rank,bV,rV,oβ,pow,size,τβ,prod,pow',size',ρβ⟩
  have evalN (i : Fin 25) : (k i).eval ζ = a' i := by
    change Fin.cases d'.η (Fin.cases d'.β a') i.succ.succ = a' i
    simp only [Fin.cases_succ]
  have evalM : (fun i => (k i).eval (image_env_l e ζ)) = a :=
    funext fun i => (congrArg e (evalN i)).trans rfl
  have sat := (co_w_forcing_input_sat_l K (image_env_l e ζ) k (.bound 0) (.bound 1)).mpr (evalM.symm ▸ inM)
  have inN : Co_w_forcing_input_d KN a' d'.η d'.β := by
    have h : Co_w_forcing_input_d KN (fun i => (k i).eval ζ) d'.η d'.β :=
      (co_w_forcing_input_sat_l KN ζ k (.bound 0) (.bound 1)).mp
        ((elem α (co_w_forcing_input_m_freeClosed _ _ _ (fun _ => rfl) rfl rfl) ζ).mpr sat)
    rwa [funext evalN] at h
  obtain_dep ⟨hwN,hΩN,zeroN,xDN,pairN,lettersN,codesN,ON,hbN,rankN,bVN,rVN,oβN,powN,sizeN,τβN,
    prodN,powN',sizeN',ρβN⟩ := inN
  obtain_dep ⟨G,gen,gb⟩ := internal_generic_l ON f onto hbN (fun eq => KP.mem_irrefl_d KN (a' 16) (eq ▸ hbN))
  obtain_dep ⟨P',de,ce,re,ke,je,ae⟩ := co_witness_root_pull_l CM CN e (@elem) (p := a' 5) (x := a' 6) (D := a' 7)
    (c := a' 8) (R := a' 9) (κ := a' 10) (J₀ := a' 11) (a := a' 12)
    (P := a' 13) (L := a' 14) (C := a' 15) wf wfN hw hwN hΩ hΩN
    zero zeroN (A := a' 3) P xP rfl rfl rfl rfl rfl rfl pair letters codes pairN lettersN codesN
  let s : Fin 4 → N.Domain := fun i => [a' 0,d'.Q,d'.F,d'.Tpos].get i
  have se (i : Fin 4) : e (s i) = [ω,d.Q,d.F,d.Tpos].get i :=
    Fin.cases rfl (Fin.cases (congrArg e qeq) (Fin.cases (congrArg e feq) (Fin.cases (congrArg e teq) fun j => j.elim0))) i
  have namesN i : Check_d N (a' 18) (s i) (t' i) := by
    let ξ : Env N 3 := ⟨fun j => [a' 18,s i,t' i].get j,fun _ => a' 16⟩
    apply (check_sat_l N ZN.1 ξ (.bound 0) (.bound 1) (.bound 2)).mp
    apply (elem (check_m (.bound 0) (.bound 1) (.bound 2)) (check_m_freeClosed _ _ _ rfl rfl rfl) ξ).mpr
    apply (check_sat_l M Z.1 (image_env_l e ξ) (.bound 0) (.bound 1) (.bound 2)).mpr
    change Check_d M b (e (s i)) (t i)
    rw [se i]
    exact names i
  let β : Formula 1 4 := co_w2_m ψ (.bound 0) (.bound 1) (.bound 2) (.bound 3)
  have cl : β.FreeClosed := co_w2_m_freeClosed ψ _ _ _ _ rfl rfl rfl rfl
  have forceN := (co_force_elem_l e Z.1 ZN.1 (@elem) β cl (a' 16) (a' 17) (a' 18) t').mpr forces
  obtain_dep ⟨j,jc,jf,ji⟩ := check_map_l ON ZN gen gb
  have w2 := co_w2_forces_l ZN ON gen gb j jc ψ t' namesN forceN
  have put := co_witness_outer_reflect_l CN d' wfN hwN hΩN zeroN P' (de.symm ▸ xDN) ψ
    pairN lettersN codesN (wfN.apply d'.η) rankN bVN rVN oβN powN sizeN τβN prodN powN' sizeN' ρβN
    ON gen j gb ji jf jc (fun hn hm proj ns u hu => w2 _ _ _ _ hn hm proj ns u hu)
  let u := co_rw_source_l (a' 0) (a' 4) (a' 5) (a' 6) P'.c P'.k.val P'.J.val P'.a.val (a' 13) (a' 14) (a' 15)
  have hΩN' : N.IsHartogsNumber J (a' 1) (a' 0) := hΩN
  have out := (kh_hmem_elem_l Z ZN e (@elem) (hΩN'.isCardinal ZN J) (a' 3) (co_witness_reflect_m ψ) u).mp put
  have eq : e ∘ u = co_rw_source_l ω z p x P.c P.k.val P.J.val P.a.val S L C := by
    dsimp only [u]
    rw [show P'.c = a' 8 from ce,show P'.k.val = a' 10 from ke,show P'.J.val = a' 11 from je,show P'.a.val = a' 12 from ae]
    funext i
    exact Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun j => j.elim0)))))))))) i
  exact eq ▸ out

end YesMetaZFC.SetTheory.Pmax
end _merged_2_WitnessForceReflection
