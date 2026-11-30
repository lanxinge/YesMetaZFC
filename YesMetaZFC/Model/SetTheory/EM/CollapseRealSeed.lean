import YesMetaZFC.Model.SetTheory.EM.RealizationCollapse
import YesMetaZFC.SetTheory.InnerModel.Relative.RealSeed
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthImage
import YesMetaZFC.SetTheory.InnerModel.ProofCode.Syntax

/-! # 实际项模型的坍塌固定完整实数种子 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Relative Descriptive
universe u
variable {M : Structure.{u}}

/-- 只用已证明的初等性把唯一值拉入实际嵌入的像。 -/
private theorem er_unique_l (z : M.Models ZF) {C X k : M.Domain}
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (kf : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    {n} (φ : UnarySchema n) (p : Fin n → (rt_model_l X nx).Domain)
    (cover : ∀ j, ∃ a, Rd_entry_d a (p j).val k) (x : (rt_model_l X nx).Domain)
    (unique : ∀ y, φ.denote ⟨p,fun _ => x⟩ y ↔ y = x) : ∃ a, Rd_entry_d a x.val k := by
  obtain ⟨a,ha⟩ := wt_collect_l cover
  obtain ⟨c⟩ := (rt_model_l C nc).nonempty
  let ρ : Env (rt_model_l C nc) n := ⟨fun j => ⟨a j,kf.input_mem_of_pairMember (ha j)⟩,fun _ => c⟩
  let τ : Env (rt_model_l X nx) n := ⟨p,fun _ => x⟩
  have h : Formula.satisfies τ (.existsE φ.code.erase) :=
    (Formula.satisfies_exists_iff τ _).mpr ⟨x,(UnarySchema.denote_iff φ τ x).mp ((unique x).mpr rfl)⟩
  obtain ⟨b,bh⟩ := (Formula.satisfies_exists_iff ρ φ.code.erase).mp ((elem (.existsE φ.code.erase) φ.code.closed ρ τ ha).mpr h)
  obtain ⟨y,hy,by₀⟩ := kf.2.2 b.val b.property
  have eu := (unique ⟨y,hy⟩).mp ((UnarySchema.denote_iff φ τ ⟨y,hy⟩).mpr
    ((elem φ.code.erase φ.code.closed (ρ.push b) (τ.push ⟨y,hy⟩)
      (Fin.cases by₀ ha)).mp bh))
  exact ⟨b.val,congrArg Subtype.val eu ▸ by₀⟩

/-- 实数生成元、其函数图和自然数成分全在同一个取值像中。因而坍塌逐点固定 TC({B})，
    也固定这个传递种子集合本身。 -/
theorem er_real_seed_value_l (z : M.Models ZF) {ω B S C X k : M.Domain}
    (tc : Tc_d B S) (hw : M.IsOmega ω) (realFn : ∀ x, M.mem x B → Fn0_d ω ω x)
    (tr : M.TransitiveSet X) (trC : M.TransitiveSet C) (ωX : M.mem ω X) (BX : M.mem B X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (standard : ∀ n, M.mem n ω → ∃ j, Num_d j n)
    (reals : ∀ x, M.mem x B → ∃ a, Rd_entry_d a x k) (base : ∃ a, Rd_entry_d a B k)
    (nonempty : ∃ x, M.mem x B) :
    Rd_entry_d S S k ∧ ∀ x, M.mem x S → Rd_entry_d x x k := by
  let I := kp_pair_l (ZF.modelsKP z)
  let N := rt_model_l X nx
  let w : N.Domain := ⟨ω,ωX⟩
  let b : N.Domain := ⟨B,BX⟩
  let J := kp_pair_l (ZF.modelsKP zX)
  let P (x : M.Domain) := ∃ a, Rd_entry_d a x k
  have pull {n} (φ : UnarySchema n) (p : Fin n → N.Domain) (cover : ∀ j, P (p j).val)
      (x : N.Domain) (unique : ∀ y, φ.denote ⟨p,fun _ => x⟩ y ↔ y = x) : P x.val :=
    er_unique_l z kf.1 elem φ p cover x unique
  have nat x (hx : M.mem x ω) : P x := by
    obtain ⟨n,hn⟩ := standard x hx
    let ψ : UnarySchema 0 := { code := closedₛ[pc_num_closed_l n .newest rfl] pc_num_m n .newest }
    let y : N.Domain := ⟨x,tr ω ωX x hx⟩
    refine pull ψ Fin.elim0 (fun j => Fin.elim0 j) y (fun v => ?_)
    apply (UnarySchema.read_open _ _ (⟨Fin.elim0,fun _ => y⟩ : Env N 0) v).trans
    exact (rt_model_delta_l tr nx (pc_num_delta_l n (.newest : Term 1)) ((⟨Fin.elim0,fun _ => y⟩ : Env N 0).push v)).trans
      ((pc_num_sat_l z.1 n _ .newest).trans ⟨fun h => Subtype.ext (num_unique_l z.1 h hn),fun e => e.symm ▸ hn⟩)
  have pair {a d p : M.Domain} (ha : M.mem a X) (hd : M.mem d X) (hp : M.mem p X)
      (h : Pair_d M p a d) (pa : P a) (pd : P d) : P p := by
    let v : N.Domain := ⟨p,hp⟩
    let u : Fin 2 → N.Domain := Fin.cases ⟨a,ha⟩ (fun _ => ⟨d,hd⟩)
    let ψ : UnarySchema 2 := { code := closedₛ pair0_m .newest (.bound 1) (.bound 2) }
    refine pull ψ u (Fin.cases pa (fun _ => pd)) v (fun y => ?_)
    apply (UnarySchema.read_open _ _ (⟨u,fun _ => v⟩ : Env N 2) y).trans
    exact (rt_model_delta_l tr nx (pair0_delta_l (.newest : Term 3) (.bound 1) (.bound 2))
      ((⟨u,fun _ => v⟩ : Env N 2).push y)).trans ((pair0_sat_l z.1 _ .newest (.bound 1) (.bound 2)).trans
        ⟨fun h' => Subtype.ext (z.1.eq_of_same_members y.val p (fun x => (h' x).trans (h x).symm)),fun e => e.symm ▸ h⟩)
  have kpairs {a d p : M.Domain} (ha : M.mem a X) (hd : M.mem d X) (hp : M.mem p X)
      (h : KPair_d M p a d) (pa : P a) (pd : P d) : P p := by
    obtain ⟨s,t,hs,ht,hp'⟩ := h
    have sX := tr p hp s ((hp' s).mpr (Or.inl rfl))
    have tX := tr p hp t ((hp' t).mpr (Or.inr rfl))
    exact pair sX tX hp hp' (pair ha ha sX (fun x => (hs x).trans ⟨Or.inl,fun h => h.elim id id⟩) pa pa)
      (pair ha hd tX ht pa pd)
  have all x (hx : M.mem x S) : P x := by
    have path := (tc_real_reach_l z hw realFn tc x).mp hx
    simp only [tc_real_reach_d] at path
    rcases path with rfl | ⟨r,hr,rfl | ⟨p,hp,rfl | ⟨q,hq,rfl | ⟨d,hd,rfl⟩⟩⟩⟩
    · exact base
    · exact reals _ hr
    · obtain ⟨i,hi,j,hj,ij⟩ := (realFn r hr).1 x hp
      exact kpairs (tr ω ωX i hi) (tr ω ωX j hj) (tr r (tr B BX r hr) x hp) ij (nat i hi) (nat j hj)
    · obtain ⟨i,hi,j,hj,s,t,hs,ht,hst⟩ := (realFn r hr).1 p hp
      have hxX := tr p (tr r (tr B BX r hr) p hp) x hq
      rcases (hst x).mp hq with rfl | rfl
      · exact pair (tr ω ωX i hi) (tr ω ωX i hi) hxX
          (fun x => (hs x).trans ⟨Or.inl,fun h => h.elim id id⟩) (nat i hi) (nat i hi)
      · exact pair (tr ω ωX i hi) (tr ω ωX j hj) hxX ht (nat i hi) (nat j hj)
    · obtain ⟨i,hi,j,hj,ij⟩ := (realFn r hr).1 p hp
      exact ((kpair_union_l M ij x).mp ⟨q,hq,hd⟩).elim (fun e => nat x (e.symm ▸ hi)) (fun e => nat x (e.symm ▸ hj))
  obtain ⟨s,ts⟩ := ZF.tc_exists_l J zX b
  let e : N.Domain → M.Domain := Subtype.val
  have full (a : N.Domain) y : M.mem y (e a) ↔ ∃ t : N.Domain, N.mem t a ∧ e t = y :=
    ⟨fun hy => ⟨⟨y,tr a.val a.property y hy⟩,hy,rfl⟩,fun ⟨t,ht,eq⟩ => eq ▸ ht⟩
  have ow := rt_omega_l tr nx z.1 w hw
  have realN r (hr : N.mem r b) : Fn0_d (M := N) w w r := (rt_fn_l tr nx z.1 w w r).mpr (realFn r.val hr)
  have ne : ∃ x, N.mem x b := nonempty.elim fun r hr => ⟨⟨r,tr B BX r hr⟩,hr⟩
  have same := tc_unique_l z.1 tc (real_tc_image_l (ZF.modelsKP zX) z.1 e (fun _ _ eq => Subtype.ext eq) full
    (ow.transitive (ZF.modelsKP zX)) realN ne ts)
  have lead : P S := same.symm ▸ pull ({ code := closedₛ tc_m (.bound 1) .newest } : UnarySchema 1)
    (fun _ => b) (fun _ => base) s (fun y => by
      simp only [schema_read]
      exact (tc_sat_l ..).trans ⟨fun h => tc_unique_l zX.1 h ts,fun e => e.symm ▸ ts⟩)
  obtain ⟨T,insert⟩ := KP.exists_insert (ZF.modelsKP z) S S
  have tT : M.TransitiveSet T := fun x hx y hy => (insert y).mpr (Or.inl (((insert x).mp hx).elim
    (fun h => tc.1 x h y hy) (fun eq => eq ▸ hy)))
  have fixed := (mem_embedding_fixed_l z trC kf km tT (fun x hx => ((insert x).mp hx).elim (all x)
    (fun eq => eq.symm ▸ lead))).2
  exact ⟨fixed S ((insert S).mpr (Or.inr rfl)),fun x hx => fixed x ((insert x).mpr (Or.inl hx))⟩

theorem er_real_seed_l (z : M.Models ZF) {ω B S C X k : M.Domain}
    (tc : Tc_d B S) (hw : M.IsOmega ω) (realFn : ∀ x, M.mem x B → Fn0_d ω ω x)
    (tr : M.TransitiveSet X) (trC : M.TransitiveSet C) (ωX : M.mem ω X) (BX : M.mem B X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zX : (rt_model_l X nx).Models ZF)
    (space : Baire_d (kp_pair_l (ZF.modelsKP zX)) (⟨ω,ωX⟩ : (rt_model_l X nx).Domain) ⟨B,BX⟩)
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (standard : ∀ n, M.mem n ω → ∃ j, Num_d j n)
    (reals : ∀ x, M.mem x B → ∃ a, Rd_entry_d a x k) :
    Rd_entry_d S S k ∧ ∀ x, M.mem x S → Rd_entry_d x x k := by
  let N := rt_model_l X nx
  let w : N.Domain := ⟨ω,ωX⟩
  let b : N.Domain := ⟨B,BX⟩
  let J := kp_pair_l (ZF.modelsKP zX)
  have omega : ∃ a, Rd_entry_d a ω k := er_unique_l z kf.1 elem { code := closedₛ Formula.isOmega .newest }
    Fin.elim0 (fun j => Fin.elim0 j) w (fun y => by
      simp only [schema_read]
      exact (Formula.satisfies_isOmega_iff ..).trans ⟨fun h => zX.1.eq_of_same_members y w
          (fun t => ⟨h.2 w space.1.1 t,space.1.2 y h.1 t⟩),fun e => e.symm ▸ space.1⟩)
  have base : ∃ a, Rd_entry_d a B k := er_unique_l z kf.1 elem
    ({ code := closedₛ Formula.isFunctionSpace kpair_convention_l .newest (.bound 1) (.bound 1) } : UnarySchema 1)
    (fun _ => w) (fun _ => omega) b (fun y => by
      simp only [schema_read]
      exact (Formula.satisfies_isFunctionSpace_iff J zX.1 ..).trans ⟨fun h => zX.1.eq_of_same_members y b
          (fun x => (h x).trans (space.2 x).symm),fun e => e.symm ▸ space.2⟩)
  obtain ⟨r,hr⟩ := ZF.exists_identityBijection zX J w
  exact er_real_seed_value_l z tc hw realFn tr trC ωX BX zX kf km elem standard reals base
    ⟨r.val,(space.2 r).mpr hr.1.1⟩

/-- 单点基集由原实数生成元唯一恢复，再固定整个原传递种子。 -/
theorem er_singleton_seed_l (z : M.Models ZF) {ω x B S C X k : M.Domain}
    (tc : Tc_d B S) (hw : M.IsOmega ω) (real : Fn0_d ω ω x) (single : ∀ y, M.mem y B ↔ y = x)
    (tr : M.TransitiveSet X) (trC : M.TransitiveSet C) (ωX : M.mem ω X) (BX : M.mem B X)
    {nc : Nonempty {x // M.mem x C}} {nx : Nonempty {x // M.mem x X}}
    (zX : (rt_model_l X nx).Models ZF)
    (kf : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) k C X)
    (km : ∀ a b x y, Rd_entry_d a x k → Rd_entry_d b y k → (M.mem a b ↔ M.mem x y))
    (elem : ∀ {n} (φ : Formula 1 n), φ.FreeClosed → ∀ (ρ : Env (rt_model_l C nc) n) (τ : Env (rt_model_l X nx) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (τ.bound i).val k) → (Formula.satisfies ρ φ ↔ Formula.satisfies τ φ))
    (standard : ∀ n, M.mem n ω → ∃ j, Num_d j n) (value : ∃ a, Rd_entry_d a x k) :
    Rd_entry_d S S k ∧ ∀ x, M.mem x S → Rd_entry_d x x k := by
  let N := rt_model_l X nx
  have xB := (single x).mpr rfl
  let a : N.Domain := ⟨x,tr B BX x xB⟩
  let b : N.Domain := ⟨B,BX⟩
  have one (y : N.Domain) : N.mem y b ↔ y = a := (single y.val).trans
    ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩
  have base : ∃ a, Rd_entry_d a B k := er_unique_l z kf.1 elem
    ({code := closedₛ pair0_m .newest (.bound 1) (.bound 1)} : UnarySchema 1) (fun _ => a) (fun _ => value) b
    (fun y => readₛ ja_singleton_parameter_l zX.1 one (fun _ => b) y)
  exact er_real_seed_value_l z tc hw (fun y hy => (single y).mp hy ▸ real) tr trC ωX BX zX kf km elem standard
    (fun y hy => (single y).mp hy ▸ value) base ⟨x,xB⟩

end YesMetaZFC.SetTheory.Internal
