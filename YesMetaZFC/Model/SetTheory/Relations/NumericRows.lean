import YesMetaZFC.Model.SetTheory.Relations.NumericFormula
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded
import YesMetaZFC.Model.Forcing.Ground.Collapse

/-! # 数字查询的实际赋值域和真值表 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Model.Forcing.Internal
universe u v
variable {M : Structure.{u}}

noncomputable abbrev nr_eval_d {n} (ω D R : M.Domain) (φ : Nr_formula n) (e : Rt_env ω n) : Prop :=
  φ.denote (fun x => M.mem x ω) (fun x => M.mem x D) (fun x y => Rd_entry_d x y R)
    (fun i => (e i.castSucc).val)

noncomputable abbrev Nr_true_d {n} (ω D R : M.Domain) (φ : Nr_formula n) (T : M.Domain) : Prop :=
  Rt_table_d (n := n) ω (nr_eval_d ω D R φ) T

theorem Nr_true_d.read_l {n} {ω D R T p : M.Domain} {φ : Nr_formula n}
    (h : Nr_true_d ω D R φ T) (e : Rt_env ω n) (c : Rt_tuple_d (fun i => (e i).val) p) :
    M.mem p T ↔ nr_eval_d ω D R φ e :=
  ⟨fun hp => ((h p).mp hp).elim fun _ ⟨c',hf⟩ => rt_env_inj_l c' c ▸ hf,fun he => (h p).mpr ⟨e,c,he⟩⟩

theorem nr_eval_ex_l {n} (ω : M.Domain) (D : M.Domain → Prop) (R : M.Domain → M.Domain → Prop)
    (φ : Nr_formula (n+1)) (e : Rt_env ω n) :
    (Nr_formula.ex φ).denote (fun y => M.mem y ω) D R (fun i => (e i.castSucc).val) ↔
      ∃ x : {x : M.Domain // M.mem x ω},
        φ.denote (fun y => M.mem y ω) D R (fun i =>
          (Fin.cases (motive := fun _ => {y : M.Domain // M.mem y ω}) x e i.castSucc).val) := by
  have push (x : {x : M.Domain // M.mem x ω}) :
      (fun i : Fin (n+1) => (Fin.cases (motive := fun _ => {y : M.Domain // M.mem y ω}) x e i.castSucc).val) =
        Fin.cases x.val (fun i => (e i.castSucc).val) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · have eq : j.succ.castSucc = j.castSucc.succ := Fin.ext rfl
      simp only [eq,Fin.cases_succ]
  have value (x : {x : M.Domain // M.mem x ω}) := Iff.of_eq
    (congrArg (φ.denote (fun y => M.mem y ω) D R) (push x))
  exact ⟨fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,(value ⟨x,hx⟩).mpr h⟩,
    fun ⟨x,h⟩ => ⟨x.val,x.property,(value x).mp h⟩⟩

/-- 第 n 层的 n 个实参附一个任意尾坐标，复用原右嵌套元组。
    第二族矩形用于给每行一个数字见证。 -/
structure Nr_grid_d (ω : M.Domain) (X Y : Nat → M.Domain) : Prop where
  start : X 0 = ω
  step : ∀ n p, M.mem p (X (n+1)) ↔
    ∃ x, M.mem x ω ∧ ∃ q, M.mem q (X n) ∧ KPair_d M p x q
  witness : ∀ n p, M.mem p (Y n) ↔
    ∃ q, M.mem q (X n) ∧ ∃ x, M.mem x ω ∧ KPair_d M p q x

theorem nr_grid_exists_l (kp : M.Models KP) (ω : M.Domain) : ∃ X Y, Nr_grid_d ω X Y := by
  obtain_dep ⟨next,hnext⟩ := Classical.axiomOfChoice (fun q => KP.kprod_exists_l kp ω q)
  let X : Nat → M.Domain := Nat.rec ω (fun _ q => next q)
  obtain_dep ⟨Y,hY⟩ := Classical.axiomOfChoice (fun n : Nat => KP.kprod_exists_l kp (X n) ω)
  exact ⟨X,Y,rfl,fun n => hnext (X n),hY⟩

theorem Nr_grid_d.image_l {N : Structure.{v}} (ext : Extensional M) (ext' : Extensional N)
    (pair : ∀ a b, ∃ p, Pair_d M p a b) (pair' : ∀ a b, ∃ p, Pair_d N p a b)
    (j : M.Domain → N.Domain) (inj : Function.Injective j)
    (full : ∀ a y, N.mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    {ω : M.Domain} {X Y : Nat → M.Domain} (g : Nr_grid_d ω X Y) :
    Nr_grid_d (j ω) (j ∘ X) (j ∘ Y) := by
  have move {P A B} (prod : M.IsCartesianProduct (kpair_interpretation_l M ext pair) P A B) :=
    image_product_l (hEN := ext') (hPN := pair') j inj full prod
  exact ⟨congrArg j g.start,fun n => move (g.step n),fun n => move (g.witness n)⟩

theorem Nr_grid_d.rows_l {ω : M.Domain} {X Y : Nat → M.Domain} (g : Nr_grid_d ω X Y) (n : Nat) :
    Rt_table_d (n := n) ω (fun _ => True) (X n) := by
  induction n with
  | zero =>
    intro p
    rw [g.start]
    exact ⟨fun hp => ⟨fun _ => ⟨p,hp⟩,rfl,trivial⟩,
      fun ⟨e,he,_⟩ => (show p = (e 0).val from he) ▸ (e 0).property⟩
  | succ n ih =>
    intro p
    refine (g.step n p).trans ⟨?_,?_⟩
    · rintro ⟨a,ha,q,hq,c⟩
      obtain_dep ⟨e,he,_⟩ := (ih q).mp hq
      let f : Rt_env ω (n+1) := Fin.cases ⟨a,ha⟩ e
      exact ⟨f,⟨q,c,he⟩,trivial⟩
    · rintro ⟨e,⟨q,c,he⟩,_⟩
      exact ⟨(e 0).val,(e 0).property,q,(ih q).mpr ⟨fun i => e i.succ,he,trivial⟩,c⟩

theorem Nr_grid_d.row_exists_l (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω : M.Domain} {X Y : Nat → M.Domain} (g : Nr_grid_d ω X Y)
    {n} (e : Rt_env ω n) : ∃ p, M.mem p (X n) ∧ Rt_tuple_d (fun i => (e i).val) p := by
  induction n with
  | zero => exact ⟨(e 0).val,g.start.symm ▸ (e 0).property,rfl⟩
  | succ n ih =>
    obtain_dep ⟨q,hq,c⟩ := ih (fun i => e i.succ)
    obtain_dep ⟨p,d⟩ := pair (e 0).val q
    exact ⟨p,(g.step n p).mpr ⟨(e 0).val,(e 0).property,q,hq,d⟩,q,d,c⟩

noncomputable def Nr_op.form_m {d} (b : Nr_op) (φ ψ : Formula 1 d) : Formula 1 d :=
  match b with
  | .conj => .conj φ ψ
  | .disj => .disj φ ψ
  | .imp => .imp φ ψ
  | .iff => .iff φ ψ

theorem Nr_op.form_delta_l {d} (b : Nr_op) {φ ψ : Formula 1 d}
    (h : φ.IsDelta0) (k : ψ.IsDelta0) : (b.form_m φ ψ).IsDelta0 := by
  cases b
  · exact .conj h k
  · exact .disj h k
  · exact .imp h k
  · exact .iff h k

theorem Nr_op.form_closed_l {d} (b : Nr_op) {φ ψ : Formula 1 d}
    (h : φ.FreeClosed) (k : ψ.FreeClosed) : (b.form_m φ ψ).FreeClosed := by
  cases b <;> exact ⟨h,k⟩

theorem Nr_op.form_sat_l {d} (b : Nr_op) (ρ : Env M d) (φ ψ : Formula 1 d) :
    Formula.satisfies ρ (b.form_m φ ψ) ↔ b.denote (Formula.satisfies ρ φ) (Formula.satisfies ρ ψ) := by
  cases b
  · exact Formula.satisfies_conj_iff ..
  · exact Formula.satisfies_disj_iff ..
  · exact Formula.satisfies_imp_iff ..
  · exact Formula.satisfies_iff_iff ..

private noncomputable def nr_native_m {d} : {n : Nat} → Nr_formula n →
    (ω D R : Term d) → (Fin n → Term d) → Formula 1 d
  | _, .bot, _, _, _, _ => .falsum
  | _, .dom i, _, D, _, e => .mem (e i) D
  | _, .edge i j, _, _, R, e => rd_entry0_m (e i) (e j) R
  | _, .neg φ, ω, D, R, e => .neg (nr_native_m φ ω D R e)
  | _, .bin b φ ψ, ω, D, R, e => b.form_m (nr_native_m φ ω D R e) (nr_native_m ψ ω D R e)
  | _, .ex φ, ω, D, R, e => Formula.existsMem ω
      (nr_native_m φ ω.weaken D.weaken R.weaken (Fin.cases .newest (fun i => (e i).weaken)))

private theorem nr_native_delta_l {d n} (φ : Nr_formula n) (ω D R : Term d) (e : Fin n → Term d) :
    (nr_native_m φ ω D R e).IsDelta0 := by
  induction φ generalizing d with
  | bot => exact .falsum
  | dom => exact .mem ..
  | edge => exact rd_entry0_delta_l ..
  | neg _ ih => exact .neg (ih ..)
  | bin b _ _ ih jh => exact b.form_delta_l (ih ..) (jh ..)
  | ex _ ih => exact .existsMem _ (ih ..)

private theorem nr_native_closed_l {d n} (φ : Nr_formula n) (ω D R : Term d) (e : Fin n → Term d)
    (hω : ω.freeSupport = []) (hD : D.freeSupport = []) (hR : R.freeSupport = [])
    (he : ∀ i, (e i).freeSupport = []) : (nr_native_m φ ω D R e).FreeClosed := by
  induction φ generalizing d with
  | bot => exact True.intro
  | dom i => exact ⟨he i,hD⟩
  | edge i j => exact rd_entry0_m_freeClosed _ _ _ (he i) (he j) hR
  | neg _ ih => exact ih ω D R e hω hD hR he
  | bin b _ _ ih jh => exact b.form_closed_l (ih ω D R e hω hD hR he) (jh ω D R e hω hD hR he)
  | ex _ ih =>
    refine ⟨⟨rfl,by simpa using hω⟩,ih _ _ _ _ (by simpa using hω)
      (by simpa using hD) (by simpa using hR) ?_⟩
    exact Fin.cases rfl (fun i => by simpa using he i)

private theorem nr_native_sat_l (ext : Extensional M) {d n} (φ : Nr_formula n)
    (ρ : Env M d) (ω D R : Term d) (e : Fin n → Term d) :
    Formula.satisfies ρ (nr_native_m φ ω D R e) ↔
      φ.denote (fun x => M.mem x (ω.eval ρ)) (fun x => M.mem x (D.eval ρ))
        (fun x y => Rd_entry_d x y (R.eval ρ)) (fun i => (e i).eval ρ) := by
  induction φ generalizing d with
  | bot => exact Formula.satisfies_falsum_iff ..
  | dom => exact Formula.satisfies_mem_iff ..
  | edge => exact rd_entry0_sat_l ext ..
  | neg _ ih => exact (Formula.satisfies_neg_iff ..).trans (not_congr (ih ..))
  | bin b φ ψ ih jh =>
    refine (b.form_sat_l ..).trans ?_
    rw [ih ρ ω D R e,jh ρ ω D R e]
    rfl
  | ex φ ih =>
    let v : Fin (_+1) → Term (d+1) := Fin.cases .newest (fun i => (e i).weaken)
    refine (Formula.satisfies_existsMem_iff ..).trans (exists_congr fun x => and_congr_right fun _ => ?_)
    have eq : (fun i => (v i).eval (ρ.push x)) = Fin.cases x (fun i => (e i).eval ρ) := by
      funext i
      refine Fin.cases ?_ (fun _ => ?_) i
      · rfl
      · simp only [v,Fin.cases_succ,Definitional.Term.eval_weaken]
    simpa only [Definitional.Term.eval_weaken,eq] using ih (ρ.push x) ω.weaken D.weaken R.weaken v

/-- 有界分离在旧赋值域上形成固定查询公式的整张真值表。 -/
theorem nr_truth_table_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {ω D R : M.Domain} {X Y : Nat → M.Domain} (grid : Nr_grid_d ω X Y)
    {n} (φ : Nr_formula n) :
    ∃ T, Nr_true_d ω D R φ T := by
  let ρ : Env M 3 := ⟨fun i => [ω,D,R].get i,fun _ => ω⟩
  let v (i : Fin (n+1)) : Term (4+(n+1)) := .bound ⟨i.val,by omega⟩
  let w : Term 4 := .bound 1
  let d : Term 4 := .bound 2
  let r : Term 4 := .bound 3
  let ψ := nr_native_m φ (rt_lift_m (n+1) w) (rt_lift_m (n+1) d) (rt_lift_m (n+1) r)
    (fun i => v i.castSucc)
  let χ : Delta0UnarySchema 3 := {
    code := closedₛ[rt_bexists_closed_l _ _ rfl
      ⟨rt_tuple0_closed_l _ _ (fun _ => rfl) rfl,nr_native_closed_l φ _ _ _ _ rfl rfl rfl (fun _ => rfl)⟩] rt_bexists_m (n+1) w (.conj (rt_tuple0_m v (rt_lift_m (n+1) .newest)) ψ)
    delta0 := deltaₛ rt_bexists_delta_l _ (.conj (rt_tuple0_delta_l ..) (nr_native_delta_l ..)) }
  have read p : χ.toUnarySchema.denote ρ p ↔ ∃ e : Rt_env ω n,
      Rt_tuple_d (fun i => (e i).val) p ∧
        φ.denote (fun x => M.mem x ω) (fun x => M.mem x D) (fun x y => Rd_entry_d x y R)
          (fun i => (e i.castSucc).val) := by
    have ww : w.eval (ρ.push p) = ω := rfl
    have dd : d.eval (ρ.push p) = D := rfl
    have rr : r.eval (ρ.push p) = R := rfl
    have coord (a : Fin (n+1) → M.Domain) i : (v i).eval (rt_push_d (ρ.push p) (n+1) a) = a i :=
      rt_push_new_l (ρ.push p) a i
    have body (a : Fin (n+1) → M.Domain) :
        Formula.satisfies (rt_push_d (ρ.push p) (n+1) a)
          (.conj (rt_tuple0_m v (rt_lift_m (n+1) .newest)) ψ) ↔
        Rt_tuple_d a p ∧ φ.denote (fun x => M.mem x ω) (fun x => M.mem x D)
          (fun x y => Rd_entry_d x y R) (fun i => a i.castSucc) := by
      refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
      · exact (rt_tuple0_sat_l ext ..).trans (by simp only [coord,rt_lift_eval_l]; rfl)
      · have h := nr_native_sat_l ext φ (rt_push_d (ρ.push p) (n+1) a)
          (rt_lift_m (n+1) w) (rt_lift_m (n+1) d) (rt_lift_m (n+1) r)
          (fun i => v i.castSucc)
        simpa only [coord,rt_lift_eval_l,ww,dd,rr] using h
    apply (UnarySchema.read_open _ _ ρ p).trans
    refine (rt_bexists_sat_l (ρ.push p) w _).trans ⟨?_,?_⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨fun i => ⟨a i,ha i⟩,(body a).mp h⟩
    · rintro ⟨e,h⟩
      exact ⟨fun i => (e i).val,fun i => (e i).property,(body _).mpr h⟩
  obtain_dep ⟨T,hT⟩ := sep χ ρ (X n)
  refine ⟨T,fun p => (hT p).trans ((and_congr_right fun _ => read p).trans ?_)⟩
  exact ⟨And.right,fun h => ⟨(grid.rows_l n p).mpr (h.elim fun e he => ⟨e,he.1,trivial⟩),h⟩⟩

end YesMetaZFC.SetTheory.Internal
