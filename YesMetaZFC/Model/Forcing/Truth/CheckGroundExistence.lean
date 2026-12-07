import YesMetaZFC.Model.Forcing.Truth.ClosedReading
import YesMetaZFC.Model.Forcing.Truth.CountableGeneric
import YesMetaZFC.Model.Forcing.Check.SupportBound
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 在弱地面中用实际规范名字表达某泛型扩张的真值 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SetTheory.Internal
universe u
variable {M : Structure.{u}}

/-- 规范名字的基条件与力迫条件有非零公共加强。
    因此求值只需同一滤子包含二者，无需先把弱地面的力迫加强引理推广到全 ZF。 -/
noncomputable def Check_forces_at_d {n} (B R z q : M.Domain) (φ : Formula 1 n) (v : Fin n → M.Domain) : Prop :=
  M.mem q B ∧ q ≠ z ∧ ∃ b p, M.mem b B ∧ M.mem p B ∧
    Entry_d M q b R ∧ Entry_d M q p R ∧
    ∃ t : Fin n → M.Domain, (∀ i, Check_d M b (v i) (t i)) ∧
      Forces_d M B R z φ ⟨t,fun _ => B⟩ p

noncomputable def Some_check_forces_d {n} (B R z : M.Domain) (φ : Formula 1 n) (v : Fin n → M.Domain) : Prop :=
  ∃ q, Check_forces_at_d B R z q φ v

private noncomputable def ck_args_m {n d} (b : Term d) (a t : Fin n → Term d) : List (Fin n) → Formula 1 d
  | [] => .truth
  | i :: is => .conj (check_m b (a i) (t i)) (ck_args_m b a t is)

private theorem ck_args_closed_l {n d} (b : Term d) (a t : Fin n → Term d)
    (hb : b.freeSupport = []) (ha : ∀ i, (a i).freeSupport = []) (ht : ∀ i, (t i).freeSupport = [])
    (is : List (Fin n)) : (ck_args_m b a t is).FreeClosed := by
  induction is with
  | nil => trivial
  | cons i _ ih => exact ⟨check_m_freeClosed _ _ _ hb (ha i) (ht i),ih⟩

private theorem ck_args_sat_l (ext : Extensional M) {n d} (ρ : Env M d) (b : Term d)
    (a t : Fin n → Term d) (is : List (Fin n)) :
    Formula.satisfies ρ (ck_args_m b a t is) ↔
      ∀ i ∈ is, Check_d M (b.eval ρ) ((a i).eval ρ) ((t i).eval ρ) := by
  induction is with
  | nil => simp only [ck_args_m,Formula.satisfies_truth_iff,List.not_mem_nil,forall_false,implies_true]
  | cons _ _ ih => rw [ck_args_m,Formula.satisfies_conj_iff,check_sat_l M ext,ih,List.forall_mem_cons]

noncomputable def ck_force_at_m {n d} (φ : Formula 1 n) (a : Fin n → Term d)
    (B R z b p : Term d) : Formula 1 d :=
  let t (i : Fin n) : Term (d+n) := .bound ⟨i.val,by omega⟩
  rt_exists_m n (.conj (ck_args_m (rt_lift_m n b) (fun i => rt_lift_m n (a i)) t (List.finRange n))
    (force_at_m φ t (rt_lift_m n B) (rt_lift_m n R) (rt_lift_m n z) (rt_lift_m n p)))

theorem ck_force_at_closed_l {n d} (φ : Formula 1 n) (a : Fin n → Term d) (B R z b p : Term d)
    (fc : φ.FreeClosed) (ha : ∀ i, (a i).freeSupport = []) (hB : B.freeSupport = [])
    (hR : R.freeSupport = []) (hz : z.freeSupport = []) (hb : b.freeSupport = []) (hp : p.freeSupport = []) :
    (ck_force_at_m φ a B R z b p).FreeClosed := by
  have lift {t : Term d} (h : t.freeSupport = []) : (rt_lift_m n t).freeSupport = [] := by
    simpa [rt_lift_m] using h
  apply (rt_exists_closed_l _).mpr
  exact ⟨ck_args_closed_l _ _ _ (lift hb) (fun i => lift (ha i)) (fun _ => rfl) _,
    force_at_closed_l _ _ _ _ _ _ fc (fun _ => rfl) (lift hB) (lift hR) (lift hz) (lift hp)⟩

noncomputable def some_check_forces_m {n d} (φ : Formula 1 n) (a : Fin n → Term d) (B R z : Term d) : Formula 1 d :=
  rt_bexists_m 3 B (.conj
    (.neg (Formula.extensionalEq (.bound 0) (rt_lift_m 3 z)))
    (.conj (entry_m (.bound 0) (.bound 1) (rt_lift_m 3 R))
      (.conj (entry_m (.bound 0) (.bound 2) (rt_lift_m 3 R))
        (ck_force_at_m φ (fun i => rt_lift_m 3 (a i)) (rt_lift_m 3 B) (rt_lift_m 3 R)
          (rt_lift_m 3 z) (.bound 1) (.bound 2)))))

theorem some_check_forces_closed_l {n d} (φ : Formula 1 n) (a : Fin n → Term d) (B R z : Term d)
    (fc : φ.FreeClosed) (ha : ∀ i, (a i).freeSupport = []) (hb : B.freeSupport = [])
    (hr : R.freeSupport = []) (hz : z.freeSupport = []) : (some_check_forces_m φ a B R z).FreeClosed := by
  have lift {d n} {t : Term d} (h : t.freeSupport = []) : (rt_lift_m n t).freeSupport = [] := by
    simpa [rt_lift_m] using h
  apply rt_bexists_closed_l _ _ hb
  refine ⟨(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,lift hz⟩,
    entry_m_freeClosed _ _ _ rfl rfl (lift hr),entry_m_freeClosed _ _ _ rfl rfl (lift hr),?_⟩
  exact ck_force_at_closed_l _ _ _ _ _ _ _ fc (fun i => lift (ha i)) (lift hb) (lift hr) (lift hz) rfl rfl

theorem ck_force_at_sat_l (ext : Extensional M) {n d} (ρ : Env M d) (φ : Formula 1 n)
    (fc : φ.FreeClosed) (a : Fin n → Term d) (B R z b p : Term d) :
    Formula.satisfies ρ (ck_force_at_m φ a B R z b p) ↔
      ∃ t : Fin n → M.Domain, (∀ i, Check_d M (b.eval ρ) ((a i).eval ρ) (t i)) ∧
        Forces_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) φ ⟨t,fun _ => B.eval ρ⟩ (p.eval ρ) := by
  refine (rt_exists_sat_l ρ _).trans (exists_congr fun s => ?_)
  have value (i : Fin n) : (Term.bound ⟨i.val,by omega⟩).eval (rt_push_d ρ n s) = s i :=
    rt_push_new_l ρ s i
  refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
  · simpa only [value,rt_lift_eval_l,List.mem_finRange,true_implies] using
      ck_args_sat_l ext (rt_push_d ρ n s) (rt_lift_m n b) (fun i => rt_lift_m n (a i))
        (fun i => .bound ⟨i.val,by omega⟩) (List.finRange n)
  · simpa only [value,rt_lift_eval_l] using
      force_at_anchor_sat_l ext φ fc (rt_push_d ρ n s) (fun i => .bound ⟨i.val,by omega⟩)
        (rt_lift_m n B) (rt_lift_m n R) (rt_lift_m n z) (rt_lift_m n p) (rt_lift_m n B)

theorem some_check_forces_sat_l (ext : Extensional M) {n d} (ρ : Env M d) (φ : Formula 1 n)
    (fc : φ.FreeClosed) (a : Fin n → Term d) (B R z : Term d) :
    Formula.satisfies ρ (some_check_forces_m φ a B R z) ↔
      Some_check_forces_d (B.eval ρ) (R.eval ρ) (z.eval ρ) φ (fun i => (a i).eval ρ) := by
  refine (rt_bexists_sat_l ρ B _).trans ?_
  have body (v : Fin 3 → M.Domain) :
      Formula.satisfies (rt_push_d ρ 3 v)
        (.conj (.neg (Formula.extensionalEq (.bound 0) (rt_lift_m 3 z)))
          (.conj (entry_m (.bound 0) (.bound 1) (rt_lift_m 3 R))
            (.conj (entry_m (.bound 0) (.bound 2) (rt_lift_m 3 R))
              (ck_force_at_m φ (fun i => rt_lift_m 3 (a i)) (rt_lift_m 3 B) (rt_lift_m 3 R)
                (rt_lift_m 3 z) (.bound 1) (.bound 2))))) ↔
      v 0 ≠ z.eval ρ ∧ Entry_d M (v 0) (v 1) (R.eval ρ) ∧ Entry_d M (v 0) (v 2) (R.eval ρ) ∧
        ∃ t : Fin n → M.Domain, (∀ i, Check_d M (v 1) ((a i).eval ρ) (t i)) ∧
          Forces_d M (B.eval ρ) (R.eval ρ) (z.eval ρ) φ ⟨t,fun _ => B.eval ρ⟩ (v 2) := by
    simp only [Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq ext,
      entry_sat_l M ext,ck_force_at_sat_l ext _ φ fc,rt_lift_eval_l]
    rfl
  constructor
  · rintro ⟨v,hv,h⟩
    obtain_dep ⟨qn,qb,qp,h⟩ := (body v).mp h
    exact_pack ⟨v 0,hv 0,qn,v 1,v 2,hv 1,hv 2,qb,qp,h⟩
  · rintro ⟨q,hq,qn,b,p,hb,hp,qb,qp,h⟩
    let v (i : Fin 3) : M.Domain := [q,b,p].get i
    exact ⟨v,fun i => Fin.cases hq (Fin.cases hb (Fin.cases hp (fun i => Fin.elim0 i))) i,
      (body v).mpr ⟨qn,qb,qp,h⟩⟩

/-- 在同一个真实泛型内，检查参数正文的真值对应滤子实际接受的公共加强。 -/
theorem check_forces_generic_l {B R z : M.Domain} (O : Cond_order_d M B R z)
    (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) (empty : ∃ t, Name_d M B t) {n}
    (φ : Formula 1 n) (fc : φ.FreeClosed) (v : Fin n → M.Domain)
    {U : M.Domain → Prop} (g : Generic_d M B R z U)
    (e : M.Domain → (ext_structure_l (name_domain_l M wf (ground_setlike_l M) B empty) U).Domain)
    (emap : ∀ a, (e a).val = ground_map_l M wf a) :
    (∃ q, U q ∧ Check_forces_at_d B R z q φ v) ↔ Formula.satisfies ⟨e ∘ v,fun _ => e B⟩ φ := by
  let N := name_domain_l M wf (ground_setlike_l M) B empty
  have ind : Mem_ind_d M := fun _ _ hs a => wf.induction a hs
  have read {b : M.Domain} (hb : M.mem b B) (gb : U b) (t : Fin n → M.Domain)
      (checks : ∀ i, Check_d M b (v i) (t i)) :
      (∃ p, U p ∧ Forces_d M B R z φ ⟨t,fun _ => B⟩ p) ↔
        Formula.satisfies ⟨e ∘ v,fun _ => e B⟩ φ := by
    obtain_dep ⟨s,hs,_,_⟩ := check_weak_l M kp sep ind hb B
    let σ : Env M n := ⟨t,fun _ => s⟩
    let η : Env (ext_structure_l N U) n := ⟨e ∘ v,fun _ => e B⟩
    have values : Val_env_d (E := ext_structure_l N U) (fun t x => Val_d M B U t x.val) σ η := by
      intro a
      cases a with
      | bound i => exact (emap (v i)).symm ▸ check_ground_val_l M kp sep wf hb gb (checks i)
      | free i => exact (emap B).symm ▸ check_ground_val_l M kp sep wf hb gb hs
    refine (exists_congr fun p => and_congr_right fun _ => forces_env_l kp.1 φ fc
      ⟨t,fun _ => B⟩ σ (fun _ => rfl) p).trans ?_
    exact (val_formula_eval_l O kp sep g wf (ground_setlike_l M) empty φ fc σ η values).2
  constructor
  · rintro ⟨q,qU,_,_,b,p,hb,hp,qb,qp,t,checks,forced⟩
    have bU := g.upward q b qU hb qb
    have pU := g.upward q p qU hp qp
    exact (read hb bU t checks).mp ⟨p,pU,forced⟩
  · intro truth
    obtain_dep ⟨b,bU⟩ := g.inhabited
    have hb := (g.proper b bU).1
    obtain_dep ⟨t,checks⟩ := Classical.axiomOfChoice (fun i : Fin n =>
      (check_weak_l M kp sep ind hb (v i)).imp fun _ h => h.1)
    obtain_dep ⟨p,pU,forced⟩ := (read hb bU t checks).mpr truth
    obtain_dep ⟨q,qU,qb,qp⟩ := g.directed b p bU pU
    have hq := g.proper q qU
    exact_pack ⟨q,qU,hq.1,hq.2,b,p,hb,(g.proper p pU).1,qb,qp,t,checks,forced⟩

/-- 在可数弱地面上，从见证的非零条件实际构造泛型。 -/
theorem some_check_forces_l {B R z : M.Domain} (O : Cond_order_d M B R z)
    (enumerate : Nat → M.Domain) (onto : Function.Surjective enumerate)
    (kp : M.Models KP) (sep : Sep_schema_d M)
    (wf : _root_.WellFounded M.mem) (empty : ∃ t, Name_d M B t) {n}
    (φ : Formula 1 n) (fc : φ.FreeClosed) (v : Fin n → M.Domain) :
    let N := name_domain_l M wf (ground_setlike_l M) B empty
    Some_check_forces_d B R z φ v ↔
      ∃ U, Generic_d M B R z U ∧
        ∃ e : M.Domain → (ext_structure_l N U).Domain,
          (∀ a, (e a).val = ground_map_l M wf a) ∧
          Formula.satisfies ⟨e ∘ v,fun _ => e B⟩ φ := by
  let N := name_domain_l M wf (ground_setlike_l M) B empty
  constructor
  · rintro ⟨q,hq⟩
    obtain_dep ⟨U,g,qU⟩ := internal_generic_l O enumerate onto hq.1 hq.2.1
    have ind : Mem_ind_d M := fun _ _ hs a => wf.induction a hs
    have old a : Ext_l N U (ground_map_l M wf a) := by
      obtain_dep ⟨s,hs,_,_⟩ := check_weak_l M kp sep ind hq.1 a
      exact (ext_iff_l M wf (ground_setlike_l M) B empty U _).mpr
        ⟨s,check_ground_val_l M kp sep wf hq.1 qU hs⟩
    let e (a : M.Domain) : (ext_structure_l N U).Domain := ⟨ground_map_l M wf a,old a⟩
    exact ⟨U,g,e,fun _ => rfl,(check_forces_generic_l O kp sep wf empty φ fc v g e (fun _ => rfl)).mp
      ⟨q,qU,hq⟩⟩
  · rintro ⟨U,g,e,emap,truth⟩
    obtain_dep ⟨q,_,hq⟩ := (check_forces_generic_l O kp sep wf empty φ fc v g e emap).mpr truth
    exact ⟨q,hq⟩

end YesMetaZFC.Model.Forcing.Internal
