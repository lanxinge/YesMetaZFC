import YesMetaZFC.SetTheory.Descriptive.Analytic.ForbiddenPrefix
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordBounded

/-! # 把有限查读的失败条件分离成实际禁止词 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

noncomputable def Af_reject_d {n m} (U : M.Domain) (a : Fin m → M.Domain) (φ : Formula 1 (n+m))
    (q : List (Fin n × Fin n)) (f : M.Domain) : Prop :=
  ∃ v : Fin n → M.Domain, (∀ i, M.mem (v i) U) ∧
    Formula.satisfies ⟨Fin.addCases v a,fun _ => U⟩ φ ∧
    ∀ r ∈ q, Rd_entry_d (v r.1) (v r.2) f

private noncomputable def af_reads_m {n d} (v : Fin n → Term d) (f : Term d) :
    List (Fin n × Fin n) → Formula 1 d
  | [] => .truth
  | r :: rs => .conj (rd_entry0_m (v r.1) (v r.2) f) (af_reads_m v f rs)

private theorem af_reads_delta_l {n d} (v : Fin n → Term d) (f : Term d)
    (q : List (Fin n × Fin n)) : (af_reads_m v f q).IsDelta0 := by
  induction q with
  | nil => exact .truth
  | cons _ _ ih => exact .conj (rd_entry0_delta_l ..) ih

private theorem af_reads_closed_l {n d} (v : Fin n → Term d) (f : Term d)
    (v0 : ∀ i, (v i).freeSupport = []) (f0 : f.freeSupport = [])
    (q : List (Fin n × Fin n)) : (af_reads_m v f q).FreeClosed := by
  induction q with
  | nil => trivial
  | cons r _ ih => exact ⟨rd_entry0_m_freeClosed _ _ _ (v0 r.1) (v0 r.2) f0,ih⟩

private theorem af_reads_sat_l (ext : Extensional M) {n d} (ρ : Env M d)
    (v : Fin n → Term d) (f : Term d) (q : List (Fin n × Fin n)) :
    Formula.satisfies ρ (af_reads_m v f q) ↔
      ∀ r ∈ q, Rd_entry_d ((v r.1).eval ρ) ((v r.2).eval ρ) (f.eval ρ) := by
  induction q with
  | nil => simp only [af_reads_m,Formula.satisfies_truth_iff,List.not_mem_nil,false_implies,implies_true]
  | cons r q ih =>
    rw [af_reads_m,Formula.satisfies_conj_iff,rd_entry0_sat_l ext,ih]
    exact ⟨fun ⟨h,hs⟩ s hmem => (List.mem_cons.mp hmem).elim (fun eq => eq.symm ▸ h) (hs s),
      fun h => ⟨h r (.head _),fun s hs => h s (.tail _ hs)⟩⟩

private theorem af_reject_prefix_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {n m} {ω L U f : M.Domain} {a : Fin m → M.Domain} {φ : Formula 1 (n+m)}
    {q : List (Fin n × Fin n)} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (space : ∀ s, M.mem s L ↔ ∃ l, M.mem l ω ∧ Fn0_d l ω s)
    (fn : Fn0_d ω ω f) (bad : Af_reject_d U a φ q f) :
    ∃ s, M.mem s L ∧ M.MemberSubset s f ∧ Af_reject_d U a φ q s := by
  obtain_dep ⟨v,vu,h,reads⟩ := bad
  have bound : ∃ l, M.mem l ω ∧ ∀ r ∈ q, M.mem (v r.1) l := by
    induction q with
    | nil =>
      obtain_dep ⟨z,_,zw⟩ := hw.1.1
      exact ⟨z,zw,fun _ h => (List.not_mem_nil h).elim⟩
    | cons r q ih =>
      obtain_dep ⟨l,lw,b⟩ := ih (fun s hs => reads s (.tail _ hs))
      have rw := (fn.bound_l (reads r (.head _))).1
      by_cases rl : M.mem (v r.1) l
      · exact ⟨l,lw,fun s hs => (List.mem_cons.mp hs).elim (fun eq => eq.symm ▸ rl) (b s)⟩
      · obtain_dep ⟨k,sk,kw⟩ := hw.1.2 (v r.1) rw
        have low : M.MemberSubset l (v r.1) := by
          rcases ord.wellOrder.linear.compare (v r.1) rw l lw with eq | h | h
          · exact fun x hx => (eq x).mpr hx
          · exact (rl h).elim
          · exact (ord.mem rw).transitive l h
        exact ⟨k,kw,fun s hs => (List.mem_cons.mp hs).elim (fun eq => eq.symm ▸ sk.predecessor_mem)
          (fun hs => (sk (v s.1)).mpr (.inl (low _ (b s hs))))⟩
  obtain_dep ⟨l,lw,low⟩ := bound
  obtain_dep ⟨s,fs,sub⟩ := aw_prefix_l ext sep fn (ord.transitive l lw)
  refine_pack ⟨s,(space s).mpr ⟨l,lw,fs⟩,sub,v,vu,h,fun r hr => ?_⟩
  obtain_dep ⟨x,xw,p,c,hp⟩ := fs.2.1 (v r.1) (low r hr)
  have a := reads r hr
  have eq := fn.2.2 (v r.1) (fn.bound_l a).1 x xw (v r.2) (fn.bound_l a).2 ⟨p,c,sub p hp⟩ a
  exact ⟨p,eq ▸ c,hp⟩

/-- 把一条实际有界守卫及其有限查读分离成禁止词。
    守卫可以核对由先前读取值决定的坐标。所有读取都在当前词内才拒绝。 -/
theorem af_rule_forbidden_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {n m} {ω L U : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (space : ∀ s, M.mem s L ↔ ∃ l, M.mem l ω ∧ Fn0_d l ω s)
    (a : Fin m → M.Domain) (φ : Formula 1 (n+m)) (hc : φ.FreeClosed) (hd : φ.IsDelta0)
    (q : List (Fin n × Fin n)) :
    ∃ B, (∀ s, M.mem s B ↔ M.mem s L ∧ Af_reject_d U a φ q s) ∧
      ∀ f, Fn0_d ω ω f → (Af_avoid_d B f ↔ ¬ Af_reject_d U a φ q f) := by
  let ρ : Env M (m+1) := ⟨Fin.cases U a,fun _ => U⟩
  let v (i : Fin n) : Term (m+1+1+n) := .bound ⟨i.val,by omega⟩
  let params (i : Fin m) : Term (m+1+1+n) := rt_lift_m n (.bound i.succ.succ)
  let t : Fin (n+m) → Term (m+1+1+n) := Fin.addCases v params
  let f : Term (m+1+1+n) := rt_lift_m n .newest
  let χ : Delta0UnarySchema (m+1) := {
    code := closedₛ[rt_bexists_closed_l _ _ rfl
      ⟨(Definitional.Formula.freeClosed_bind_iff_of_closed _ (fun i =>
           Fin.addCases (motive := fun j => (t j).freeSupport = [])
             (fun j => by simp only [t,Fin.addCases_left]; rfl)
             (fun j => by simp only [t,Fin.addCases_right]; rfl) i) φ).mpr hc,
        af_reads_closed_l v f (fun _ => rfl) rfl q⟩] rt_bexists_m n (.bound 1) (.conj (φ.bind t) (af_reads_m v f q))
    delta0 := deltaₛ rt_bexists_delta_l _ (.conj (hd.bind_l t) (af_reads_delta_l v f q)) }
  have read s : χ.toUnarySchema.denote ρ s ↔ Af_reject_d U a φ q s := by
    apply (UnarySchema.read_open _ _ ρ s).trans
    refine (rt_bexists_sat_l (ρ.push s) (.bound 1) _).trans (exists_congr fun w => and_congr_right fun _ => ?_)
    let η := rt_push_d (ρ.push s) n w
    have fresh (i : Fin n) : (v i).eval η = w i := rt_push_new_l (ρ.push s) w i
    have older (i : Fin m) : (params i).eval η = a i := rt_lift_eval_l (ρ.push s) w (.bound i.succ.succ)
    have idx : (fun i => (t i).eval η) = Fin.addCases w a := by
      funext i
      refine Fin.addCases (motive := fun i => (t i).eval η = Fin.addCases w a i) ?_ ?_ i
      · intro j
        simpa only [t,Fin.addCases_left] using fresh j
      · intro j
        simpa only [t,Fin.addCases_right] using older j
    have sf : f.eval η = s := rt_lift_eval_l (ρ.push s) w .newest
    refine (Formula.satisfies_conj_iff ..).trans (and_congr ?_ ?_)
    · exact (Formula.satisfies_bind_closed_l ⟨φ,hc⟩ η (rt_lift_m n (.bound 1)) t).trans
        (Formula.closed_env_l φ hc idx)
    · simpa only [fresh,sf] using af_reads_sat_l ext η v f q
  obtain_dep ⟨B,hB⟩ := sep χ ρ L
  have spec s : M.mem s B ↔ M.mem s L ∧ Af_reject_d U a φ q s :=
    (hB s).trans (and_congr_right fun _ => read s)
  refine ⟨B,spec,fun f fn => ⟨?_,?_⟩⟩
  · intro avoid bad
    obtain_dep ⟨s,sL,sf,h⟩ := af_reject_prefix_l ext sep hw ord space fn bad
    exact avoid s ((spec s).mpr ⟨sL,h⟩) sf
  · intro pass s sB sf
    obtain_dep ⟨v,vu,h,reads⟩ := ((spec s).mp sB).2
    exact pass ⟨v,vu,h,fun i hi => (reads i hi).elim fun p ⟨c,hp⟩ => ⟨p,c,sf p hp⟩⟩

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 有限规则族可以共用一个禁止词集，各规则的参数域和查询元数可以不同。 -/
structure Af_rule (M : Structure.{u}) where
  arity : Nat
  parameters : Nat
  carrier : M.Domain
  args : Fin parameters → M.Domain
  guard : Formula 1 (arity + parameters)
  closed : guard.FreeClosed
  bounded : guard.IsDelta0
  queries : List (Fin arity × Fin arity)

noncomputable abbrev Af_rule.reject_d (r : Af_rule M) (f : M.Domain) : Prop :=
  Af_reject_d r.carrier r.args r.guard r.queries f

theorem af_rules_avoid_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {ω L B f : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (space : ∀ s, M.mem s L ↔ ∃ l, M.mem l ω ∧ Fn0_d l ω s)
    {rules : List (Af_rule M)}
    (spec : ∀ s, M.mem s B ↔ M.mem s L ∧ ∃ r ∈ rules, r.reject_d s)
    (fn : Fn0_d ω ω f) :
    Af_avoid_d B f ↔ ∀ r ∈ rules, ¬ r.reject_d f := by
  constructor
  · intro avoid r hr fails
    obtain_dep ⟨s,sL,sf,bad⟩ := af_reject_prefix_l ext sep hw ord space fn fails
    exact avoid s ((spec s).mpr ⟨sL,r,hr,bad⟩) sf
  · intro pass s hs sf
    obtain_dep ⟨_,r,hr,v,vu,g,reads⟩ := (spec s).mp hs
    exact pass r hr ⟨v,vu,g,fun q hq => (reads q hq).elim fun p ⟨c,hp⟩ => ⟨p,c,sf p hp⟩⟩

/-- 禁止词由词本身的有限读数决定，成员判据也适用于共用词空间的外层。 -/
theorem af_rules_forbidden_exact_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {ω L : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (space : ∀ s, M.mem s L ↔ ∃ l, M.mem l ω ∧ Fn0_d l ω s)
    (rules : List (Af_rule M)) :
    ∃ B, (∀ s, M.mem s B ↔ M.mem s L ∧ ∃ r ∈ rules, r.reject_d s) ∧ ∀ f, Fn0_d ω ω f →
      (Af_avoid_d B f ↔ ∀ r ∈ rules, ¬ r.reject_d f) := by
  suffices h : ∃ B, ∀ s, M.mem s B ↔ M.mem s L ∧ ∃ r ∈ rules, r.reject_d s by
    obtain_dep ⟨B,spec⟩ := h
    exact ⟨B,spec,fun _ fn => af_rules_avoid_l ext sep hw ord space spec fn⟩
  induction rules with
  | nil =>
    let ρ : Env M 0 := ⟨Fin.elim0,fun _ => L⟩
    let φ : Delta0UnarySchema 0 := {code := .falsum,delta0 := .falsum}
    obtain_dep ⟨B,hB⟩ := sep φ ρ L
    have empty s (h : M.mem s B) : False :=
      ((hB s).mp h).2
    exact ⟨B,fun s => ⟨fun hs => (empty s hs).elim,fun ⟨_,r,hr,_⟩ => (List.not_mem_nil hr).elim⟩⟩
  | cons r rs ih =>
    obtain_dep ⟨B,hB,_⟩ := af_rule_forbidden_l (U := r.carrier) ext sep hw ord space
      r.args r.guard r.closed r.bounded r.queries
    obtain_dep ⟨C,hC⟩ := ih
    let ρ : Env M 2 := ⟨Fin.cases B (fun _ => C),fun _ => L⟩
    let φ : Delta0UnarySchema 2 := {
      code := closedₛ .disj (.mem .newest (.bound 1)) (.mem .newest (.bound 2))
      delta0 := deltaₛ .disj (.mem ..) (.mem ..) }
    obtain_dep ⟨T,hT⟩ := sep φ ρ L
    have row s : M.mem s T ↔ M.mem s B ∨ M.mem s C := by
      have sat : Formula.satisfies (ρ.push s) φ.code.erase ↔ M.mem s B ∨ M.mem s C := by
        simp only [schema_read, φ,Formula.satisfies_disj_iff,Formula.satisfies_mem_iff]
        rfl
      exact (hT s).trans ((and_congr_right fun _ => sat).trans
        ⟨And.right,fun h => ⟨h.elim (fun hb => ((hB s).mp hb).1) (fun hc => ((hC s).mp hc).1),h⟩⟩)
    refine ⟨T,fun s => (row s).trans ?_⟩
    rw [hB s,hC s]
    refine ⟨?_,?_⟩
    · rintro (⟨sL,bad⟩ | ⟨sL,t,ht,bad⟩)
      · exact ⟨sL,r,.head _,bad⟩
      · exact ⟨sL,t,.tail _ ht,bad⟩
    · rintro ⟨sL,t,ht,bad⟩
      rcases List.mem_cons.mp ht with eq | ht
      · exact .inl ⟨sL,eq ▸ bad⟩
      · exact .inr ⟨sL,t,ht,bad⟩

theorem af_rules_forbidden_l (ext : Extensional M) (sep : Sep0_schema_d M)
    {ω L : M.Domain} (hw : M.IsOmega ω) (ord : M.IsOrdinal ω)
    (space : ∀ s, M.mem s L ↔ ∃ l, M.mem l ω ∧ Fn0_d l ω s)
    (rules : List (Af_rule M)) :
    ∃ B, M.MemberSubset B L ∧ ∀ f, Fn0_d ω ω f →
      (Af_avoid_d B f ↔ ∀ r ∈ rules, ¬ r.reject_d f) := by
  obtain_dep ⟨B,mem,pass⟩ := af_rules_forbidden_exact_l ext sep hw ord space rules
  exact ⟨B,fun s hs => ((mem s).mp hs).1,pass⟩

end YesMetaZFC.SetTheory.Descriptive
