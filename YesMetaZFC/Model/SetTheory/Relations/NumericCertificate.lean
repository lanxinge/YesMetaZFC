import YesMetaZFC.Model.SetTheory.Relations.NumericRows
import YesMetaZFC.SetTheory.Descriptive.Analytic.NumericWitness
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 数字公式的逐子式实际证书 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 固定语法决定要携带哪些实际真值子集和数字证人图。 -/
noncomputable def Nr_trace (M : Structure.{u}) : {n : Nat} → Nr_formula n → Type u
  | _, .bot | _, .dom _ | _, .edge _ _ => PUnit
  | _, .neg φ => M.Domain × Nr_trace M φ
  | _, .bin _ φ ψ => (M.Domain × Nr_trace M φ) × (M.Domain × Nr_trace M ψ)
  | _, .ex φ => (M.Domain × Nr_trace M φ) × M.Domain

/-- 检查只比较本行及直接子行的标签。存在节点的正行读取一个证人，
    任一已真的子行都要求父行取真。 -/
noncomputable def Nr_trace.check_d (ω D R : M.Domain) (X : Nat → M.Domain) :
    {n : Nat} → (φ : Nr_formula n) → M.Domain → Nr_trace M φ → Prop
  | n, .bot, T, _ => ∀ p, M.mem p (X n) → ¬ M.mem p T
  | n, .dom i, T, _ => ∀ (e : Rt_env ω n) p, Rt_tuple_d (fun j => (e j).val) p →
      (M.mem p T ↔ M.mem (e i.castSucc).val D)
  | n, .edge i j, T, _ => ∀ (e : Rt_env ω n) p, Rt_tuple_d (fun k => (e k).val) p →
      (M.mem p T ↔ Rd_entry_d (e i.castSucc).val (e j.castSucc).val R)
  | n, .neg φ, T, (U,c) => check_d ω D R X φ U c ∧
      ∀ p, M.mem p (X n) → (M.mem p T ↔ ¬ M.mem p U)
  | n, .bin b φ ψ, T, ((U,c),(V,d)) =>
      check_d ω D R X φ U c ∧ check_d ω D R X ψ V d ∧
      ∀ p, M.mem p (X n) → (M.mem p T ↔ b.denote (M.mem p U) (M.mem p V))
  | n, .ex φ, T, ((U,c),W) => check_d ω D R X φ U c ∧ Fn0_d (X n) ω W ∧
      ∀ p, M.mem p (X n) → ∀ x, M.mem x ω → ∀ q, KPair_d M q x p →
        (M.mem q U → M.mem p T) ∧ (M.mem p T → Rd_entry_d p x W → M.mem q U)

private set_predicate Nr_witness_edge_d / nr_witness_edge_m (ω X Y U r) in M :=
  ⟪∃ p ∈ X, ∃ x ∈ ω, kpair0_sat_l(r,p,x) ∧ ∃ q ∈ Y, kpair0_sat_l(q,x,p) ∧ q ∈ U⟫

/-- 对真实子式标签集合，在旧矩形上选取每个有真子行的父行的最小证人。 -/
private theorem nr_ex_witness_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z U : M.Domain} {X Y : Nat → M.Domain} (ord : M.IsOrdinal ω) (zw : M.mem z ω)
    (grid : Nr_grid_d ω X Y) (n : Nat) :
    ∃ W, Fn0_d (X n) ω W ∧ ∀ p x, Rd_entry_d p x W →
      (∃ y, M.mem y ω ∧ ∃ q, KPair_d M q y p ∧ M.mem q U) →
      ∀ q, KPair_d M q x p → M.mem q U := by
  let ρ : Env M 4 := ⟨fun i => [ω,X n,X (n+1),U].get i,fun _ => U⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ nr_witness_edge_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.existsMem _ (.conj (kpair0_delta_l ..) (.mem ..))))) }
  obtain_dep ⟨T,hT⟩ := sep φ ρ (Y n)
  have row r : M.mem r T ↔ Nr_witness_edge_d ω (X n) (X (n+1)) U r := by
    refine (hT r).trans ((and_congr_right fun _ =>
      nr_witness_edge_sat_l ext (ρ.push r) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest).trans ?_)
    exact ⟨And.right,fun h => ⟨(grid.witness n r).mpr
      (h.elim fun p ⟨hp,x,hx,k,_⟩ => ⟨p,hp,x,hx,k⟩),h⟩⟩
  obtain_dep ⟨W,f,select⟩ := an_witness_l ext sep pair ord zw (grid.witness n) (R := T)
  refine ⟨W,f,fun p x px ⟨y,hy,q,c,hq⟩ r k => ?_⟩
  have hp := (f.bound_l px).1
  obtain_dep ⟨s,cs⟩ := pair p y
  have py : Rd_entry_d p y T :=
    ⟨s,cs,(row s).mpr ⟨p,hp,y,hy,cs,q,(grid.step n q).mpr ⟨y,hy,p,hp,c⟩,c,hq⟩⟩
  obtain_dep ⟨t,ct,ht⟩ := select p x px ⟨y,hy,py⟩
  obtain_dep ⟨p',_,x',_,d,q',_,cq,h⟩ := (row t).mp ht
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ct d
  exact (kpair_unique_l M ext cq k) ▸ h

/-- 任意通过逐行检验的真值标签，在每个实际赋值上恢复原查询真值。 -/
theorem nr_trace_read_l (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω D R : M.Domain} {X Y : Nat → M.Domain} (grid : Nr_grid_d ω X Y)
    {n} (φ : Nr_formula n) {T : M.Domain} {c : Nr_trace M φ}
    (h : c.check_d ω D R X φ T) (e : Rt_env ω n) {p : M.Domain}
    (ep : Rt_tuple_d (fun i => (e i).val) p) : M.mem p T ↔ nr_eval_d ω D R φ e := by
  induction φ generalizing T p with
  | bot => exact iff_of_false (h p ((grid.rows_l _ p).mpr ⟨e,ep,trivial⟩)) id
  | dom i => exact h e p ep
  | edge i j => exact h e p ep
  | neg φ ih =>
    obtain_dep ⟨U,c⟩ := c
    exact (h.2 p ((grid.rows_l _ p).mpr ⟨e,ep,trivial⟩)).trans (not_congr (ih h.1 e ep))
  | bin b φ ψ ih jh =>
    obtain_dep ⟨⟨U,c⟩,⟨V,d⟩⟩ := c
    refine (h.2.2 p ((grid.rows_l _ p).mpr ⟨e,ep,trivial⟩)).trans ?_
    have hφ := ih h.1 e ep
    have hψ := jh h.2.1 e ep
    cases b
    · exact and_congr hφ hψ
    · exact or_congr hφ hψ
    · exact imp_congr hφ hψ
    · exact iff_congr hφ hψ
  | ex φ ih =>
    obtain_dep ⟨⟨U,c⟩,W⟩ := c
    have hp := (grid.rows_l _ p).mpr ⟨e,ep,trivial⟩
    have read (x : {x : M.Domain // M.mem x ω}) {q : M.Domain} (k : KPair_d M q x.val p) :
        M.mem q U ↔ nr_eval_d ω D R φ (Fin.cases x e) := by
      let f : Rt_env ω (_+1) := Fin.cases x e
      have fq : Rt_tuple_d (fun i => (f i).val) q := ⟨p,k,ep⟩
      exact ih h.1 f fq
    refine Iff.trans ?_ (nr_eval_ex_l ω (fun x => M.mem x D) (fun x y => Rd_entry_d x y R) φ e).symm
    constructor
    · intro pt
      obtain_dep ⟨x,hx,px⟩ := h.2.1.2.1 p hp
      obtain_dep ⟨q,k⟩ := pair x p
      exact ⟨⟨x,hx⟩,(read ⟨x,hx⟩ k).mp ((h.2.2 p hp x hx q k).2 pt px)⟩
    · rintro ⟨x,hx⟩
      obtain_dep ⟨q,k⟩ := pair x.val p
      exact (h.2.2 p hp x.val x.property q k).1 ((read x k).mpr hx)

/-- 由实际真值分离和最小证人选择构造完整证书。 -/
theorem nr_trace_exists_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z D R : M.Domain} {X Y : Nat → M.Domain} (ord : M.IsOrdinal ω)
    (zw : M.mem z ω) (grid : Nr_grid_d ω X Y)
    {n} (φ : Nr_formula n) {T : M.Domain} (t : Nr_true_d ω D R φ T) :
    ∃ c : Nr_trace M φ, c.check_d ω D R X φ T := by
  induction φ generalizing T with
  | bot =>
    refine ⟨PUnit.unit,fun p hp pt => ?_⟩
    obtain_dep ⟨e,ep,_⟩ := (grid.rows_l _ p).mp hp
    exact (t.read_l e ep).mp pt
  | dom i => exact ⟨PUnit.unit,fun e _ ep => t.read_l e ep⟩
  | edge i j => exact ⟨PUnit.unit,fun e _ ep => t.read_l e ep⟩
  | neg φ ih =>
    obtain_dep ⟨U,u⟩ := nr_truth_table_l ext sep grid φ
    obtain_dep ⟨c,hc⟩ := ih u
    refine ⟨(U,c),hc,fun p hp => ?_⟩
    obtain_dep ⟨e,ep,_⟩ := (grid.rows_l _ p).mp hp
    exact (t.read_l e ep).trans (not_congr (u.read_l e ep).symm)
  | bin b φ ψ ih jh =>
    obtain_dep ⟨U,u⟩ := nr_truth_table_l ext sep grid φ
    obtain_dep ⟨V,v⟩ := nr_truth_table_l ext sep grid ψ
    obtain_dep ⟨c,hc⟩ := ih u
    obtain_dep ⟨d,hd⟩ := jh v
    refine ⟨((U,c),(V,d)),hc,hd,fun p hp => ?_⟩
    obtain_dep ⟨e,ep,_⟩ := (grid.rows_l _ p).mp hp
    have hφ := (u.read_l e ep).symm
    have hψ := (v.read_l e ep).symm
    refine (t.read_l e ep).trans ?_
    cases b
    · exact and_congr hφ hψ
    · exact or_congr hφ hψ
    · exact imp_congr hφ hψ
    · exact iff_congr hφ hψ
  | @ex n φ ih =>
    obtain_dep ⟨U,u⟩ := nr_truth_table_l ext sep grid φ
    obtain_dep ⟨c,hc⟩ := ih u
    obtain_dep ⟨W,hw,choose⟩ := nr_ex_witness_l (U := U) ext sep pair ord zw grid n
    refine ⟨((U,c),W),hc,hw,fun p hp x hx q k => ?_⟩
    obtain_dep ⟨e,ep,_⟩ := (grid.rows_l n p).mp hp
    have child (y : {x : M.Domain // M.mem x ω}) {r : M.Domain} (c : KPair_d M r y.val p) :
        M.mem r U ↔ nr_eval_d ω D R φ (Fin.cases y e) := by
      let f : Rt_env ω (n+1) := Fin.cases y e
      have fr : Rt_tuple_d (fun i => (f i).val) r := ⟨p,c,ep⟩
      exact u.read_l f fr
    have parent := (t.read_l e ep).trans (nr_eval_ex_l ω (fun x => M.mem x D) (fun x y => Rd_entry_d x y R) φ e)
    refine ⟨fun qu => parent.mpr ⟨⟨x,hx⟩,(child ⟨x,hx⟩ k).mp qu⟩,fun pt px => ?_⟩
    obtain_dep ⟨y,hy⟩ := parent.mp pt
    obtain_dep ⟨r,c⟩ := pair y.val p
    exact choose p x px ⟨y.val,y.property,r,c,(child y c).mpr hy⟩ q k

end YesMetaZFC.SetTheory.Internal
