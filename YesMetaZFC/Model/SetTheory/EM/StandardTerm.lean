import YesMetaZFC.Model.SetTheory.EM.StandardSkolem
import YesMetaZFC.SetTheory.Definitional.Project.PureLift

/-! # 有限嵌套项的原语言图式

继续使用 Wt_term_m。标准标签携带原公式及其实际内部编译码，忘掉证书后就是
原弱 Skolem 标签。有限存在量词直接绑定子项值，不要求源结构包含外部求值表。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
universe u v w

/-- 把 n 个存在见证依次加入原 AST，回调同时获得全部原槽与见证槽。 -/
noncomputable def st_bind_m {a d : Nat} : (n : Nat) →
    (∀ b, (Fin d → Term b) → (Fin n → Term b) → Formula a b) → Formula a d
  | 0, body => body d Term.bound Fin.elim0
  | n+1, body => .existsE (st_bind_m n
      (fun b p w => body b (fun i => p i.succ) (Fin.cases (p 0) w)))

theorem st_bind_closed_l {a d n : Nat}
    (body : ∀ b, (Fin d → Term b) → (Fin n → Term b) → Formula a b)
    (closed : ∀ b p w, (∀ i, (p i).freeSupport = []) → (∀ i, (w i).freeSupport = []) →
      (body b p w).FreeClosed) : (st_bind_m n body).FreeClosed := by
  induction n generalizing d with
  | zero => exact closed d Term.bound Fin.elim0 (fun _ => rfl) (fun i => Fin.elim0 i)
  | succ n ih =>
    exact ih _ (fun b p w hp hw => closed b _ _ (fun i => hp i.succ) (Fin.cases (hp 0) hw))

/-- 绑定块的语义在 Prop 内收集有限个见证，不提取宿主选择函数。 -/
theorem st_bind_sat_l {N : Structure.{u}} {a d n : Nat} (ρ : Env N d)
    (body : ∀ b, (Fin d → Term b) → (Fin n → Term b) → Formula a b)
    (P : (Fin n → N.Domain) → Prop)
    (read : ∀ b (η : Env N b) p w, (∀ i, (p i).eval η = ρ.bound i) → η.free = ρ.free →
      (Definitional.Semantics.satisfies Semantics.interpretation η (body b p w) ↔
        P (fun i => (w i).eval η))) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_bind_m n body) ↔ ∃ w, P w := by
  induction n generalizing d with
  | zero =>
    refine (read d ρ Term.bound Fin.elim0 (fun _ => rfl) rfl).trans ⟨fun h => ⟨_, h⟩, ?_⟩
    rintro ⟨w, hw⟩
    have he : w = fun i : Fin 0 => (Fin.elim0 i : Term d).eval ρ := funext fun i => Fin.elim0 i
    exact he ▸ hw
  | succ n ih =>
    change (∃ x, Definitional.Semantics.satisfies Semantics.interpretation (ρ.push x) _) ↔ _
    have step x := ih (ρ.push x)
      (fun b p w => body b (fun i => p i.succ) (Fin.cases (p 0) w))
      (fun w => P (Fin.cases x w)) (by
        intro b η p w hp he
        have h := read b η (fun i => p i.succ) (Fin.cases (p 0) w) (fun i => hp i.succ) he
        have eq : (fun i : Fin (n+1) => (Fin.cases (p 0) w i : Term b).eval η) = Fin.cases x (fun i => (w i).eval η) := by
          funext i
          refine Fin.cases ?_ (fun _ => rfl) i
          exact hp 0
        exact h.trans (eq ▸ Iff.rfl))
    constructor
    · rintro ⟨x, hx⟩
      obtain_dep ⟨w, hw⟩ := (step x).mp hx
      exact ⟨Fin.cases x w, hw⟩
    · rintro ⟨w, hw⟩
      apply Exists.intro (w 0)
      apply (step (w 0)).mpr
      refine ⟨fun i => w i.succ, ?_⟩
      have eq : Fin.cases (w 0) (fun i => w i.succ) = w := funext (Fin.cases rfl (fun _ => rfl))
      exact eq.symm ▸ hw

noncomputable def st_conj_m {a d : Nat} : {n : Nat} → (Fin n → Formula a d) → Formula a d
  | 0, _ => .truth
  | _+1, p => .conj (p 0) (st_conj_m (fun i => p i.succ))

theorem st_conj_closed_l {a d n : Nat} (p : Fin n → Formula a d) (hp : ∀ i, (p i).FreeClosed) :
    (st_conj_m p).FreeClosed := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨hp 0, ih _ (fun i => hp i.succ)⟩

theorem st_conj_sat_l {N : Structure.{u}} {a d n : Nat} (ρ : Env N d) (p : Fin n → Formula a d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_conj_m p) ↔
      ∀ i, Definitional.Semantics.satisfies Semantics.interpretation ρ (p i) := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i, fun _ => trivial⟩
  | succ n ih =>
    change (_ ∧ Definitional.Semantics.satisfies Semantics.interpretation ρ (st_conj_m _)) ↔ _
    rw [ih]
    exact ⟨fun h => Fin.cases h.1 h.2, fun h => ⟨h 0, fun i => h i.succ⟩⟩

variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
/-- 标准公式与现有标签同在一条实现链；code 证书不预设任何项语义保持。 -/
structure St_label_m (ω T : M.Domain) where
  arity : Nat
  formula : Formula 0 (arity+1)
  closed : formula.FreeClosed
  entry : {l // M.mem l T}
  code : ∃ a i, I.Codes entry.val a i ∧ St_code_d I ω formula a i

theorem st_label_exists_l (hZF : M.Models ZF) {ω c X u C S T D K : M.Domain}
    (hω : M.IsOmega ω) (h : Wsk_d I ω c X u C S T D K) {n : Nat}
    (φ : Formula 0 (n+1)) (hφ : φ.FreeClosed) :
    ∃ l : St_label_m I ω T, l.arity = n ∧ HEq l.formula φ := by
  obtain_dep ⟨a, i, code⟩ := st_code_exists_l I hZF hω φ hφ
  obtain_dep ⟨t, ht⟩ := I.total a i
  obtain_dep ⟨m, F, r, v, ha, hv, hi, compile⟩ := code
  have hT := (h.labels t).mpr ⟨a, (h.codes a).mpr ⟨m, F, r, ha⟩, i, num_mem_l hZF.1 hω hi, ht⟩
  exact ⟨⟨n, φ, hφ, ⟨t, hT⟩, a, i, ht, m, F, r, v, ha, hv, hi, compile⟩, rfl, HEq.rfl⟩

/-- 只忘掉原公式及编译证书，保留现有 Wt 语法的每个节点。 -/
noncomputable def St_realize_m {ω T : M.Domain} {G : Type v} :
    Wt_term_m G (St_label_m I ω T) → Wt_term_m G {l // M.mem l T}
  | .gen a => .gen a
  | .app l n t => .app l.entry n (fun i => St_realize_m (t i))

/-- 重编号不改变标准标签编译，只重编号实际取值中的生成元。 -/
theorem st_eval_rename_l {ω T K : M.Domain} (he : Extensional M) (hk : M.IsSetFunction I K)
    {G : Type v} {G' : Type w} (f : G → G') (ρ : G' → M.Domain) (t : Wt_term_m G (St_label_m I ω T)) (x : M.Domain) :
    Wt_eval_d I K ρ (St_realize_m I (t.subst fun i => .gen (f i))) x ↔
      Wt_eval_d I K (ρ ∘ f) (St_realize_m I t) x := by
  have same : St_realize_m I (t.subst fun i => .gen (f i)) =
      (St_realize_m I t).subst (fun i => .gen (f i)) := by
    induction t with
    | gen _ => rfl
    | app l n t ih => exact congrArg (Wt_term_m.app l.entry n) (funext ih)
  rw [same]
  exact wt_eval_subst_l I he hk (ρ ∘ f) ρ (fun i => .gen (f i)) _ (fun _ _ => rfl) x

/-- 纯源公式模板；u 与 x 始终是调用者指定的源语言项。 -/
noncomputable def st_term_m {ω T : M.Domain} {G : Type v} (t : Wt_term_m G (St_label_m I ω T)) :
    {d : Nat} → (G → Term d) → Term d → Term d → Formula 0 d :=
  match t with
  | .gen a => fun v _ x => st_eq_m x (v a)
  | .app l n t => fun v u x => st_bind_m n (fun _ p w =>
      .conj (st_conj_m (fun i => st_term_m (t i) (fun a => (v a).bind p) (u.bind p) (w i)))
        (st_value_m l.formula (St_pad_m (u.bind p) w) (u.bind p) (x.bind p)))

theorem st_term_closed_l {ω T : M.Domain} {G : Type v} (t : Wt_term_m G (St_label_m I ω T))
    {d : Nat} (v : G → Term d) (u x : Term d) (hv : ∀ a, (v a).freeSupport = [])
    (hu : u.freeSupport = []) (hx : x.freeSupport = []) : (st_term_m I t v u x).FreeClosed := by
  induction t generalizing d with
  | gen a => exact st_eq_closed_l x (v a) hx (hv a)
  | app l n t ih =>
    apply st_bind_closed_l
    intro b p w hp hw
    have hc (z : Term d) (hz : z.freeSupport = []) : (z.bind p).freeSupport = [] :=
      (Definitional.Term.freeSupport_bind_of_closed p hp z).trans hz
    refine ⟨st_conj_closed_l _ (fun i => ih i _ _ _ (fun a => hc (v a) (hv a)) (hc u hu) (hw i)),
      st_value_closed_l l.formula l.closed _ ?_ _ _ (hc u hu) (hc x hx)⟩
    intro j
    unfold St_pad_m
    split <;> first | exact hw _ | exact hc u hu

private theorem st_value_free_l {N : Structure.{u}} {n : Nat} (φ : Formula 0 (n+1))
    (hc : φ.FreeClosed) (e f : FreeVarId → N.Domain) (v : Fin n → N.Domain) (z x : N.Domain) :
    St_value_d φ e v z x ↔ St_value_d φ f v z x := by
  have pred y : St_pred_d φ e v y ↔ St_pred_d φ f v y := pure_closed_env_l φ hc rfl
  have unique y : St_unique_d φ e v y ↔ St_unique_d φ f v y :=
    and_congr (pred y) (forall_congr' fun a => imp_congr (pred a) Iff.rfl)
  exact or_congr (unique x) (and_congr (not_congr (exists_congr unique)) Iff.rfl)

/-- 标准项在任意外延源中的求值由标签自带的原公式解释。 -/
noncomputable def St_term_native_d {N : Structure.{u}} {ω T : M.Domain} {G : Type v}
    (v : G → N.Domain) (z : N.Domain) :
    Wt_term_m G (St_label_m I ω T) → N.Domain → Prop
  | .gen a, x => x = v a
  | .app l n t, x => ∃ w : Fin n → N.Domain,
      (∀ i, St_term_native_d v z (t i) (w i)) ∧
        St_value_d l.formula (fun _ => z) (St_pad_m z w) z x

theorem st_term_native_sat_l {N : Structure.{u}} (ext : Extensional N)
    {ω T : M.Domain} {G : Type v} (t : Wt_term_m G (St_label_m I ω T))
    {d : Nat} (ρ : Env N d) (v : G → Term d) (z x : Term d) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_term_m I t v z x) ↔
      St_term_native_d I (fun a => (v a).eval ρ) (z.eval ρ) t (x.eval ρ) := by
  induction t generalizing d with
  | gen a => exact st_eq_sat_l ext ρ x (v a)
  | app l n t ih =>
    change Definitional.Semantics.satisfies Semantics.interpretation ρ (st_bind_m n _) ↔ ∃ w, _
    apply st_bind_sat_l
    intro b η p w hp he
    have pull (a : Term d) : (a.bind p).eval η = a.eval ρ := by
      cases a with
      | bound i => exact hp i
      | free i => exact congrFun he i
    have pad : (fun i : Fin l.arity => (St_pad_m (z.bind p) w i).eval η) =
        St_pad_m (z.eval ρ) (fun i => (w i).eval η) := by
      funext i
      by_cases hi : i.val < n <;> simp [St_pad_m, hi, pull] <;> rfl
    change (_ ∧ _) ↔ (_ ∧ _)
    rw [st_conj_sat_l, st_value_sat_l ext]
    refine and_congr (forall_congr' fun i => ?_) ?_
    · have ev : (fun a => ((v a).bind p).eval η) = fun a => (v a).eval ρ :=
        funext fun a => pull (v a)
      simpa only [ev, pull z] using ih i η (fun a => (v a).bind p) (z.bind p) (w i)
    · rw [pad, pull z, pull x]
      exact st_value_free_l l.formula l.closed _ _ _ _ _

section
variable {N : Structure.{u}} {ω T : M.Domain} {G : Type v} (s t : Wt_term_m G (St_label_m I ω T))

attribute [local simp] st_term_closed_l

/-- 等号只要求两项具有同一个存在绑定值。 -/
set_predicate St_term_eq_d / st_term_eq_m (v:index[G] u) in N at_stage 0 using I
    satisfies st_term_eq_native_sat_l :=
  ⟪∃ x, st_term_native_sat_l[ω,T,s] (v,u,x) ∧ st_term_native_sat_l[ω,T,t] (v,u,x)⟫

/-- 成员公式在两个实际项值之间直接使用源语言的 ∈。 -/
set_predicate St_term_mem_d / st_term_mem_m (v:index[G] u) in N at_stage 0 using I
    satisfies st_term_mem_native_sat_l :=
  ⟪∃ x, ∃ y, st_term_native_sat_l[ω,T,s] (v,u,x) ∧ st_term_native_sat_l[ω,T,t] (v,u,y) ∧ x ∈ y⟫

end

theorem st_term_eq_closed_l {ω T : M.Domain} {G : Type v} (s t : Wt_term_m G (St_label_m I ω T))
    {d : Nat} (v : G → Term d) (u : Term d) (hv : ∀ a, (v a).freeSupport = [])
    (hu : u.freeSupport = []) : (st_term_eq_m I s t v u).FreeClosed :=
  ⟨st_term_closed_l I s _ _ _ (fun a => (Definitional.Term.freeSupport_weaken _).trans (hv a))
      ((Definitional.Term.freeSupport_weaken _).trans hu) rfl,
    st_term_closed_l I t _ _ _ (fun a => (Definitional.Term.freeSupport_weaken _).trans (hv a))
      ((Definitional.Term.freeSupport_weaken _).trans hu) rfl⟩

theorem st_term_mem_closed_l {ω T : M.Domain} {G : Type v} (s t : Wt_term_m G (St_label_m I ω T))
    {d : Nat} (v : G → Term d) (u : Term d) (hv : ∀ a, (v a).freeSupport = [])
    (hu : u.freeSupport = []) : (st_term_mem_m I s t v u).FreeClosed := by
  have vw a : (v a).weaken.weaken.freeSupport = [] := by simpa using hv a
  have uw : u.weaken.weaken.freeSupport = [] := by simpa using hu
  exact ⟨st_term_closed_l I s _ _ _ vw uw rfl, st_term_closed_l I t _ _ _ vw uw rfl, rfl, rfl⟩

section Semantics
variable (hZF : M.Models ZF) {ω c X R : M.Domain} (hω : M.IsOmega ω) (hM : Smdl_d I c X R)
local_alias "N" => smdl_structure_l I (R := R) (And.left (And.right hM))
variable (u : {x // M.mem x X}) {C S T D K : M.Domain} (hK : Wsk_d I ω c X u.val C S T D K)
include hZF hω hM hK

/-- 任意实参数个数的源图式，精确对应现有弱 Skolem 图的一个应用节点。 -/
theorem St_label_m.apply_l (l : St_label_m I ω T) {n : Nat} (w : Fin n → (N).Domain)
    (e : FreeVarId → (N).Domain) (x : (N).Domain) :
    St_value_d («N» := N) l.formula e (St_pad_m u w) u x ↔ ∃ s p,
      Wt_seq_d I (fun j => (w j).val) s ∧ I.Codes p l.entry.val s ∧ M.PairMember I p x.val K := by
  obtain_dep ⟨a, i, label, code⟩ := l.code
  constructor
  · intro hx
    obtain_dep ⟨s, hs⟩ := wt_seq_exists_l I (ZF.modelsKP hZF) (fun j => (w j).val)
    obtain_dep ⟨p, hp⟩ := I.total l.entry.val s
    obtain_dep ⟨b, hb⟩ := num_exists_l (ZF.modelsKP hZF) n
    have hd := (hK.domain p).mpr ⟨l.entry.val, l.entry.property, s,
      (hK.params s).mpr ⟨b, num_mem_l hZF.1 hω hb, hs.function_l I (ZF.modelsKP hZF) hb (fun j => (w j).property)⟩, hp⟩
    exact ⟨s, p, hs, hp, (hK.value_l I label hp).mpr
      ⟨hd, (code.value_l I hZF hω hM u x w e hs).mpr hx⟩⟩
  · rintro ⟨s, p, hs, hp, hx⟩
    exact (code.value_l I hZF hω hM u x w e hs).mp (((hK.value_l I label hp).mp hx).2)

/-- 有限存在绑定直接编译整个嵌套项，语义始终是原来的 Wt_eval。 -/
theorem st_term_sat_l (ext : Extensional (N)) {G : Type v}
    (t : Wt_term_m G (St_label_m I ω T)) {d : Nat} (ρ : Env (N) d)
    (v : G → Term d) (z x : Term d) (hz : z.eval ρ = u) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_term_m I t v z x) ↔
      Wt_eval_d I K (fun a => ((v a).eval ρ).val) (St_realize_m I t) (x.eval ρ).val := by
  rw [st_term_native_sat_l I ext, hz]
  let v₀ (a : G) : (N).Domain := (v a).eval ρ
  suffices ∀ (t : Wt_term_m G (St_label_m I ω T)) (x : (N).Domain),
      St_term_native_d I v₀ u t x ↔ Wt_eval_d I K (fun a => (v₀ a).val) (St_realize_m I t) x.val from
    this t (x.eval ρ)
  intro t x
  induction t generalizing x with
  | gen a => exact ⟨congrArg Subtype.val, Subtype.ext⟩
  | app l n t ih =>
    change (∃ w : Fin n → (N).Domain, _ ∧ _) ↔ ∃ a s p,
      (∀ i, Wt_eval_d I K (fun j => (v₀ j).val) (St_realize_m I (t i)) (a i)) ∧
        Wt_seq_d I a s ∧ I.Codes p l.entry.val s ∧ M.PairMember I p x.val K
    constructor
    · rintro ⟨w, hw, hx⟩
      obtain_dep ⟨s, p, hs, hp, hpx⟩ := (l.apply_l I hZF hω hM u hK w (fun _ => u) x).mp hx
      exact_pack ⟨fun i => (w i).val, s, p, fun i => (ih i (w i)).mp (hw i), hs, hp, hpx⟩
    · rintro ⟨a, s, p, ha, hs, hp, hpx⟩
      let w : Fin n → (N).Domain := fun i => ⟨a i, wt_eval_bound_l I hK.graph
        (fun a => (v₀ a).val) (fun a => (v₀ a).property) (ha i)⟩
      exact ⟨w, fun i => (ih i (w i)).mpr (ha i),
        (l.apply_l I hZF hω hM u hK w (fun _ => u) x).mpr ⟨s, p, hs, hp, hpx⟩⟩

/-- 给定两项真实值，纯源等号模板精确识别其值相等。 -/
theorem st_term_eq_sat_l (ext : Extensional (N)) {G : Type v}
    (s t : Wt_term_m G (St_label_m I ω T)) {d : Nat} (ρ : Env (N) d)
    (v : G → Term d) (z : Term d) (hz : z.eval ρ = u) {x y : M.Domain}
    (hx : Wt_eval_d I K (fun a => ((v a).eval ρ).val) (St_realize_m I s) x)
    (hy : Wt_eval_d I K (fun a => ((v a).eval ρ).val) (St_realize_m I t) y) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_term_eq_m I s t v z) ↔ x = y := by
  have read (r : Wt_term_m G (St_label_m I ω T)) (w : (N).Domain) :
      Definitional.Semantics.satisfies Semantics.interpretation (ρ.push w)
        (st_term_m I r (fun a => (v a).weaken) z.weaken .newest) ↔
        Wt_eval_d I K (fun a => ((v a).eval ρ).val) (St_realize_m I r) w.val := by
    simpa only [Definitional.Term.eval_weaken, Definitional.Term.eval_newest] using
      st_term_sat_l I hZF hω hM u hK ext r (ρ.push w) (fun a => (v a).weaken) z.weaken .newest
        (by simpa using hz)
  change (∃ w, _ ∧ _) ↔ x = y
  constructor
  · rintro ⟨w, hs, ht⟩
    exact (wt_eval_unique_l I hZF.1 hK.graph.1 _ _ hx ((read s w).mp hs)).trans
      (wt_eval_unique_l I hZF.1 hK.graph.1 _ _ ((read t w).mp ht) hy)
  · intro he
    subst y
    let w : (N).Domain := ⟨x, wt_eval_bound_l I hK.graph _ (fun a => ((v a).eval ρ).property) hx⟩
    exact ⟨w, (read s w).mpr hx, (read t w).mpr hy⟩

/-- 给定两项真实值，纯源成员模板精确识别原关系的边。 -/
theorem st_term_mem_sat_l (ext : Extensional (N)) {G : Type v}
    (s t : Wt_term_m G (St_label_m I ω T)) {d : Nat} (ρ : Env (N) d)
    (v : G → Term d) (z : Term d) (hz : z.eval ρ = u) {x y : M.Domain}
    (hx : Wt_eval_d I K (fun a => ((v a).eval ρ).val) (St_realize_m I s) x)
    (hy : Wt_eval_d I K (fun a => ((v a).eval ρ).val) (St_realize_m I t) y) :
    Definitional.Semantics.satisfies Semantics.interpretation ρ (st_term_mem_m I s t v z) ↔ M.PairMember I x y R := by
  have read (r : Wt_term_m G (St_label_m I ω T)) (a b : (N).Domain) (q : Term (d+1+1)) :
      Definitional.Semantics.satisfies Semantics.interpretation ((ρ.push a).push b)
        (st_term_m I r (fun g => (v g).weaken.weaken) z.weaken.weaken q) ↔
        Wt_eval_d I K (fun g => ((v g).eval ρ).val) (St_realize_m I r) (q.eval ((ρ.push a).push b)).val := by
    simpa only [Definitional.Term.eval_weaken] using
      st_term_sat_l I hZF hω hM u hK ext r ((ρ.push a).push b) (fun g => (v g).weaken.weaken)
        z.weaken.weaken q (by simpa using hz)
  change (∃ a b : (N).Domain, _ ∧ _ ∧ M.PairMember I a.val b.val R) ↔ _
  constructor
  · rintro ⟨a, b, hs, ht, hab⟩
    have ex := wt_eval_unique_l I hZF.1 hK.graph.1 _ _ ((read s a b (.bound 1)).mp hs) hx
    have ey := wt_eval_unique_l I hZF.1 hK.graph.1 _ _ ((read t a b .newest).mp ht) hy
    exact ex ▸ ey ▸ hab
  · intro hxy
    let a : (N).Domain := ⟨x, wt_eval_bound_l I hK.graph _ (fun g => ((v g).eval ρ).property) hx⟩
    let b : (N).Domain := ⟨y, wt_eval_bound_l I hK.graph _ (fun g => ((v g).eval ρ).property) hy⟩
    exact ⟨a, b, (read s a b (.bound 1)).mpr hx, (read t a b .newest).mpr hy, hxy⟩

end Semantics

end YesMetaZFC.SetTheory.Internal

