import YesMetaZFC.Logic.Arithmetic.Effective.Syntax
import YesMetaZFC.Tactic.ObtainDep

section _merged_0_Logical
/-! # 内在 Hilbert 公理的有限证书 -/
namespace YesMetaZFC.Logic.Arithmetic.Effective
open FirstOrder NatPairing
open PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l)
set_option autoImplicit false
local_alias "s" => sort_m.num
variable {F : Type} {d : F → List sort_m} (C : Symbols F)

noncomputable abbrev Logical (d : F → List sort_m) (Δ : List sort_m) :=
  Σ p : OpenFormula (sig_m d) Δ, HilbertBaseAxiom (sig_m d) p

noncomputable def logical_code {Δ : List sort_m} {p : OpenFormula (sig_m d) Δ} : HilbertBaseAxiom (sig_m d) p → Nat
  | .implication_distribution p q r => node_l 0 (pair_l (fm_code C p) (pair_l (fm_code C q) (fm_code C r)))
  | .self_implication p => node_l 1 (fm_code C p)
  | .weakening p q => node_l 2 (pair_l (fm_code C p) (fm_code C q))
  | .contradiction p q => node_l 3 (pair_l (fm_code C p) (fm_code C q))
  | .classical p => node_l 4 (fm_code C p)
  | .explosion p q => node_l 5 (pair_l (fm_code C p) (fm_code C q))
  | .case_analysis p q => node_l 6 (pair_l (fm_code C p) (fm_code C q))
  | .truth_intro => node_l 7 0
  | .falsum_elimination p => node_l 8 (fm_code C p)
  | .negation_intro p => node_l 9 (fm_code C p)
  | .negation_elimination p => node_l 10 (fm_code C p)
  | .conjunction_intro p q => node_l 11 (pair_l (fm_code C p) (fm_code C q))
  | .conjunction_elim_left p q => node_l 12 (pair_l (fm_code C p) (fm_code C q))
  | .conjunction_elim_right p q => node_l 13 (pair_l (fm_code C p) (fm_code C q))
  | .disjunction_intro_left p q => node_l 14 (pair_l (fm_code C p) (fm_code C q))
  | .disjunction_intro_right p q => node_l 15 (pair_l (fm_code C p) (fm_code C q))
  | .disjunction_elimination p q r => node_l 16 (pair_l (fm_code C p) (pair_l (fm_code C q) (fm_code C r)))
  | .biconditional_intro p q => node_l 17 (pair_l (fm_code C p) (fm_code C q))
  | .biconditional_elim_left p q => node_l 18 (pair_l (fm_code C p) (fm_code C q))
  | .biconditional_elim_right p q => node_l 19 (pair_l (fm_code C p) (fm_code C q))
  | .forall_specialization _ p t => node_l 20 (pair_l (fm_code C p) (tm_code C t))
  | .forall_distribution _ p q => node_l 21 (pair_l (fm_code C p) (fm_code C q))
  | .vacuous_forall _ p => node_l 22 (fm_code C p)
  | .exists_introduction _ p t => node_l 23 (pair_l (fm_code C p) (tm_code C t))
  | .exists_elimination _ p q => node_l 24 (pair_l (fm_code C p) (fm_code C q))
  | .equality_substitution _ t u p => node_l 25 (pair_l (tm_code C t) (pair_l (tm_code C u) (fm_code C p)))
  | .equality_reflexivity t => node_l 26 (tm_code C t)

noncomputable def logical_at (Δ : List sort_m) (n : Nat) : Option (Logical d Δ) :=
  let v := data_l n
  let f := fm_at C [] Δ
  let t := tm_at C [] Δ
  let b := fm_at C [s] Δ
  let u := fm_at C [] (s::Δ)
  let one k := (f v).map k
  let two k := do
    let p ← f (fst_l v)
    let q ← f (snd_l v)
    return k p q
  let three k := do
    let p ← f (fst_l v)
    let q ← f (fst_l (snd_l v))
    let r ← f (snd_l (snd_l v))
    return k p q r
  if n = 0 then none else
  match tag_l n with
  | 0 => three (fun p q r => ⟨_,.implication_distribution p q r⟩)
  | 1 => one (fun p => ⟨_,.self_implication p⟩)
  | 2 => two (fun p q => ⟨_,.weakening p q⟩)
  | 3 => two (fun p q => ⟨_,.contradiction p q⟩)
  | 4 => one (fun p => ⟨_,.classical p⟩)
  | 5 => two (fun p q => ⟨_,.explosion p q⟩)
  | 6 => two (fun p q => ⟨_,.case_analysis p q⟩)
  | 7 => some ⟨_,.truth_intro⟩
  | 8 => one (fun p => ⟨_,.falsum_elimination p⟩)
  | 9 => one (fun p => ⟨_,.negation_intro p⟩)
  | 10 => one (fun p => ⟨_,.negation_elimination p⟩)
  | 11 => two (fun p q => ⟨_,.conjunction_intro p q⟩)
  | 12 => two (fun p q => ⟨_,.conjunction_elim_left p q⟩)
  | 13 => two (fun p q => ⟨_,.conjunction_elim_right p q⟩)
  | 14 => two (fun p q => ⟨_,.disjunction_intro_left p q⟩)
  | 15 => two (fun p q => ⟨_,.disjunction_intro_right p q⟩)
  | 16 => three (fun p q r => ⟨_,.disjunction_elimination p q r⟩)
  | 17 => two (fun p q => ⟨_,.biconditional_intro p q⟩)
  | 18 => two (fun p q => ⟨_,.biconditional_elim_left p q⟩)
  | 19 => two (fun p q => ⟨_,.biconditional_elim_right p q⟩)
  | 20 => do
    let p ← b (fst_l v)
    let x ← t (snd_l v)
    return ⟨_,.forall_specialization s p x⟩
  | 21 => do
    let p ← u (fst_l v)
    let q ← u (snd_l v)
    return ⟨_,.forall_distribution s p q⟩
  | 22 => one (fun p => ⟨_,.vacuous_forall s p⟩)
  | 23 => do
    let p ← b (fst_l v)
    let x ← t (snd_l v)
    return ⟨_,.exists_introduction s p x⟩
  | 24 => do
    let p ← u (fst_l v)
    let q ← f (snd_l v)
    return ⟨_,.exists_elimination s p q⟩
  | 25 => do
    let x ← t (fst_l v)
    let y ← t (fst_l (snd_l v))
    let p ← b (snd_l (snd_l v))
    return ⟨_,.equality_substitution s x y p⟩
  | 26 => (t v).map (fun x => ⟨_,.equality_reflexivity x⟩)
  | _+27 => none

@[simp] theorem logical_roundtrip {Δ : List sort_m} {p : OpenFormula (sig_m d) Δ}
    (h : HilbertBaseAxiom (sig_m d) p) : logical_at C Δ (logical_code C h) = some ⟨p,h⟩ := by
  cases h with
  | forall_specialization a p t | forall_distribution a p t => cases a <;> simp [logical_at,logical_code]
  | exists_introduction a p t | exists_elimination a p t => cases a <;> simp [logical_at,logical_code]
  | vacuous_forall a p => cases a <;> simp [logical_at,logical_code]
  | equality_substitution a t u p => cases a <;> simp [logical_at,logical_code]
  | @equality_reflexivity a t => cases a <;> simp [logical_at,logical_code]
  | _ => simp [logical_at,logical_code]

end YesMetaZFC.Logic.Arithmetic.Effective
end _merged_0_Logical

section _merged_1_Proof
/-! # 有限反证的可执行检查 -/
namespace YesMetaZFC.Logic.Arithmetic.Effective
open FirstOrder NatPairing
open PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l)
set_option autoImplicit false
local_alias "s" => sort_m.num
variable {F : Type} {d : F → List sort_m} (C : Symbols F)

/-- 每个可读的公理地址都附有原理论的成员证明。 -/
noncomputable abbrev Axioms (T : Theory (sig_m d)) := Nat → Option {p : Sentence (sig_m d) // T p}

noncomputable def Axioms.Covers {T : Theory (sig_m d)} (ax : Axioms T) : Prop :=
  ∀ ⦃p⦄, T p → ∃ i hp, ax i = some ⟨p,hp⟩

noncomputable abbrev Checked (T : Theory (sig_m d)) (Δ : List sort_m) :=
  Σ p : OpenFormula (sig_m d) Δ, HilbertDerivation T Δ p

noncomputable def subst_of {Γ Δ Θ : List sort_m} : Arguments (sig_m d) Γ Δ Θ →
    VariableSubstitution (sig_m d) Θ Γ Δ
  | .nil => VariableSubstitution.empty
  | .cons t ts => VariableSubstitution.cons t (subst_of ts)

private noncomputable def subst_args {Γ Δ : List sort_m} : (Θ : List sort_m) →
    VariableSubstitution (sig_m d) Θ Γ Δ → Arguments (sig_m d) Γ Δ Θ
  | [] , _ => .nil
  | _::Θ, ρ => .cons (ρ .here) (subst_args Θ (fun v => ρ (.there v)))

@[simp] private theorem subst_roundtrip {Γ Δ Θ : List sort_m}
    (ρ : VariableSubstitution (sig_m d) Θ Γ Δ) : @subst_of F d Γ Δ Θ (subst_args Θ ρ) = @ρ := by
  induction Θ with
  | nil => funext a v; cases v
  | cons a Θ ih =>
    funext a v
    cases v with
    | here => rfl
    | there v => exact congrFun (congrFun (ih (fun z => ρ (.there z))) _) v

noncomputable def align {T : Theory (sig_m d)} {Δ : List sort_m} (q : OpenFormula (sig_m d) Δ)
    (p : Checked T Δ) : Option (HilbertDerivation T Δ q) :=
  if e : fm_code C p.1 = fm_code C q then some (p.2.castFormula (fm_inj C e)) else none

@[simp] private theorem align_same {T : Theory (sig_m d)} {Δ : List sort_m}
    {p : OpenFormula (sig_m d) Δ} (h : HilbertDerivation T Δ p) : align C p ⟨p,h⟩ = some h := by
  simp [align]

-- 每个证书节点调用一个原有 Hilbert 构造子；代入项和上下文都由解码验证。
noncomputable def proof_read {T : Theory (sig_m d)} (ax : Axioms T) (Δ : List sort_m) : Nat → Nat → Option (Checked T Δ)
  | 0, _ => none
  | k+1, n =>
    let p := data_l n
    if n = 0 then none else
    match tag_l n with
    | 0 => do
      let ⟨φ,h⟩ ← logical_at C Δ p
      return ⟨φ,.logical_axiom h⟩
    | 1 => do
      let ⟨φ,h⟩ ← ax p
      return ⟨φ.fromSentence,.theory_axiom h⟩
    | 2 => do
      let h ← proof_read ax Δ k (fst_l p)
      let ⟨.imp φ ψ,g⟩ ← proof_read ax Δ k (snd_l p) | none
      let h ← align C φ h
      return ⟨ψ,.modus_ponens h g⟩
    | 3 => do
      let ⟨φ,h⟩ ← proof_read ax (s::Δ) k p
      return ⟨φ.forallFreeTop s,.forall_generalization h⟩
    | 4 => do
      let φ ← fm_at C [] Δ (fst_l p)
      let h ← proof_read ax (s::Δ) k (snd_l p)
      let h ← align C (φ.weakenFree s) h
      return ⟨φ,.free_strengthening h⟩
    | 5 => do
      let Θ := ctx (fst_l p)
      let ts ← args_at C [] Δ Θ (fst_l (snd_l p))
      let ⟨φ,h⟩ ← proof_read ax Θ k (snd_l (snd_l p))
      return ⟨φ.substituteFree (subst_of ts),.free_substitution (subst_of ts) h⟩
    | _+6 => none

private noncomputable def receives_d {T : Theory (sig_m d)} (ax : Axioms T) {Δ : List sort_m}
    (p : OpenFormula (sig_m d) Δ) (c : Nat) : Prop :=
  ∀ k, c < k → ∃ h, proof_read C ax Δ k c = some ⟨p,h⟩

private theorem proof_complete {T : Theory (sig_m d)} {ax : Axioms T} (ha : ax.Covers) :
    ∀ {Δ : List sort_m} {p : OpenFormula (sig_m d) Δ}, HilbertDerivation T Δ p → ∃ c, receives_d C ax p c
  | _,_,.logical_axiom h => by
    refine ⟨node_l 0 (logical_code C h),fun k hk => ?_⟩
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ k => exact ⟨.logical_axiom h,by simp [proof_read]⟩
  | _,_,.theory_axiom hp => by
    obtain_dep ⟨i,hi,e⟩ := ha hp
    refine ⟨node_l 1 i,fun k hk => ?_⟩
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ k => exact ⟨.theory_axiom hi,by simp [proof_read,e]⟩
  | _,_,.modus_ponens h g => by
    obtain ⟨a,ha₁⟩ := proof_complete ha h
    obtain_dep ⟨b,hb⟩ := proof_complete ha g
    refine ⟨node_l 2 (pair_l a b),fun k hk => ?_⟩
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ k =>
      obtain_dep ⟨h,hx⟩ := ha₁ k (Nat.lt_of_lt_of_le (field_lt 2 a b).1 (Nat.le_of_lt_succ hk))
      obtain_dep ⟨g,hy⟩ := hb k (Nat.lt_of_lt_of_le (field_lt 2 a b).2 (Nat.le_of_lt_succ hk))
      exact ⟨.modus_ponens h g,by simp [proof_read,hx,hy]⟩
  | _,_,.forall_generalization (sort := sort_m.num) h => by
    obtain ⟨a,ha₁⟩ := proof_complete ha h
    refine ⟨node_l 3 a,fun k hk => ?_⟩
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ k =>
      obtain_dep ⟨h,hx⟩ := ha₁ k (Nat.lt_of_lt_of_le (right_lt 3 a) (Nat.le_of_lt_succ hk))
      exact ⟨.forall_generalization h,by simp [proof_read,hx]⟩
  | _,p,.free_strengthening (sort := sort_m.num) h => by
    obtain ⟨a,ha₁⟩ := proof_complete ha h
    refine ⟨node_l 4 (pair_l (fm_code C p) a),fun k hk => ?_⟩
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ k =>
      obtain_dep ⟨h,hx⟩ := ha₁ k (Nat.lt_of_lt_of_le (field_lt 4 (fm_code C p) a).2 (Nat.le_of_lt_succ hk))
      exact ⟨.free_strengthening h,by simp [proof_read,hx]⟩
  | Δ,_,.free_substitution (sourceFree := Θ) ρ (formula := p) h => by
    obtain ⟨a,ha₁⟩ := proof_complete ha h
    let b := args_code C (subst_args Θ ρ)
    refine ⟨node_l 5 (pair_l Θ.length (pair_l b a)),fun k hk => ?_⟩
    cases k with
    | zero => exact (Nat.not_lt_zero _ hk).elim
    | succ k =>
      have lt := Nat.lt_of_le_of_lt (pair_le b a).2 (field_lt 5 Θ.length (pair_l b a)).2
      obtain_dep ⟨h,hx⟩ := ha₁ k (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ hk))
      refine ⟨.free_substitution ρ h,?_⟩
      simp only [proof_read,node_pos,ite_false,tag_node,data_node,fst_pair_l,snd_pair_l]
      -- 先恢复源上下文，再恢复代入。两次运输都保留搭载的推导。
      let f (Γ : List sort_m) : Option (Checked T Δ) := do
        let ts ← args_at C [] Δ Γ b
        let ⟨p,h⟩ ← proof_read C ax Γ k a
        return ⟨p.substituteFree (subst_of ts),.free_substitution (subst_of ts) h⟩
      change f (ctx (fst_l (data_l (node_l 5 (pair_l Θ.length (pair_l b a)))))) = _
      have e : ctx (fst_l (data_l (node_l 5 (pair_l Θ.length (pair_l b a))))) = Θ := by
        rw [data_node,fst_pair_l,ctx_length]
      rw [e]
      let ret (τ : VariableSubstitution (sig_m d) Θ [] Δ) : Option (Checked T Δ) :=
        some ⟨p.substituteFree τ,.free_substitution τ h⟩
      have er : f Θ = ret (subst_of (subst_args Θ ρ)) := by
        unfold f b ret
        rw [args_at_code,hx] <;> rfl
      exact er.trans (congrArg ret (subst_roundtrip ρ))

/-- 证书必须解码为闭句 Hilbert 推导，且结论是矛盾。 -/
noncomputable def refute (T : Theory (sig_m d)) (ax : Axioms T) (n : Nat) : Bool :=
  ((proof_read C ax [] (n+1) n).map (fun p => decide
    (fm_code C p.1 = fm_code C (.falsum : Sentence (sig_m d))))).getD false

theorem refute_sound {T : Theory (sig_m d)} (ax : Axioms T) {n : Nat} (e : refute C T ax n = true) :
    Derives T [] (.falsum : Sentence (sig_m d)) := by
  cases h : proof_read C ax [] (n+1) n with
  | none => simp [refute,h] at e
  | some p =>
    have ep : fm_code C p.1 = fm_code C (.falsum : Sentence (sig_m d)) := by simpa [refute,h] using e
    exact Derives.of_provable ⟨p.2.castFormula (fm_inj C ep)⟩

/-- 每个内在反证都能被某个自然数证书发现。 -/
theorem refute_complete {T : Theory (sig_m d)} {ax : Axioms T} (ha : ax.Covers)
    (h : Derives T [] (.falsum : Sentence (sig_m d))) : ∃ n, refute C T ax n = true := by
  rcases h with ⟨p⟩
  change HilbertDerivation T [] (.falsum : Sentence (sig_m d)) at p
  obtain_dep ⟨c,hc⟩ := proof_complete C ha p
  obtain_dep ⟨w,hw⟩ := hc (c+1) (Nat.lt_succ_self c)
  exact ⟨c,by simp [refute,hw]⟩

end YesMetaZFC.Logic.Arithmetic.Effective
end _merged_1_Proof
