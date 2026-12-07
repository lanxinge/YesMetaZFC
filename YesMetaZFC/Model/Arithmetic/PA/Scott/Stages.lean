import YesMetaZFC.Model.Arithmetic.PA.Scott.Language
import YesMetaZFC.Model.Arithmetic.PA.StdBit

/-! # 集内完全理论的有限常量扩张 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.Effective Logic.Arithmetic.Recursive
open Logic.Arithmetic.NatPairing (pair_l)
open Logic.Arithmetic.PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l primitive_l code_m eval_l)
set_option autoImplicit false
local_alias "s" => sort_m.num
variable {S : (Nat → Bool) → Prop}

set_option genCtorIdx false in set_option genInjectivity false in set_option genSizeOf false in
structure Stage (S : (Nat → Bool) → Prop) (k : Nat) where
  code : Nat → Bool
  mem : S code
  mdl : Structure.{0,0,0,0} (fin_l k)
  sat : ∀ i, (sentence_l (const_m k) i).TrueIn mdl ↔ code i = true
  pa : Theory.Models (base_l.red mdl) Logic.Arithmetic.PA.theory_m

theorem Stage.truth {k : Nat} (a : Stage S k) (p : Sentence (fin_l k)) :
    p.TrueIn a.mdl ↔ a.code (fm_code (const_m k) p) = true := by simpa using a.sat (fm_code (const_m k) p)

private theorem realize_m {k : Nat} (hS : Scott_d S) {X : Nat → Bool} (hx : S X)
    (f : Stream (dom_l (K := Fin k))) {g : Nat → Nat} (hg : Rec_d g)
    (hf : ∀ i, g (pair_l (Oracle.bit_l X i) i) = opt_l (fm_code (const_m k)) (f i))
    (hc : Derives.Consistent (stream_d f) (free := []) [])
    (hp : ∀ {p}, Logic.Arithmetic.PA.theory_m p → stream_d f (base_l.fm p)) :
    ∃ a : Stage S k, Theory.Models a.mdl (stream_d f) := by
  obtain_dep ⟨r,U,hr,he,hu,_,hd,hc⟩ := scott_stream_m (const_m k) (const_symbol_m k) hS hx f hg hf hc
  obtain_dep ⟨M,hm⟩ := model_m (const_m k) hu
  have H : Theory.Models M (stream_d f) := fun p h => hm p (he h)
  refine ⟨⟨r,hr,M,fun i => ?_,fun p h => (base_l.true_m M p).mp (H _ (hp h))⟩,H⟩
  rw [← hc i]
  exact ⟨fun q => (hd _).resolve_right (fun hn => hm _ hn q),hm _⟩

theorem initial_m (hS : Scott_d S) : Nonempty (Stage S 0) := by
  obtain_dep ⟨X,hX⟩ := hS.inhabited_m
  let f : Stream (dom_l (K := Fin 0)) := fun i => (pa_stream_l i).map base_l.fm
  have cover {p : Sentence signature_m} (h : Logic.Arithmetic.PA.theory_m p) : stream_d f (base_l.fm p) := by
    obtain_dep ⟨i,hi⟩ := (pa_stream_m _).mpr h
    exact ⟨i,by simp [f,hi]⟩
  let M := base_expand_l standard_m (fun i : Fin 0 => i.elim0)
  have model : Theory.Models M (stream_d f) := by
    rintro p ⟨i,e⟩
    cases u : pa_ax_m i with
    | none => simp [f,pa_stream_l,u] at e
    | some q =>
      have eq : base_l.fm q.val = p := by simpa [f,pa_stream_l,u] using e
      rw [← eq,base_l.true_m,base_expand_red_m]
      exact pa_models_m _ q.property
  have val (i : Nat) : opt_l (fun p => fm_code arith_m p.val) (pa_ax_m i) = opt_l (fm_code (const_m 0)) (f i) := by
    cases e : pa_ax_m i <;> simp [f,pa_stream_l,e,opt_l,base_code_m (k := 0)]
  obtain_dep ⟨a,_⟩ := realize_m hS hX f (pa_ax_rec_m.comp_m (.prim_m .right))
    (fun i => (congrArg (fun j => opt_l (fun p => fm_code arith_m p.val) (pa_ax_m j))
      (snd_pair_l (Oracle.bit_l X i) i)).trans (val i))
    (fun d => d.sound model Env.empty (fun _ p => (List.not_mem_nil p).elim)) cover
  exact ⟨a⟩

/-- 用闭项把位公式的索引和编码数同时实例化。 -/
noncomputable def bit_sent (p : code_m) {K : Type} (j : K) (i : Nat) : Sentence (lang K) :=
  (base_l.fm (StdBit.bit_m p (.fvar .here) (.fvar (.there .here)))).substituteFree
    (subst_of (.cons (base_l.tm (numeral_m i)) (.cons (const_tm j) .nil)))

theorem bit_sent_m {K : Type} (M : Structure.{0,0,0,0} (lang K))
    (h : Theory.Models (base_l.red M) Logic.Arithmetic.PA.theory_m) (p : code_m) (hp : ∀ i, eval_l p i = 2^i)
    (j : K) (i : Nat) : (bit_sent p j i).TrueIn M ↔ StdBit.bit_d (A := base_l.red M) (const_val M j) i := by
  let A := base_l.red M
  let ρ := (Env.empty (M := A)).pushFree (const_val M j) |>.pushFree (Numeral.value_l i)
  let θ : OpenFormula signature_m [s,s] := StdBit.bit_m p (.fvar .here) (.fvar (.there .here))
  let t : Arguments (lang K) [] [] [s,s] := .cons (base_l.tm (numeral_m i)) (.cons (const_tm j) .nil)
  have e : (Env.empty (M := M)).pullback (Substitution.free_map (subst_of t)) = base_l.env ρ := by
    apply Env.ext
    · intro _ v; cases v
    · intro u v
      cases v with
      | here =>
        change (base_l.tm (numeral_m i)).eval Env.empty = Numeral.value_l (ℳ := A) i
        rw [← (base_l (K := K)).env_empty_m M,base_l.tm_eval_m,Numeral.eval_m]
      | there v => cases v with | here => rfl | there v => cases v
  change ((base_l.fm θ).substituteFree (subst_of t)).satisfies _ ↔ _
  rw [Formula.satisfies_substituteFree,e,base_l.sat_m]
  exact StdBit.bit_sat_m h p hp ρ (.fvar .here) (.fvar (.there .here)) i rfl

theorem bit_code_m {K : Type} (C : Symbols (func_m ⊕ K)) (base : ∀ i, C.code (.inl i) = arith_m.code i)
    (p : code_m) (j : K) :
    Rec_d (fun i => fm_code C (bit_sent p j i)) := by
  let θ : OpenFormula (lang K) [s,s] := base_l.fm (StdBit.bit_m p (.fvar .here) (.fvar (.there .here)))
  have e (i : Nat) : fm_code C (bit_sent p j i) = trans_at 4
      (node_l (tm_code arith_m (numeral_m (Γ := []) (Δ := []) i))
        (node_l (tm_code C (const_tm (Γ := []) (Δ := []) j)) 0))
      (fm_code C θ) := by
    unfold bit_sent
    rw [← trans_subst_m]
    simp only [args_code,(base_l (K := K)).tm_code_m arith_m C base]
    rfl
  simp only [e]
  exact trans_rec (.const_m 4) (Rec_d_node_m numeral_code_rec (.const_m _)) (.const_m _)

noncomputable def new_l (k : Nat) : Fin (k+2) := ⟨k,by omega⟩
noncomputable def real_l (k : Nat) : Fin (k+2) := ⟨k+1,by omega⟩
noncomputable def grow_l (k : Nat) := incl_l (Nat.le_add_right k 2)

noncomputable def wit_l {k : Nat} (w : Formula (fin_l k) [s] []) : Sentence (fin_l (k+2)) :=
  .imp ((grow_l k).fm (.existsE s w)) (((grow_l k).fm w).instantiateTop (const_tm (new_l k)))

noncomputable def signed_l {K : Type} (P : Sentence (lang K)) (b : Bool) : Sentence (lang K) := if b then P else .neg P

private noncomputable def next_l {k : Nat} (a : Stage S k) (p : code_m) (w : Formula (fin_l k) [s] []) (Y : Nat → Bool) :
    Stream (dom_l (K := Fin (k+2))) := fun i =>
  if i = 0 then some (wit_l w) else if i % 2 = 0 then
    (oracle_l (const_m k) a.code (i/2)).map (grow_l k).fm
  else some (signed_l (bit_sent p (real_l k) (i/2)) (Y (i/2)))

private theorem next_old {k : Nat} (a : Stage S k) (p : code_m) (w : Formula (fin_l k) [s] []) (Y : Nat → Bool)
    {q : Sentence (fin_l k)} (hq : q.TrueIn a.mdl) : stream_d (next_l a p w Y) ((grow_l k).fm q) := by
  let i := fm_code (const_m k) q
  have hi : i ≠ 0 := by cases q <;> simp [i,fm_code]; rename_i r _; exact nomatch r
  have e : a.code i = true := (a.truth _).mp hq
  refine ⟨2*i,?_⟩
  simp [next_l,show 2*i ≠ 0 by omega,show 2*i/2 = i by omega,show 2*i%2 = 0 by omega,oracle_l,e,i]

private theorem support_m {F : Type} {d : F → List sort_m} (f : Stream d) (l : List (Sentence (sig_m d)))
    (h : ∀ q ∈ l, stream_d f q) : ∃ b, ∀ q ∈ l, ∃ i < b, f i = some q := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons q l ih =>
    obtain_dep ⟨i,hi⟩ := h q List.mem_cons_self
    obtain_dep ⟨b,hb⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨max (i+1) b,fun p hp => ?_⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact ⟨i,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _),hi⟩
    · obtain_dep ⟨j,hj,e⟩ := hb p hp
      exact ⟨j,Nat.lt_of_lt_of_le hj (Nat.le_max_right _ _),e⟩

private theorem next_rec {k : Nat} (a : Stage S k) (p : code_m) (w : Formula (fin_l k) [s] []) (Y : Nat → Bool) :
    ∃ g : Nat → Nat, Rec_d g ∧ ∀ i,
      g (pair_l (Oracle.bit_l (fun j => if j%2 = 0 then a.code (j/2) else Y (j/2)) i) i) =
        opt_l (fm_code (const_m (k+2))) (next_l a p w Y i) := by
  let j (z : Nat) := snd_l z / 2
  let c (z : Nat) := fm_code (const_m (k+2)) (bit_sent p (real_l k) (j z))
  let g (z : Nat) := if snd_l z = 0 then fm_code (const_m (k+2)) (wit_l w)+1 else
    if snd_l z % 2 = 0 then
      if fst_l z = 1 then fm_code (const_m k) (sentence_l (d := const_dom_m) (const_m k) (j z))+1 else 0
    else if fst_l z = 1 then c z+1 else node_l 3 (c z)+1
  have l : Rec_d fst_l := .prim_m .left
  have r : Rec_d snd_l := .prim_m .right
  have hj : Rec_d j := (Rec_d.prim_m primitive_l.div_two_m).comp_m r
  have hc : Rec_d c := (bit_code_m (const_m (k+2)) (fun _ => rfl) p (real_l k)).comp_m hj
  have hp := (sentence_rec_m (const_symbol_m k)).comp_m hj
  refine ⟨g,r.if_eq_m (.const_m 0) (.const_m _)
    (((Rec_d.prim_m primitive_l.mod_two_m).comp_m r).if_eq_m (.const_m 0)
      (l.if_eq_m (.const_m 1) (hp.add_m (.const_m 1)) (.const_m 0))
      (l.if_eq_m (.const_m 1) (hc.add_m (.const_m 1)) ((Rec_d_node_m (.const_m 3) hc).add_m (.const_m 1)))),?_⟩
  intro i
  by_cases e : i=0
  · simp [g,next_l,e,opt_l]
  · by_cases h : i%2=0
    · cases t : a.code (i/2) <;> simp [g,next_l,e,h,t,j,Oracle.bit_l,oracle_l,opt_l,grow_l,incl_code_m]
    · cases t : Y (i/2) <;> simp [g,next_l,e,h,t,c,j,Oracle.bit_l,signed_l,opt_l,fm_code]

private theorem next_consistent {k : Nat} (a : Stage S k) (p : code_m) (hp : ∀ i, eval_l p i = 2^i)
    (w : Formula (fin_l k) [s] []) (Y : Nat → Bool) : Derives.Consistent (stream_d (next_l a p w Y)) (free := []) [] := by
  classical
  intro d
  obtain ⟨F⟩ := Derives.finiteTheorySupport d
  obtain_dep ⟨b,hb⟩ := support_m (next_l a p w Y) F.sentences F.subset
  obtain_dep ⟨r,_,hr⟩ := StdBit.pack_bits_m (fun i => Y i = true) b
  let M := a.mdl
  obtain ⟨v,hv⟩ : ∃ v : M.Carrier s, (.existsE s w : Sentence (fin_l k)).TrueIn M →
      w.satisfies ((Env.empty (M := M)).pushBound v) := by
    by_cases e : (.existsE s w : Sentence (fin_l k)).TrueIn M
    · obtain_dep ⟨v,hv⟩ := e
      exact ⟨v,fun _ => hv⟩
    · obtain ⟨v⟩ := M.nonempty s
      exact ⟨v,fun e' => (e e').elim⟩
  let vals (i : Nat) := if i = k then v else Numeral.value_l (ℳ := base_l.red M) r
  let E := expand_l M (Fin.val : Fin (k+2) → Nat) vals
  have red : (grow_l k).red E = M := expand_red_m _ M vals
  have ha : Theory.Models (base_l.red E) Logic.Arithmetic.PA.theory_m := a.pa
  have cv : const_val E (new_l k) = v := by simp [E,expand_const_m,new_l,vals] <;> rfl
  have cr : const_val E (real_l k) = Numeral.value_l (ℳ := base_l.red E) r := by
    rw [show const_val E (real_l k) = vals (k+1) from expand_const_m M _ vals (real_l k) (Nat.le_succ k)]
    simp [vals]
    rfl
  have old (q : Sentence (fin_l k)) : ((grow_l k).fm q).TrueIn E ↔ q.TrueIn M := by
    rw [Inc.true_m,red]
  have witness : (wit_l w).TrueIn E := by
    change ((grow_l k).fm (.existsE s w)).TrueIn E → (((grow_l k).fm w).instantiateTop (const_tm (new_l k))).TrueIn E
    intro e
    have t := hv ((old _).mp e)
    unfold Formula.TrueIn
    rw [Formula.satisfies_instantiateTop,const_eval_m,cv]
    have env : (grow_l k).env ((Env.empty (M := (grow_l k).red E)).pushBound v) = (Env.empty (M := E)).pushBound v := by
      apply Env.ext
      · intro _ j; cases j with | here => rfl | there j => cases j
      · intro _ j; cases j
    rw [← env, (grow_l k).sat_m]
    let P (p : Σ B : Structure.{0,0,0,0} (fin_l k), B.Carrier s) :=
      w.satisfies ((Env.empty (M := p.1)).pushBound p.2)
    have e : (⟨(grow_l k).red E,v⟩ : Σ B : Structure.{0,0,0,0} (fin_l k), B.Carrier s) = ⟨M,v⟩ :=
      Sigma.ext red (by rfl)
    exact (congrArg P e).mpr t
  have bits (i : Nat) (hi : i < b) : (signed_l (bit_sent p (real_l k) i) (Y i)).TrueIn E := by
    have e := (bit_sent_m E ha p hp (real_l k) i).trans ((cr ▸ StdBit.numeral_bit_m ha r i).trans (hr i hi))
    cases u : Y i <;> simp [signed_l,u,Formula.TrueIn,Formula.satisfies] at e ⊢
    · exact e
    · exact e
  have model : Theory.Models E (Theory.ofList F.sentences) := by
    intro q hq
    obtain_dep ⟨i,hi,e⟩ := hb q hq
    by_cases e₀ : i=0
    · have eq : wit_l w = q := by simpa [next_l,e₀] using e
      exact eq ▸ witness
    · by_cases eo : i%2=0
      · have z : a.code (i/2) = true := by
          cases u : a.code (i/2) <;> simp_all [next_l,oracle_l]
        have eq : (grow_l k).fm (sentence_l (const_m k) (i/2)) = q := by
          simpa [next_l,e₀,eo,oracle_l,z] using e
        exact eq ▸ (old _).mpr ((a.sat _).mpr z)
      · have eq : signed_l (bit_sent p (real_l k) (i/2)) (Y (i/2)) = q := by simpa [next_l,e₀,eo] using e
        exact eq ▸ bits (i/2) (by omega)
  exact F.derivation.sound model Env.empty (fun _ e => (List.not_mem_nil e).elim)

/-- 一次扩张同时保留旧完全理论、补一个 Henkin 见证并编码给定实数。 -/
theorem extend_m {k : Nat} (hS : Scott_d S) (a : Stage S k) (p : code_m) (hp : ∀ i, eval_l p i = 2^i)
    (w : Formula (fin_l k) [s] []) {Y : Nat → Bool} (hy : S Y) :
    ∃ b : Stage S (k+2), (∀ q : Sentence (fin_l k), q.TrueIn a.mdl → ((grow_l k).fm q).TrueIn b.mdl) ∧
      (wit_l w).TrueIn b.mdl ∧ ∀ i, (signed_l (bit_sent p (real_l k) i) (Y i)).TrueIn b.mdl := by
  obtain_dep ⟨g,hg,he⟩ := next_rec a p w Y
  have hpa {f : Sentence signature_m} (h : Logic.Arithmetic.PA.theory_m f) :
      stream_d (next_l a p w Y) (base_l.fm f) := by
    rw [← incl_base_m (Nat.le_add_right k 2)]
    exact next_old a p w Y ((base_l.true_m a.mdl f).mpr (a.pa f h))
  obtain_dep ⟨b,hb⟩ := realize_m hS (hS.join_m _ _ a.mem hy) (next_l a p w Y) hg he (next_consistent a p hp w Y) hpa
  exact ⟨b,fun q hq => hb _ (next_old a p w Y hq),hb _ ⟨0,by simp [next_l]⟩,
    fun i => hb _ ⟨2*i+1,by simp [next_l,show (2*i+1)/2=i by omega]⟩⟩

end YesMetaZFC.Model.Arithmetic.PA.Scott
