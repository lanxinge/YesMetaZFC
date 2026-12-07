import YesMetaZFC.Logic.Arithmetic.Effective.Transform

/-! # 有限 Hilbert 检查器的递归数值实现 -/
namespace YesMetaZFC.Logic.Arithmetic.Effective
open FirstOrder NatPairing PrimitiveRecursive Recursive Prog
set_option autoImplicit false
local_alias "s" => sort_m.num
variable {F : Type} {d : F → List sort_m} {C : Symbols F} (h : SymbolRec C d)
local_alias "σ" => sig_m d

noncomputable def parse_p (q b f a n : Prog) : Prog :=
  .bin (fun z => decode_l h (fst_l z+1) (snd_l z))
    (decode_rec h ((Rec_d.prim_m .left).add_m (.const_m 1)) (.prim_m .right)) n (state_p q b f a n)

private noncomputable def change_p (m a n : Prog) : Prog :=
  (m.pair (a.pair n)).app _ (trans_rec (.prim_m .left) (Rec_d.prim_m (primitive_l.fst_m .right))
    (.prim_m (primitive_l.snd_m .right)))

@[simp] theorem parse_val (r : Nat → Nat) (e : Nat) (q b f a n : Prog) :
    (parse_p h q b f a n).value r e =
      decode_l h (n.value r e+1) (state_l (q.value r e) (b.value r e) (f.value r e) (a.value r e) (n.value r e)) := by
  simp [parse_p,Prog.value]

@[simp] private theorem change_val (r : Nat → Nat) (e : Nat) (m a n : Prog) :
    (change_p m a n).value r e = trans_at (m.value r e) (a.value r e) (n.value r e) := by
  simp [change_p]

private noncomputable def bi (i : Nat) (p q : Prog) : Prog := node (lit i) (p.pair q)
private noncomputable def imp (p q : Prog) : Prog := bi 6 p q
private noncomputable def bot : Prog := node (lit 0) (lit 0)
private noncomputable def neg (p : Prog) : Prog := node (lit 3) p
private noncomputable def close_p (i : Nat) (p : Prog) : Prog := node (lit i) (change_p (lit 2) (lit 0) p)
private noncomputable def inst_p (p t : Prog) : Prog := change_p (lit 3) t p
private noncomputable def weak_p (p : Prog) : Prog := change_p (lit 1) (lit 0) p

private noncomputable def logical_p : Prog :=
  let x := var 0
  let f := x.left
  let n := x.right
  let p := n.data
  let fm b c n := parse_p h (lit 2) b c (lit 0) n
  let u := fm (lit 0) f
  let t n := parse_p h (lit 0) (lit 0) f (lit 0) n
  let b := fm (lit 1) f
  let a := fm (lit 0) (f.add (lit 1))
  let one r := (u p).opt1 r
  let two r := (u p.left).opt2 (u p.right) r
  let three r := (u p.left).guardP ((u p.right.left).opt2 (u p.right.right) (fun q r' =>
    r ((u p.left).sub (lit 1)) q r'))
  .branch n (switch n.tag [
    three (fun p q r => imp (imp p (imp q r)) (imp (imp p q) (imp p r))),
    one (fun p => imp p (imp p p)),
    two (fun p q => imp p (imp q p)),
    two (fun p q => imp p (imp (neg p) q)),
    one (fun p => imp (imp (neg p) p) p),
    two (fun p q => imp (neg p) (imp p q)),
    two (fun p q => imp (imp p q) (imp (imp (neg p) q) q)),
    (node (lit 1) (lit 0)).someP,
    one (fun p => imp bot p),
    one (fun p => imp (imp p bot) (neg p)),
    one (fun p => imp p (imp (neg p) bot)),
    two (fun p q => imp p (imp q (bi 4 p q))),
    two (fun p q => imp (bi 4 p q) p),
    two (fun p q => imp (bi 4 p q) q),
    two (fun p q => imp p (bi 5 p q)),
    two (fun p q => imp q (bi 5 p q)),
    three (fun p q r => imp (imp p r) (imp (imp q r) (imp (bi 5 p q) r))),
    two (fun p q => imp (imp p q) (imp (imp q p) (bi 7 p q))),
    two (fun p q => imp (bi 7 p q) (imp p q)),
    two (fun p q => imp (bi 7 p q) (imp q p)),
    (b p.left).opt2 (t p.right) (fun q r => imp (node (lit 8) q) (inst_p q r)),
    (a p.left).opt2 (a p.right) (fun q r => imp (close_p 8 (imp q r)) (imp (close_p 8 q) (close_p 8 r))),
    one (fun p => imp p (close_p 8 (weak_p p))),
    (b p.left).opt2 (t p.right) (fun q r => imp (inst_p q r) (node (lit 9) q)),
    (a p.left).opt2 (u p.right) (fun q r => imp (close_p 8 (imp q (weak_p r))) (imp (close_p 9 q) r)),
    (t p.left).guardP ((t p.right.left).opt2 (b p.right.right) (fun r q =>
      let t := (t p.left).sub (lit 1)
      imp (bi 2 t r) (imp (inst_p q t) (inst_p q r)))),
    (t p).opt1 (fun p => bi 2 p p)]) (lit 0)

noncomputable def logic_l (f n : Nat) : Nat := (logical_p h).compute 1 (pair_l f n)

theorem logic_rec {f n : Nat → Nat} (hf : Rec_d f) (hn : Rec_d n) :
    Rec_d (fun z => logic_l h (f z) (n z)) := (logical_p h).compute_rec (.const_m 1) (hf.pair_m hn)

private theorem abs_imp {Δ : List sort_m} (p q : Formula σ [] (s::Δ)) :
    trans_at 2 0 (node_l 6 (pair_l (fm_code C p) (fm_code C q))) = fm_code C (Formula.imp p q).abstractFreeTop :=
  trans_abs_m C (.imp p q)

theorem logic_eq_m (Δ : List sort_m) (n : Nat) :
    logic_l h Δ.length n = opt_l (fun p : Logical d Δ => fm_code C p.1) (logical_at C Δ n) := by
  have f₀ (i : Nat) : decode_l h (i+1) (state_l 2 0 Δ.length 0 i) = opt_l (fm_code C) (fm_at (d := d) C [] Δ i) :=
    (decode_eq_m h (i+1)).2.2 [] Δ i
  have f₁ (i : Nat) : decode_l h (i+1) (state_l 2 1 Δ.length 0 i) = opt_l (fm_code C) (fm_at (d := d) C [s] Δ i) :=
    (decode_eq_m h (i+1)).2.2 [s] Δ i
  have f₂ (i : Nat) : decode_l h (i+1) (state_l 2 0 (Δ.length+1) 0 i) =
      opt_l (fm_code C) (fm_at (d := d) C [] (s::Δ) i) := (decode_eq_m h (i+1)).2.2 [] (s::Δ) i
  have t₀ (i : Nat) : decode_l h (i+1) (state_l 0 0 Δ.length 0 i) = opt_l (tm_code C) (tm_at (d := d) C [] Δ i) :=
    (decode_eq_m h (i+1)).1 [] Δ i
  unfold logic_l
  rw [Prog.compute_step]
  by_cases zn : n=0
  · simp [logical_p,logical_at,Prog.value,zn,opt_l]
  · match et : tag_l n with
    | 0 | 16 =>
      simp [logical_p,logical_at,Prog.value,zn,et,Prog.opt1,Prog.opt2,f₀,bi,imp]
      cases fm_at C [] Δ (fst_l (data_l n)) <;> cases fm_at C [] Δ (fst_l (snd_l (data_l n))) <;>
        cases fm_at C [] Δ (snd_l (snd_l (data_l n))) <;> simp [opt_l,fm_code]
    | 1 | 4 | 8 | 9 | 10 =>
      simp [logical_p,logical_at,Prog.value,zn,et,Prog.opt1,f₀,bi,imp,bot,neg]
      cases fm_at C [] Δ (data_l n) <;> simp [opt_l,fm_code]
    | 2 | 3 | 5 | 6 | 11 | 12 | 13 | 14 | 15 | 17 | 18 | 19 =>
      simp [logical_p,logical_at,Prog.value,zn,et,Prog.opt1,Prog.opt2,f₀,bi,imp,neg]
      cases fm_at C [] Δ (fst_l (data_l n)) <;> cases fm_at C [] Δ (snd_l (data_l n)) <;> simp [opt_l,fm_code]
    | 7 => simp [logical_p,logical_at,Prog.value,zn,et,opt_l,fm_code]
    | 20 | 23 =>
      simp [logical_p,logical_at,Prog.value,zn,et,Prog.opt1,Prog.opt2,f₁,t₀,bi,imp,inst_p]
      cases fm_at C [s] Δ (fst_l (data_l n)) <;> cases tm_at C [] Δ (snd_l (data_l n)) <;>
        simp [opt_l,fm_code,trans_inst_m]
    | 21 =>
      simp [logical_p,logical_at,Prog.value,zn,et,Prog.opt1,Prog.opt2,f₂,bi,imp,close_p]
      cases fm_at C [] (s::Δ) (fst_l (data_l n)) <;> cases fm_at C [] (s::Δ) (snd_l (data_l n)) <;>
        simp [opt_l,fm_code,trans_abs_m,Formula.forallFreeTop,abs_imp]
    | 22 =>
      simp [logical_p,logical_at,Prog.value,zn,et,Prog.opt1,f₀,bi,imp,close_p,weak_p]
      cases fm_at C [] Δ (data_l n) <;>
        simp [opt_l,fm_code,trans_weak_m,trans_abs_m,Formula.forallFreeTop]
    | 24 =>
      simp [logical_p,logical_at,Prog.value,zn,et,Prog.opt1,Prog.opt2,f₂,f₀,bi,imp,close_p,weak_p]
      cases fm_at C [] (s::Δ) (fst_l (data_l n)) <;> cases fm_at C [] Δ (snd_l (data_l n)) <;>
        simp [opt_l,fm_code,trans_weak_m,trans_abs_m,Formula.forallFreeTop,Formula.existsFreeTop,abs_imp]
    | 25 =>
      simp [logical_p,logical_at,Prog.value,zn,et,Prog.opt1,Prog.opt2,f₁,t₀,bi,imp,inst_p]
      cases tm_at C [] Δ (fst_l (data_l n)) <;> cases tm_at C [] Δ (fst_l (snd_l (data_l n))) <;>
        cases fm_at C [s] Δ (snd_l (snd_l (data_l n))) <;> simp [opt_l,fm_code,trans_inst_m]
    | 26 =>
      simp [logical_p,logical_at,Prog.value,zn,et,Prog.opt1,t₀,bi]
      cases tm_at C [] Δ (data_l n) <;> simp [opt_l,fm_code]
    | j+27 => simp [logical_p,logical_at,Prog.value,zn,et,opt_l]

/-- 标签沿用 `proof_read`，依次检查逻辑公理、理论公理、分离、全称化、加强和代入。 -/
private noncomputable def proof_p {ax : Nat → Nat} (ha : Rec_d ax) : Prog :=
  let x := var 0
  let a := x.left
  let f := x.right.left
  let n := x.right.right
  let p := n.data
  let c := lit 0
  let read f n := call (a.pair (f.pair n))
  let f' := f.add (lit 1)
  .branch n (switch n.tag [
    (f.pair p).app (fun z => logic_l h (fst_l z) (snd_l z)) (logic_rec h (.prim_m .left) (.prim_m .right)),
    ((a.pair p).app ax ha).opt1 (change_p c c),
    (read f p.left).guardP ((read f p.right).guardP
      (let q := (read f p.right).sub (lit 1)
       (q.tag.eq (lit 6)).guardP ((q.data.left.eq ((read f p.left).sub (lit 1))).guardP q.data.right.someP))),
    (read f' p).opt1 (close_p 8),
    let q := parse_p h (lit 2) c f c p.left
    q.guardP ((read f' p.right).guardP
      ((weak_p (q.sub (lit 1))).someP.eq (read f' p.right) |>.guardP q)),
    (parse_p h (lit 1) c f p.left p.right.left).opt2 (read p.left p.right.right)
      (fun ts φ => change_p (lit 4) ts φ)]) c

noncomputable def proof_l {ax : Nat → Nat} (ha : Rec_d ax) (a f k n : Nat) : Nat :=
  (proof_p h ha).compute k (pair_l a (pair_l f n))

theorem proof_rec {ax a f k n : Nat → Nat} (ha : Rec_d ax) (hm : Rec_d a) (hf : Rec_d f)
    (hk : Rec_d k) (hn : Rec_d n) : Rec_d (fun z => proof_l h ha (a z) (f z) (k z) (n z)) :=
  (proof_p h ha).compute_rec hk (hm.pair_m (hf.pair_m hn))

/-- 当公理地址的返回码一致时，整个证明检查逐步保持一致。 -/
theorem proof_eq_m {T : Theory σ} (ax : Axioms T) {f : Nat → Nat} (hf : Rec_d f) (a : Nat)
    (ha : ∀ i, f (pair_l a i) = opt_l (fun p : {p : Sentence σ // T p} => fm_code C p.val) (ax i))
    (k : Nat) : ∀ Δ n,
    proof_l h hf a Δ.length k n = opt_l (fun p : Checked T Δ => fm_code C p.1) (proof_read C ax Δ k n) := by
  induction k with
  | zero => intro _ _; rfl
  | succ k ih =>
    intro Δ n
    have hf₀ (j : Nat) : decode_l h (j+1) (state_l 2 0 Δ.length 0 j) = opt_l (fm_code C) (fm_at (d := d) C [] Δ j) :=
      (decode_eq_m h (j+1)).2.2 [] Δ j
    have ha₀ (t j : Nat) : decode_l h (j+1) (state_l 1 0 Δ.length t j) =
        opt_l (args_code C) (args_at (d := d) C [] Δ (ctx t) j) := by
      simpa only [List.length_replicate,List.length_nil,args_at] using (decode_eq_m h (j+1)).2.1 [] Δ (ctx t) j
    have ih₁ (j : Nat) := ih (s::Δ) j
    have ih₂ (t j : Nat) := ih (ctx t) j
    simp only [List.length_cons] at ih₁
    simp only [List.length_replicate] at ih₂
    let R := (proof_p h hf).compute k
    have recR (t j : Nat) : R (pair_l a (pair_l t j)) = proof_l h hf a t k j := rfl
    have step : proof_l h hf a Δ.length (k+1) n =
        (proof_p h hf).value R (pair_l (pair_l a (pair_l Δ.length n)) 0) :=
      Prog.compute_step _ _ _
    rw [step]
    by_cases en : n = 0
    · simp [proof_p,proof_read,Prog.value,en,opt_l]
    · match et : tag_l n with
      | 0 =>
        simp [proof_p,proof_read,Prog.value,en,et,logic_eq_m h Δ,Prog.app]
        cases logical_at C Δ (data_l n) <;> simp [opt_l]
      | 1 =>
        simp [proof_p,proof_read,Prog.value,en,et,ha,Prog.opt1,Prog.app]
        cases ax (data_l n) with
        | none => simp [opt_l]
        | some p => simpa [opt_l] using trans_closed_m C (g := Δ) p.val
      | 2 =>
        simp [proof_p,proof_read,Prog.value,en,et,recR,ih Δ]
        cases proof_read C ax Δ k (fst_l (data_l n)) with
        | none => simp [opt_l]
        | some x =>
          cases proof_read C ax Δ k (snd_l (data_l n)) with
          | none => simp [opt_l]
          | some y =>
            obtain_dep ⟨x,hx⟩ := x
            match y with
            | ⟨.imp p q,hy⟩ => by_cases e : fm_code C x = fm_code C p <;> simp [opt_l,fm_code,align,e,Ne.symm]
            | ⟨.falsum,_⟩ | ⟨.truth,_⟩ | ⟨.equal _ _,_⟩ => simp [opt_l,fm_code]
            | ⟨.neg _,_⟩ | ⟨.conj _ _,_⟩ | ⟨.disj _ _,_⟩ | ⟨.iff _ _,_⟩ => simp [opt_l,fm_code]
            | ⟨.forallE _ _,_⟩ | ⟨.existsE _ _,_⟩ => simp [opt_l,fm_code]
            | ⟨.rel r _,_⟩ => exact nomatch r
      | 3 =>
        simp [proof_p,proof_read,Prog.value,en,et,recR,ih₁,Prog.opt1,close_p]
        cases proof_read C ax (s::Δ) k (data_l n) <;> simp [opt_l,fm_code,Formula.forallFreeTop,trans_abs_m]
      | 4 =>
        simp [proof_p,proof_read,Prog.value,en,et,recR,ih₁,hf₀,weak_p]
        cases fm_at C [] Δ (fst_l (data_l n)) with
        | none => simp [opt_l]
        | some p =>
          cases proof_read C ax (s::Δ) k (snd_l (data_l n)) with
          | none => simp [opt_l]
          | some q =>
            by_cases e : fm_code C q.1 = fm_code C (p.weakenFree s) <;> simp [opt_l,trans_weak_m,align,e,Ne.symm]
      | 5 =>
        simp [proof_p,proof_read,Prog.value,en,et,recR,ih₂,ha₀,Prog.opt1,Prog.opt2]
        cases args_at C [] Δ (ctx (fst_l (data_l n))) (fst_l (snd_l (data_l n))) <;>
          cases proof_read C ax (ctx (fst_l (data_l n))) k (snd_l (snd_l (data_l n))) <;>
          simp [opt_l,trans_subst_m]
      | j+6 => simp [proof_p,proof_read,Prog.value,en,et,opt_l]

end YesMetaZFC.Logic.Arithmetic.Effective
