import YesMetaZFC.Model.Arithmetic.PA.Scott.Stages
import YesMetaZFC.Model.Arithmetic.PA.Scott.Witness
import YesMetaZFC.Model.Arithmetic.PA.Scott.StandardSystem

/-! # Scott 定理与可数标准系统 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott
open Logic FirstOrder Logic.Arithmetic Logic.Arithmetic.Effective Logic.Arithmetic.Recursive
open Logic.Arithmetic.NatPairing (pair_l pair_unpair_l)
open Logic.Arithmetic.PrimitiveRecursive (fst_l snd_l fst_pair_l snd_pair_l primitive_l)
set_option autoImplicit false
local notation "s" => sort_m.num

def countable_d (S : (Nat → Bool) → Prop) : Prop := ∃ e : Nat → {X // S X}, Function.Surjective e

private theorem level_m (i : Nat) : fst_l i ≤ 2*i := by
  have h := (pair_le (fst_l i) (snd_l i)).1
  rw [pair_unpair_l] at h
  omega

private def body_l (i : Nat) : Formula (fin_l (2*i)) [s] [] :=
  (incl_l (level_m i)).fm ((fm_at (const_m (fst_l i)) [s] [] (snd_l i)).getD .truth)

private theorem body_hit {m : Nat} (q : Formula (fin_l m) [s] []) (i : Nat)
    (e : i = pair_l m (fm_code (const_m m) q)) : (all_l (2*i)).fm (body_l i) = (all_l m).fm q := by
  subst i
  let j := fm_code (const_m m) q
  let read (k : Nat) := (all_l k).fm ((fm_at (const_m k) [s] [] j).getD .truth)
  calc
    _ = read (fst_l (pair_l m j)) := by
      unfold body_l read j
      rw [snd_pair_l]
      exact incl_all_m _ _
    _ = read m := congrArg read (fst_pair_l m j)
    _ = _ := by simp [read,j]

/-- 每阶段把一个集内实数和一个存在见证放进扩张。最终取见证常量的初等子模型。 -/
theorem scott_realize_m {S : (Nat → Bool) → Prop} (hS : Scott_d S) (hc : countable_d S) :
    ∃ A : Structure.{0,0,0,0} signature_m, Theory.Models A Logic.Arithmetic.PA.theory_m ∧
      (∃ e : Nat → num_l A, Function.Surjective e) ∧ (∃ a : num_l A, ¬ Numeral.Std_d a) ∧
      ∀ X, ssy_d A X ↔ S X := by
  classical
  obtain ⟨E,hE⟩ := hc
  obtain ⟨p,hp⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m (primitive_l.pow_two_m primitive_l.id_m)
  -- 偶数常量用作存在见证，奇数常量编码 Scott 集枚举中的实数。
  let next (n : Nat) (a : Stage S (2*n)) := extend_m hS a p (congrFun hp) (body_l n) (E n).property
  let a : ∀ n, Stage S (2*n) := Nat.rec (motive := fun n => Stage S (2*n))
    (Classical.choice (initial_m hS)) (fun n a => Classical.choose (next n a))
  have step (n : Nat) : (∀ q : Sentence (fin_l (2*n)), q.TrueIn (a n).mdl →
      ((grow_l (2*n)).fm q).TrueIn (a (n+1)).mdl) ∧
      (wit_l (body_l n)).TrueIn (a (n+1)).mdl ∧
      ∀ i, (signed_l (bit_sent p (real_l (2*n)) i) ((E n).val i)).TrueIn (a (n+1)).mdl :=
    Classical.choose_spec (next n (a n))
  let B (n : Nat) (q : Sentence (lang Nat)) :=
    ∃ r : Sentence (fin_l (2*n)), r.TrueIn (a n).mdl ∧ (all_l (2*n)).fm r = q
  let T : Theory (lang Nat) := fun q => ∃ n, B n q
  have grow {n m : Nat} (hn : n ≤ m) {q : Sentence (lang Nat)} (hq : B n q) : B m q := by
    induction hn with
    | refl => exact hq
    | @step m _ ih =>
      obtain ⟨r,hr,e⟩ := ih
      exact ⟨(grow_l (2*m)).fm r,(step m).1 r hr,(incl_all_m _ r).trans e⟩
  have cover (l : List (Sentence (lang Nat))) (h : ∀ q ∈ l, T q) : ∃ n, ∀ q ∈ l, B n q := by
    induction l with
    | nil => exact ⟨0,by simp⟩
    | cons q l ih =>
      obtain ⟨n,hn⟩ := h q List.mem_cons_self
      obtain ⟨m,hm⟩ := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      refine ⟨max n m,fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr
      · exact grow (Nat.le_max_left _ _) hn
      · exact grow (Nat.le_max_right _ _) (hm r hr)
  have con : Derives.Consistent T (free := []) [] := by
    intro d
    obtain ⟨F⟩ := Derives.finiteTheorySupport d
    obtain ⟨n,hn⟩ := cover F.sentences F.subset
    let U := expand_l (a n).mdl id (fun _ => zero_l (base_l.red (a n).mdl))
    have model : Theory.Models U (Theory.ofList F.sentences) := by
      intro q hq
      obtain ⟨r,hr,rfl⟩ := hn q hq
      apply ((all_l (2*n)).true_m U r).mpr
      have eq : (all_l (2*n)).red U = (a n).mdl := expand_all_m _ _
      exact eq.symm ▸ hr
    exact F.derivation.sound model Env.empty (fun _ e => (List.not_mem_nil e).elim)
  obtain ⟨M,hM⟩ := model_m nat_sym con
  have W : witnesses_d M := by
    intro q hq
    obtain ⟨r,hr⟩ := formula_bound q (Nat.lt_succ_self (fm_code nat_sym q))
    let n := pair_l (fm_code nat_sym q+1) (fm_code (const_m (fm_code nat_sym q+1)) r)
    let j := all_l (2*(n+1))
    let N := j.red M
    let w := (grow_l (2*n)).fm (body_l n)
    have e : j.fm w = q := (incl_all_m _ _).trans ((body_hit r n rfl).trans hr)
    have t : (wit_l (body_l n)).TrueIn N := (j.true_m M _).mp (hM _ ⟨n+1,_,(step n).2.1,rfl⟩)
    have sat (x : M.Carrier s) : w.satisfies ((Env.empty (M := N)).pushBound x) ↔
        q.satisfies ((Env.empty (M := M)).pushBound x) := by
      have k := j.sat_m ((Env.empty (M := N)).pushBound x) w
      rw [j.push_m,j.env_empty_m,e] at k
      exact k.symm
    have ht : (Formula.existsE s w).TrueIn N := hq.imp fun x hx => (sat x).mpr hx
    have out : (w.instantiateTop (const_tm (new_l (2*n)))).TrueIn N := t ht
    refine ⟨2*n,(sat _).mp ?_⟩
    unfold Formula.TrueIn at out
    rw [Formula.satisfies_instantiateTop,const_eval_m,all_const_m] at out
    exact out
  let V := (names_l W).structure_m
  let A := base_l.red V
  have H : Theory.Models V T := ((names_l W).models_iff_m (names_elem_m W) T).mpr hM
  have stage (n : Nat) (q : Sentence (fin_l (2*n))) :
      q.TrueIn ((all_l (2*n)).red V) ↔ q.TrueIn (a n).mdl := by
    have yes {r : Sentence (fin_l (2*n))} (hr : r.TrueIn (a n).mdl) :=
      ((all_l (2*n)).true_m V r).mp (H _ ⟨n,r,hr,rfl⟩)
    exact ⟨fun h => Classical.byContradiction (fun nn => yes (r := .neg q) nn h),yes⟩
  have ha : Theory.Models A Logic.Arithmetic.PA.theory_m := by
    intro q hq
    apply (base_l.true_m V q).mp
    exact H _ ⟨0,base_l.fm q,(base_l.true_m _ q).mpr ((a 0).pa q hq),all_base_m 0 q⟩
  let C (i : Nat) : num_l A := ⟨const_val M i,⟨i,rfl⟩⟩
  have cv (i : Nat) : const_val V i = C i := Subtype.ext rfl
  have surj : Function.Surjective C := by
    rintro ⟨x,hx⟩
    obtain ⟨i,e⟩ := hx
    exact ⟨i,Subtype.ext e⟩
  have bit {n : Nat} (j : Fin (2*n)) (i : Nat) :
      (bit_sent p j i).TrueIn ((all_l (2*n)).red V) ↔ StdBit.bit_d (C j.val) i := by
    have hm : Theory.Models (base_l.red ((all_l (2*n)).red V)) Logic.Arithmetic.PA.theory_m := ha
    have e := bit_sent_m ((all_l (2*n)).red V) hm p (congrFun hp) j i
    change _ ↔ StdBit.bit_d (A := A) (const_val V j.val) i at e
    rw [cv] at e
    exact e
  have ssy (X : Nat → Bool) : ssy_d A X ↔ S X := by
    -- 读回一个常量的标准位始终只查询包含它的某个完全理论。
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨j,rfl⟩ := surj x
      let n := j+1
      let k : Fin (2*n) := ⟨j,by omega⟩
      have e : (fun i => (a n).code (fm_code (const_m (2*n)) (bit_sent p k i))) = X := by
        funext i
        exact Bool.eq_iff_iff.mpr (((a n).truth _).symm.trans ((stage n _).symm.trans ((bit k i).trans (hx i))))
      apply hS.down_m (a n).code X (a n).mem
      exact e ▸ Oracle.query_m (a n).code (bit_code_m p k)
    · intro hX
      obtain ⟨n,hn⟩ := hE ⟨X,hX⟩
      refine ⟨C (2*n+1),fun i => ?_⟩
      have t := (stage (n+1) _).mpr ((step n).2.2 i)
      have v := bit (n := n+1) (real_l (2*n)) i
      have en : (E n).val = X := congrArg Subtype.val hn
      rw [en] at t
      cases h : X i <;> simp [signed_l,h,Formula.TrueIn,Formula.satisfies] at t ⊢
      · exact fun b => t (v.mpr b)
      · exact v.mp t
  have one : S (fun _ => true) := hS.down_m (E 0).val _ (E 0).property (Oracle.pure_m _ (Rec_d.const_m 1))
  obtain ⟨b,hb⟩ := (ssy (fun _ => true)).mpr one
  have non : ¬ Numeral.Std_d b := by
    rintro ⟨n,rfl⟩
    have h := (StdBit.numeral_bit_m ha n n).mp ((hb n).mpr rfl)
    rw [Nat.testBit_lt_two_pow (Nat.lt_two_pow_self (n := n))] at h
    contradiction
  exact ⟨A,ha,⟨C,surj⟩,⟨b,non⟩,ssy⟩

/-- Scott 定理。可数 Scott 集恰是可数非标准 PA 模型的标准系统。 -/
theorem scott_iff_m (S : (Nat → Bool) → Prop) : Scott_d S ∧ countable_d S ↔
    ∃ A : Structure.{0,0,0,0} signature_m, Theory.Models A Logic.Arithmetic.PA.theory_m ∧
      (∃ e : Nat → num_l A, Function.Surjective e) ∧ (∃ a : num_l A, ¬ Numeral.Std_d a) ∧
      ∀ X, ssy_d A X ↔ S X := by
  refine ⟨fun ⟨h,c⟩ => scott_realize_m h c,?_⟩
  rintro ⟨A,h,⟨f,hf⟩,non,e⟩
  have eq : ssy_d A = S := funext fun X => propext (e X)
  refine ⟨eq ▸ ssy_scott_m h non,?_⟩
  classical
  let c (i : Nat) (k : Nat) := decide (StdBit.bit_d (f i) k)
  refine ⟨fun i => ⟨c i,(e _).mp ⟨f i,fun j => by simp [c]⟩⟩,?_⟩
  rintro ⟨X,hX⟩
  obtain ⟨a,ha⟩ := (e X).mpr hX
  obtain ⟨i,rfl⟩ := hf a
  refine ⟨i,Subtype.ext (funext fun j => Bool.eq_iff_iff.mpr ?_)⟩
  simpa [c] using ha j

end YesMetaZFC.Model.Arithmetic.PA.Scott
