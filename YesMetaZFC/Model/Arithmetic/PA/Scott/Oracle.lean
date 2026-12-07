import YesMetaZFC.Logic.Arithmetic.Recursive.Ideal
import YesMetaZFC.Model.Arithmetic.PA.StdBit

/-! # PA 模型中的相对递归证书 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott
open Logic FirstOrder Logic.Arithmetic
open Logic.Arithmetic.NatPairing (pair_l pair_unpair_l)
open Logic.Arithmetic.PrimitiveRecursive (fst_l snd_l code_m eval_l complete_m primitive_l run_l)
open Logic.Arithmetic.Recursive
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
local_alias "N" => Numeral.value_l (ℳ := A)
local_alias "s" => sort_m.num
local_alias "B" => Logic.Arithmetic.History.binary_m

/-- 标准系统采用模型数的二进制标准位。 -/
noncomputable def ssy_d (A : Structure.{0,0,0,u} signature_m) (X : Nat → Bool) : Prop :=
  ∃ a : num_l A, ∀ i, StdBit.bit_d a i ↔ X i = true

/-- 奇数位全部取一的模型数无法等于任何标准数码。 -/
theorem marked_nonstd_m (h : Theory.Models A Logic.Arithmetic.PA.theory_m) {a : num_l A} {X : Nat → Bool}
    (bits : ∀ i, StdBit.bit_d a i ↔ Oracle.join_l X (fun _ => true) i=true) : ¬Numeral.Std_d a := by
  rintro ⟨n, rfl⟩
  let j := 2*n+1
  have one := (StdBit.numeral_bit_m h n j).mp ((bits j).mpr (by simp [Oracle.join_l, j]))
  have hi : n < 2^j := Nat.lt_of_le_of_lt (by dsimp [j]; omega) Nat.lt_two_pow_self
  rw [Nat.testBit_lt_two_pow hi] at one
  cases one

private noncomputable def prm_m {Γ Δ : SortContext signature_m} : Term signature_m Γ Δ s :=
  match Δ with
  | .num :: .num :: _ => .fvar (.there .here)
  | _ => zero_m

private noncomputable def Rel (A : Structure.{0,0,0,u} signature_m) := num_l A → num_l A → num_l A → Prop

private noncomputable def sat_d (G : B) (R : Rel A) : Prop :=
  ∀ {Γ Δ} (ρ : Env A Γ (s::s::Δ)) (x y : Term signature_m Γ (s::s::Δ) s),
    (G x y).satisfies ρ ↔ R (ρ.freeVal (.there .here)) (x.eval ρ) (y.eval ρ)

private noncomputable def fun_d (R : Rel A) : Prop := ∀ a x y z, R a x y → R a x z → y = z

variable (h : Theory.Models A Logic.Arithmetic.PA.theory_m)

include h in
/-- 相对程序在模型内复用配对、复合与 β 历史。实际查询读取固定参数的位。 -/
private theorem prim_m {X : Nat → Bool} {f : Nat → Nat} (hf : Oracle.Prim X f) :
    ∃ (G : B) (R : Rel A), sat_d G R ∧ fun_d R ∧
      ∀ a : num_l A, (∀ i, StdBit.bit_d a i ↔ X i = true) → ∀ i, R a (N i) (N (f i)) := by
  induction hf with
  | pure hf =>
    obtain ⟨c,rfl⟩ := complete_m hf
    exact ⟨Logic.Arithmetic.PrimitiveRecursive.graph_m c, fun _ => PrimitiveRecursive.relation_l c,
      fun ρ x y => PrimitiveRecursive.graph_sat_m c ρ x y,
      fun _ _ _ _ => PrimitiveRecursive.unique_m h c, fun _ _ => PrimitiveRecursive.numeral_m h c⟩
  | bit =>
    obtain_dep ⟨c,e⟩ := complete_m (primitive_l.pow_two_m primitive_l.id_m)
    let p (a x : num_l A) := StdBit.read_l c x a
    let G : B := fun x y => .disj (.conj (StdBit.bit_m c x prm_m) (.equal y (numeral_m 1)))
      (.conj (.neg (StdBit.bit_m c x prm_m)) (.equal y zero_m))
    refine ⟨G,fun a x y => (p a x ∧ y = N 1) ∨ (¬ p a x ∧ y = N 0),?_,?_,?_⟩
    · intro Γ Δ ρ x y
      simp only [G,Formula.satisfies,StdBit.read_sat_m,Numeral.eval_m]
      rfl
    · intro a x y z hy hz
      rcases hy with ⟨t,rfl⟩ | ⟨t,rfl⟩ <;> rcases hz with ⟨r,e⟩ | ⟨r,e⟩
      · exact e.symm
      · exact (r t).elim
      · exact (t r).elim
      · exact e.symm
    · intro a ha i
      have b : p a (N i) ↔ X i = true :=
        (StdBit.read_numeral_m h c (congrFun e) a i).trans (ha i)
      cases z : X i <;> simp [Oracle.bit_l,z,b]
  | @comp f g _ _ hf hg =>
    obtain_dep ⟨F,R,hF,uF,nF⟩ := hf
    obtain_dep ⟨G,S,hG,uG,nG⟩ := hg
    refine_pack ⟨Logic.Arithmetic.PrimitiveRecursive.comp_m F G,fun a x y => ∃ v, S a x v ∧ R a v y,?_,?_,?_⟩
    · intro Γ Δ ρ x y
      unfold sat_d at hF hG
      simp only [Logic.Arithmetic.PrimitiveRecursive.comp_m,Formula.satisfies,hF,hG,Term.eval_weakenBound]
      rfl
    · rintro a x y z ⟨v,hv,hy⟩ ⟨w,hw,hz⟩
      obtain rfl := uG a x v w hv hw
      exact uF a v y z hy hz
    · exact fun a ha i => ⟨_,nG a ha i,nF a ha (g i)⟩
  | @pair f g _ _ hf hg =>
    obtain_dep ⟨F,R,hF,uF,nF⟩ := hf
    obtain_dep ⟨G,S,hG,uG,nG⟩ := hg
    refine_pack ⟨Logic.Arithmetic.PrimitiveRecursive.pair_m F G,
      fun a x y => ∃ v w, R a x v ∧ S a x w ∧ Pairing.graph_l v w y,?_,?_,?_⟩
    · intro Γ Δ ρ x y
      unfold sat_d at hF hG
      simp only [Logic.Arithmetic.PrimitiveRecursive.pair_m,Formula.satisfies,hF,hG,Pairing.graph_sat_m,Term.eval_weakenBound]
      rfl
    · rintro a x y z ⟨v,w,hv,hw,hy⟩ ⟨p,q,hp,hq,hz⟩
      obtain rfl := uF a x v p hv hp
      obtain rfl := uG a x w q hw hq
      exact Pairing.unique_m hy hz
    · exact fun a ha i => ⟨_,_,nF a ha i,nG a ha i,Numeral.pair_m h _ _⟩
  | @prec f g _ _ hf hg =>
    obtain_dep ⟨F,R,hF,uF,nF⟩ := hf
    obtain_dep ⟨G,S,hG,uG,nG⟩ := hg
    let T (a : num_l A) := PrimitiveRecursive.iteration_l (S a)
    refine_pack ⟨Logic.Arithmetic.PrimitiveRecursive.prec_m F G,
      fun a x y => ∃ v k, Pairing.graph_l v k x ∧ History.graph_l (R a) (T a) v k y,?_,?_,?_⟩
    · intro Γ Δ ρ x y
      unfold sat_d at hF hG
      simp only [Logic.Arithmetic.PrimitiveRecursive.prec_m, Logic.Arithmetic.History.graph_m,
        Logic.Arithmetic.History.initial_m, Logic.Arithmetic.History.steps_m, Logic.Arithmetic.History.transition_m,
        Logic.Arithmetic.PrimitiveRecursive.iteration_m, T, PrimitiveRecursive.iteration_l,
        Formula.satisfies, hF,hG, Pairing.graph_sat_m, Beta.graph_sat_m,
        lt_sat_m, Term.eval_weakenBound, zero_m, succ_m, Term.eval, Arguments.eval, History.graph_l]
      rfl
    · rintro a x y z ⟨v,k,hv,hy⟩ ⟨w,j,hw,hz⟩
      obtain ⟨rfl,rfl⟩ := Pairing.injective_m (PA.delta_models_m h) v k w j hv hw
      apply History.unique_m h (uF a) _ hy hz
      rintro p i b d e ⟨q,r,hq,hr,hd⟩ ⟨q',r',hq',hr',he⟩
      obtain rfl := Pairing.unique_m hq hq'
      obtain rfl := Pairing.unique_m hr hr'
      exact uG a r d e hd he
    · intro a ha i
      have step (v k : Nat) : History.graph_l (R a) (T a) (N v) (N k) (N (run_l f g v k)) := by
        induction k with
        | zero => exact History.zero_m (R a) (T a) h (nF a ha v)
        | succ k ih =>
          apply History.step_m (R a) (T a) h ih
          exact ⟨_,_,Numeral.pair_m h _ _,Numeral.pair_m h _ _,nG a ha _⟩
      exact ⟨_,_,by simpa only [pair_unpair_l] using Numeral.pair_m h (fst_l i) (snd_l i),step _ _⟩

private noncomputable def cert_m (G : B) (j : Nat) {Γ Δ : SortContext signature_m}
    (x t : Term signature_m Γ Δ s) : Formula signature_m Γ Δ :=
  .existsE s (.existsE s (.conj
    (Logic.Arithmetic.Pairing.graph_m ((x.weakenBound s).weakenBound s) (numeral_m j) (.bvar (.there .here)))
    (.conj (Logic.Arithmetic.Pairing.graph_m (.bvar (.there .here)) ((t.weakenBound s).weakenBound s) (.bvar .here))
      (G (.bvar .here) (numeral_m 1)))))

private noncomputable def cert_d (R : Rel A) (a x t : num_l A) (j : Nat) : Prop :=
  ∃ p q, Pairing.graph_l x (N j) p ∧ Pairing.graph_l p t q ∧ R a q (N 1)

private theorem cert_sat (G : B) (R : Rel A) (hg : sat_d G R) {Γ Δ : SortContext signature_m}
    (ρ : Env A Γ (s::s::Δ)) (x t : Term signature_m Γ (s::s::Δ) s) (j : Nat) :
    (cert_m G j x t).satisfies ρ ↔ cert_d R (ρ.freeVal (.there .here)) (x.eval ρ) (t.eval ρ) j := by
  unfold sat_d at hg
  simp only [cert_m,cert_d,Formula.satisfies,Pairing.graph_sat_m,Term.eval_weakenBound,Numeral.eval_m,hg]
  rfl

include h in
/-- 用较早的正反证书决定标准输入，随后将这个带参数的迹重新编码成一个模型数。 -/
theorem ssy_down_m (non : ∃ a : num_l A, ¬ Numeral.Std_d a) {X Y : Nat → Bool}
    (hx : ssy_d A X) (hy : Oracle.Rec_d X (Oracle.bit_l Y)) : ssy_d A Y := by
  obtain_dep ⟨a,ha⟩ := hx
  obtain_dep ⟨v,hv,ev⟩ := hy
  obtain_dep ⟨G,R,hG,uG,nG⟩ := prim_m h hv
  have ok (i t j : Nat) : cert_d R a (N i) (N t) j ↔ v (pair_l (pair_l i j) t) = 1 := by
    let p := pair_l i j
    let q := pair_l p t
    have hp := Numeral.pair_m h i j
    have hq := Numeral.pair_m h p t
    have z := nG a ha q
    refine ⟨?_,fun e => ⟨N p,N q,hp,hq,by simpa only [show v q = 1 from e] using z⟩⟩
    rintro ⟨p',q',hp',hq',hq''⟩
    have ep : p' = N p := Pairing.unique_m hp' hp
    have eq : q' = N q := Pairing.unique_m (ep ▸ hq') hq
    exact Numeral.injective_m (PA.q_models_m h) (uG a (N q) _ _ z (eq ▸ hq''))
  have test (i j : Nat) : (∃ t, cert_d R a (N i) (N t) j) ↔ Oracle.bit_l Y i = j := by
    simpa only [ok,Logic.Arithmetic.PrimitiveRecursive.fst_pair_l,Logic.Arithmetic.PrimitiveRecursive.snd_pair_l]
      using (ev (pair_l i j)).symm
  let φ : OpenFormula signature_m [s,s] := .existsE s (.conj
    (cert_m G 1 (.fvar .here) (.bvar .here))
    (.forallE s (.imp (le_m (.bvar .here) (.bvar (.there .here))) (.neg (cert_m G 0 (.fvar .here) (.bvar .here))))))
  let ρ := Env.empty.pushFree a
  have sat (i : Nat) : φ.satisfies (ρ.pushFree (N i)) ↔
      ∃ t, cert_d R a (N i) t 1 ∧ ∀ z, le_l z t → ¬ cert_d R a (N i) z 0 := by
    simp only [φ,Formula.satisfies,cert_sat G R hG,le_sat_m]
    rfl
  obtain_dep ⟨b,hb⟩ := StdBit.std_trace_m h non φ ρ
  refine ⟨b,fun i => (hb i).trans ((sat i).trans ?_)⟩
  constructor
  · rintro ⟨t,ht,hs⟩
    cases e : Y i with
    | true => rfl
    | false =>
      obtain ⟨j,hj⟩ := (test i 0).mpr (by simp [Oracle.bit_l,e])
      rcases le_total_m (PA.delta_models_m h) (N j) t with ht' | ht'
      · exact (hs _ ht' hj).elim
      · obtain_dep ⟨k,ek⟩ := (Numeral.le_value_m h j).mp ht'
        have bad := (test i 1).mp ⟨k.val,ek ▸ ht⟩
        simp [Oracle.bit_l,e] at bad
  · intro e
    obtain ⟨j,hj⟩ := (test i 1).mpr (by simp [Oracle.bit_l,e])
    refine ⟨N j,hj,fun z hz hz' => ?_⟩
    obtain_dep ⟨k,ek⟩ := (Numeral.le_value_m h j).mp hz
    have bad := (test i 0).mp ⟨k.val,ek ▸ hz'⟩
    simp [Oracle.bit_l,e] at bad

end YesMetaZFC.Model.Arithmetic.PA.Scott
