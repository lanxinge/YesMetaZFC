import YesMetaZFC.Model.Arithmetic.PA.Scott.Completion
import YesMetaZFC.Model.Arithmetic.PA.Scott.Oracle

/-! # 非标准 PA 的标准系统是 Scott 集 -/
namespace YesMetaZFC.Model.Arithmetic.PA.Scott
open Logic FirstOrder Logic.Arithmetic
open Logic.Arithmetic.NatPairing (pair_l)
open Logic.Arithmetic.PrimitiveRecursive (fst_l snd_l pack_l pack_congr_m primitive_l code_m)
set_option autoImplicit false
universe u
variable {A : Structure.{0,0,0,u} signature_m}
variable (h : Theory.Models A Logic.Arithmetic.PA.theory_m) (non : ∃ a : num_l A, ¬ Numeral.Std_d a)
local_alias "N" => Numeral.value_l (ℳ := A)
local_alias "s" => sort_m.num
local_alias "G" => Logic.Arithmetic.PrimitiveRecursive.graph_m

include h non in
theorem ssy_join_m {X Y : Nat → Bool} (hx : ssy_d A X) (hy : ssy_d A Y) :
    ssy_d A (fun i => if i%2 = 0 then X (i/2) else Y (i/2)) := by
  obtain_dep ⟨a,ha⟩ := hx
  obtain_dep ⟨b,hb⟩ := hy
  obtain_dep ⟨p,hp⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m (primitive_l.pow_two_m primitive_l.id_m)
  obtain_dep ⟨q,hq⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m primitive_l.div_two_m
  obtain_dep ⟨r,hr⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m primitive_l.mod_two_m
  let φ : OpenFormula signature_m [s,s,s] := .existsE s (.conj
    (G q (.fvar .here) (.bvar .here))
    (.disj (.conj (G r (.fvar .here) zero_m) (StdBit.bit_m p (.bvar .here) (.fvar (.there .here))))
      (.conj (.neg (G r (.fvar .here) zero_m)) (StdBit.bit_m p (.bvar .here) (.fvar (.there (.there .here)))))))
  let ρ := (Env.empty.pushFree b).pushFree a
  obtain_dep ⟨w,hw⟩ := StdBit.std_trace_m h non φ ρ
  refine ⟨w,fun i => (hw i).trans ?_⟩
  have t : φ.satisfies (ρ.pushFree (N i)) ↔
      ∃ v, PrimitiveRecursive.relation_l q (N i) v ∧
        ((PrimitiveRecursive.relation_l r (N i) (N 0) ∧ StdBit.read_l p v a) ∨
          (¬ PrimitiveRecursive.relation_l r (N i) (N 0) ∧ StdBit.read_l p v b)) := by
    simp only [φ,Formula.satisfies,PrimitiveRecursive.graph_sat_m,StdBit.read_sat_m]
    rfl
  rw [t]
  simp only [PrimitiveRecursive.numeral_iff_m h,hq,hr]
  have eq (i j : Nat) : N i = N j ↔ i = j := ⟨Numeral.injective_m (PA.q_models_m h),congrArg N⟩
  simp only [exists_eq_left',eq,
    StdBit.read_numeral_m h p (congrFun hp),ha,hb]
  by_cases e : i%2=0 <;> simp [e]

private theorem word_code_m : primitive_l (fun z => bits_code_l (path_l (snd_l z).testBit (fst_l z))) := by
  have w : primitive_l (fun z => ((fst_l z).testBit (snd_l z)).toNat) := primitive_l.bit_m .left .right
  have e (a n : Nat) : pack_l (fun i => (a.testBit i).toNat) n =
      pack_l (fun i => if (path_l a.testBit n)[i]?.getD false then 1 else 0) n := by
    apply pack_congr_m
    intro i hi
    have hj : i < (path_l a.testBit n).length := by simpa using hi
    simp only [List.getElem?_eq_getElem hj,Option.getD_some,path_bit]
    cases a.testBit i <;> rfl
  simpa only [bits_code_l,path_length,← e,Logic.Arithmetic.PrimitiveRecursive.fst_pair_l,
    Logic.Arithmetic.PrimitiveRecursive.snd_pair_l] using
    (primitive_l.pair .left (w.pack_m .right .left))

-- 自由槽依次为前缀长度、候选路径、层数上界及树码。
private noncomputable def prefix_m (p c : code_m) : OpenFormula signature_m [s,s,s,s] :=
  let same : Formula signature_m [s,s] [s,s,s,s] := .forallE s (.imp (lt_m (.bvar .here) (.fvar .here))
    (.iff (StdBit.bit_m p (.bvar .here) (.bvar (.there .here)))
      (StdBit.bit_m p (.bvar .here) (.fvar (.there .here)))))
  let member : Formula signature_m [s,s] [s,s,s,s] := .existsE s (.conj
    (Logic.Arithmetic.Pairing.graph_m (.fvar .here) (.bvar (.there .here)) (.bvar .here))
    (.existsE s (.conj (G c (.bvar (.there .here)) (.bvar .here))
      (StdBit.bit_m p (.bvar .here) (.fvar (.there (.there (.there .here))))))))
  .imp (le_m (.fvar .here) (.fvar (.there (.there .here))))
    (.existsE s (.conj (G p (.fvar .here) (.bvar .here))
      (.existsE s (.conj (lt_m (.bvar .here) (.bvar (.there .here)))
        (.conj same member)))))

include h non in
theorem ssy_path_m {T : Nat → Bool} (ht : ssy_d A T)
    (pref : ∀ l, T (bits_code_l l) = true → ∀ k, T (bits_code_l (l.take k)) = true)
    (inf : ∀ n, ∃ l : List Bool, l.length = n ∧ T (bits_code_l l) = true) :
    ∃ r, ssy_d A r ∧ ∀ n, T (bits_code_l (path_l r n)) = true := by
  classical
  obtain_dep ⟨a,ha⟩ := ht
  obtain_dep ⟨p,hp⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m (primitive_l.pow_two_m primitive_l.id_m)
  obtain_dep ⟨c,hc⟩ := Logic.Arithmetic.PrimitiveRecursive.complete_m word_code_m
  let Q (k w : num_l A) := ∃ b, PrimitiveRecursive.relation_l p k b ∧ ∃ r, lt_l r b ∧
    (∀ i, lt_l i k → (StdBit.read_l p i r ↔ StdBit.read_l p i w)) ∧
    ∃ q, Pairing.graph_l k r q ∧ ∃ z, PrimitiveRecursive.relation_l c q z ∧ StdBit.read_l p z a
  let φ : OpenFormula signature_m [s,s] := ((prefix_m p c).forallFreeTop s).existsFreeTop s
  have sat (n : num_l A) : φ.satisfies ((Env.empty.pushFree a).pushFree n) ↔
      ∃ w, ∀ k, le_l k n → Q k w := by
    simp only [φ,Q,prefix_m,Formula.satisfies_existsFreeTop,Formula.satisfies_forallFreeTop,Formula.satisfies,
      lt_sat_m,le_sat_m,PrimitiveRecursive.graph_sat_m,Pairing.graph_sat_m,StdBit.read_sat_m]
    rfl
  have std (k : Nat) (w : num_l A) : Q (N k) w ↔
      ∃ r : Nat, r < 2^k ∧ (∀ i < k, r.testBit i = true ↔ StdBit.bit_d w i) ∧
        T (bits_code_l (path_l r.testBit k)) = true := by
    have bits (r : Nat) : (∀ i, lt_l i (N k) → (StdBit.read_l p i (N r) ↔ StdBit.read_l p i w)) ↔
        ∀ i < k, r.testBit i = true ↔ StdBit.bit_d w i := by
      simp only [← StdBit.numeral_bit_m h r,← StdBit.read_numeral_m h p (congrFun hp)]
      exact ⟨fun e i hi => e (N i) ((Numeral.lt_m h _ _).mpr hi),fun e i hi => by
        obtain ⟨j,rfl⟩ := (Numeral.lt_value_m h k).mp hi
        exact e j.val j.isLt⟩
    have node (r : Nat) : (∃ q, Pairing.graph_l (N k) (N r) q ∧ ∃ z, PrimitiveRecursive.relation_l c q z ∧
        StdBit.read_l p z a) ↔ T (bits_code_l (path_l r.testBit k)) = true := by
      have v := Numeral.pair_m h k r
      have k' := Logic.Arithmetic.PrimitiveRecursive.fst_pair_l k r
      have r' := Logic.Arithmetic.PrimitiveRecursive.snd_pair_l k r
      simp only [fun q => show Pairing.graph_l (N k) (N r) q ↔ N (pair_l k r) = q from
          ⟨Pairing.unique_m v,fun e => e ▸ v⟩,exists_eq_left',PrimitiveRecursive.numeral_iff_m h,hc,k',r',
          StdBit.read_numeral_m h p (congrFun hp),ha]
    simp only [Q,PrimitiveRecursive.numeral_iff_m h,hp,exists_eq_left']
    constructor
    · rintro ⟨r,hr,hm,hn⟩
      obtain ⟨j,rfl⟩ := (Numeral.lt_value_m h (2^k)).mp hr
      exact ⟨j.val,j.isLt,(bits _).mp hm,(node _).mp hn⟩
    · rintro ⟨r,hr,hm,hn⟩
      exact ⟨N r,(Numeral.lt_m h _ _).mpr hr,(bits _).mpr hm,(node _).mpr hn⟩
  have eq {n : Nat} {r : Nat → Bool} {l : List Bool} (hl : l.length = n) (e : ∀ i < n, r i = l[i]?.getD false) :
      path_l r n = l := by
    apply List.ext_getElem
    · simp [hl]
    · intro i hi hj
      rw [path_bit _ hi, e i (by simpa using hi), List.getElem?_eq_getElem hj]
      rfl
  have finite (n : Nat) : φ.satisfies ((Env.empty.pushFree a).pushFree (N n)) := by
    obtain_dep ⟨l,hl,htl⟩ := inf n
    obtain_dep ⟨r,_,hr⟩ := StdBit.pack_bits_m (fun i => l[i]?.getD false = true) n
    have e : path_l r.testBit n = l := eq hl (fun i hi => Bool.eq_iff_iff.mpr (hr i hi))
    apply (sat _).mpr
    refine ⟨N r,fun k hk => ?_⟩
    obtain ⟨j,rfl⟩ := (Numeral.le_value_m h n).mp hk
    have jn : j.val ≤ n := Nat.le_of_lt_succ j.isLt
    apply (std j.val (N r)).mpr
    refine ⟨r%2^j.val,Nat.mod_lt _ (Nat.pow_pos (by decide)),fun i hi => ?_,?_⟩
    · simp [Nat.testBit_mod_two_pow,hi,StdBit.numeral_bit_m h]
    · have e' : path_l (r%2^j.val).testBit j.val = path_l r.testBit j.val := by
        apply List.ext_getElem
        · simp
        · intro i hi _; simp [Nat.testBit_mod_two_pow,show i < j.val by simpa using hi]
      rw [e',← path_take r.testBit jn,e]
      exact pref l htl _
  obtain_dep ⟨b,nb,hb⟩ := overspill_m h (non.imp (fun _ nu i e => nu ⟨i,e⟩)) φ ((Env.empty.pushFree a)) finite
  obtain_dep ⟨w,hw⟩ := (sat b).mp hb
  let r := fun i => decide (StdBit.bit_d w i)
  refine ⟨r,⟨w,fun i => by simp [r]⟩,fun n => ?_⟩
  obtain_dep ⟨k,_,hk,htk⟩ := (std n w).mp (hw (N n) (lt_le_m (PA.qf_models_m h) (Numeral.lt_nonstd_m h (fun ⟨j,e⟩ => nb j e) n)))
  have e : path_l r n = path_l k.testBit n := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      rw [path_bit _ hi,path_bit _ hj]
      exact Bool.eq_iff_iff.mpr (by simpa [r] using (hk i (by simpa using hi)).symm)
  simpa only [e] using htk

include h non in
/-- 标准系统的四个条件由模型内位编码给出。 -/
theorem ssy_scott_m : Scott_d (ssy_d A) := by
  classical
  exact ⟨⟨⟨(fun i => decide (StdBit.bit_d (zero_l A) i)), zero_l A, fun i => by simp⟩,
    fun _ _ => ssy_join_m h non, fun _ _ => ssy_down_m h non⟩, fun _ => ssy_path_m h non⟩

end YesMetaZFC.Model.Arithmetic.PA.Scott
