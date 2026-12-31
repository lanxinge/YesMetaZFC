import YesMetaZFC.Model.SetTheory.Multiverse.PairRead
import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # 在原可数模型中用一列二选一的标记实现全部相对理想 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
open YesMetaZFC.Logic.Arithmetic.NatPairing
universe u

/-- 以 S 为环境的理想。向下封闭只对 S 内的子集作要求。 -/
structure RelativeIdeal_l (S J : (Nat → Prop) → Prop) : Prop where
  inside : ∀ {r}, J r → S r
  finite : ∀ {r}, Stops_l r → J r
  lower : ∀ {r s}, S r → (∀ i, r i → s i) → J s → J r
  join : ∀ {r s}, J r → J s → J (fun i => r i ∨ s i)

variable {S J : (Nat → Prop) → Prop} {r s : Nat → Prop}

/-- 在每一步同时避开前若干小集，并与指定的一份候选记录相反。
因此每个小集只读到有限位，每个正集的限制都在 S 外。 -/
theoremₛ RelativeIdeal_l.diagonal_l (j : RelativeIdeal_l S J)
    (E : Nat → Nat → Prop) (inside : ∀ i, S (E i)) (list : ∀ p, S p → ∃ i, E i = p) :
    ∃ c : Nat → Prop,
      (∀ p, J p → Stops_l (fun i => p i ∧ c i)) ∧
      ∀ p, S p → ¬ J p → ¬ S (fun i => p i ∧ c i) := by
  let F (n i : Nat) := ∃ k, k < n ∧ J (E k) ∧ E k i
  have small n : J (F n) := by
    induction n with
    | zero => exact j.finite ⟨0,fun _ ⟨_,l,_⟩ => (Nat.not_lt_zero _ l).elim⟩
    | succ n ih =>
      by_cases h : J (E n)
      · have eq : F (n+1) = fun i => F n i ∨ E n i := by
          refine funext fun i => propext ⟨?_,?_⟩
          · rintro ⟨k,l,p,v⟩
            rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
            · exact Or.inr v
            · exact Or.inl ⟨k,a,p,v⟩
          · rintro (⟨k,l,p,v⟩|v)
            · exact ⟨k,Nat.lt_succ_of_lt l,p,v⟩
            · exact ⟨n,Nat.lt_succ_self _,h,v⟩
        exact eq ▸ j.join ih h
      · have eq : F (n+1) = F n := by
          refine funext fun i => propext ⟨?_,fun ⟨k,l,p,v⟩ => ⟨k,Nat.lt_succ_of_lt l,p,v⟩⟩
          rintro ⟨k,l,p,v⟩
          exact ⟨k,by have ne : k ≠ n := fun e => h (e ▸ p); omega,p,v⟩
        exact eq ▸ ih
  let P n := E (unpair_l n).1
  let Q n := E (unpair_l n).2
  have choose n b : ∃ i, b ≤ i ∧ (¬ J (P n) → P n i ∧ ¬ F n i) := by
    by_cases h : J (P n)
    · exact ⟨b,Nat.le_refl _,fun no => (no h).elim⟩
    · apply Classical.byContradiction
      intro miss
      apply h
      have init : J (fun i => i < b) := j.finite ⟨b,fun _ l => l⟩
      apply j.lower (inside _) _ (j.join init (small n))
      intro i v
      by_cases low : i < b
      · exact Or.inl low
      · exact Or.inr (Classical.byContradiction fun no =>
          miss ⟨i,Nat.le_of_not_lt low,fun _ => ⟨v,no⟩⟩)
  obtain ⟨sel,ok⟩ := Classical.axiomOfChoice (fun n => Classical.axiomOfChoice (choose n))
  let k : Nat → Nat := Nat.rec (sel 0 0) (fun n x => sel (n+1) (x+1))
  have strict : Strict_l k := by
    intro i n l
    induction n with
    | zero => exact (Nat.not_lt_zero _ l).elim
    | succ n ih =>
      have step : k n < k (n+1) := (ok (n+1) (k n+1)).1
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | a
      · exact step
      · exact Nat.lt_trans (ih a) step
  have pick n (h : ¬ J (P n)) : P n (k n) ∧ ¬ F n (k n) := by
    cases n with
    | zero => exact (ok 0 0).2 h
    | succ n => exact (ok (n+1) (k n+1)).2 h
  let c (i : Nat) := ∃ n, k n = i ∧ ¬ J (P n) ∧ ¬ Q n i
  refine ⟨c,?_,?_⟩
  · intro p hp
    obtain ⟨m,rfl⟩ := list p (j.inside hp)
    refine ⟨k (m+1),?_⟩
    rintro i ⟨v,n,rfl,h,_⟩
    apply strict n (m+1)
    exact Nat.lt_succ_of_le (Nat.le_of_not_lt fun l => (pick n h).2 ⟨m,l,hp,v⟩)
  · intro p sp pos hyp
    obtain ⟨a,rfl⟩ := list p sp
    obtain ⟨b,hb⟩ := list _ hyp
    let n := pair_l a b
    have Pn : P n = E a := by simp only [P,n,unpair_pair_l]
    have Qn : Q n = (fun i => E a i ∧ c i) := by simp only [Q,n,unpair_pair_l,hb]
    have pn : ¬ J (P n) := Pn ▸ pos
    have hit : E a (k n) := Pn ▸ (pick n pn).1
    have miss : ¬ Q n (k n) := by
      intro q
      have h := q
      rw [Qn] at h
      obtain ⟨_,b,eq,_,no⟩ := h
      rcases Nat.lt_trichotomy b n with l | rfl | l
      · exact Nat.ne_of_lt (strict _ _ l) eq
      · exact no q
      · exact Nat.ne_of_lt (strict _ _ l) eq.symm
    apply miss
    rw [Qn]
    exact ⟨hit,n,rfl,pn,miss⟩

variable {N : Structure.{u}} {ν : N.Domain} {g : Nat → N.Domain}
  (Z : N.Models ZF) (w : N.IsOmega ν) (inc : Increasing_l N ν g)

defₛ Restriction_l (S : (Nat → Prop) → Prop) (c r : Nat → Prop) : Prop :=
  S r ∧ S (fun i => r i ∧ c i)

include Z w in
theoremₛ restriction_ideal_l (c : Nat → Prop) :
    RelativeIdeal_l (Mv_ssy_d N) (Restriction_l (Mv_ssy_d N) c) := by
  refine ⟨fun p => p.1,?_,?_,?_⟩
  · intro r stop
    exact ⟨ssy_finite_l Z w stop,ssy_finite_l Z w (fin_ideal_l.lower (fun _ v => v.1) stop)⟩
  · rintro r s a le ⟨_,p⟩
    have eq : (fun i => r i ∧ s i ∧ c i) = fun i => r i ∧ c i := by
      exact funext fun i => propext ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,le i h.1,h.2⟩⟩
    exact ⟨a,eq ▸ ssy_inter_l Z w a p⟩
  · rintro r s ⟨a,b⟩ ⟨c',d⟩
    have eq : (fun i => r i ∧ c i ∨ s i ∧ c i) = fun i => (r i ∨ s i) ∧ c i := by
      funext i
      by_cases a : c i <;> simp [a]
    exact ⟨ssy_union_l Z w a c',eq ▸ ssy_union_l Z w b d⟩

theoremₛ count_ssy_l (cnt : ∃ d : Nat → N.Domain, Function.Surjective d) :
    ∃ E : Nat → Nat → Prop, (∀ i, Mv_ssy_d N (E i)) ∧ ∀ p, Mv_ssy_d N p → ∃ i, E i = p := by
  obtain ⟨d,onto⟩ := cnt
  refine ⟨fun i => Mv_trace_d (d i),fun i => ⟨d i,fun _ => Iff.rfl⟩,?_⟩
  rintro p ⟨x,r⟩
  obtain ⟨i,rfl⟩ := onto x
  exact ⟨i,funext fun n => propext (r n)⟩

include Z w in
theoremₛ RelativeIdeal_l.restrict_l (cnt : ∃ d : Nat → N.Domain, Function.Surjective d)
    (j : RelativeIdeal_l (Mv_ssy_d N) J) : ∃ c, Restriction_l (Mv_ssy_d N) c = J := by
  obtain ⟨E,small,list⟩ := count_ssy_l cnt
  obtain ⟨c,fin,out⟩ := j.diagonal_l E small list
  refine ⟨c,funext fun r => propext ⟨?_,fun h => ⟨j.inside h,ssy_finite_l Z w (fin r h)⟩⟩⟩
  exact fun h => Classical.byContradiction fun no => out r h.1 no h.2

include Z w inc in
/-- 固定任意一张内部编号的递增表。每两项中外部任选一项，在原可数模型
内可以实现的可读消息族，恰好是标准系统上含全部有限集的理想。 -/
theoremₛ pair_classification_l (cnt : ∃ d : Nat → N.Domain, Function.Surjective d)
    (sch : Schedule_l N (kp_pair_l (ZF.modelsKP Z)) ν g) (J : (Nat → Prop) → Prop) :
    RelativeIdeal_l (Mv_ssy_d N) J ↔
      ∃ c : Nat → Prop, (∀ A r, CanRead_l N (fun i => g (pick_l c i)) A r ↔ J r) := by
  constructor
  · intro j
    obtain ⟨c,e⟩ := j.restrict_l Z w cnt
    exact ⟨c,fun A r => (pair_read_l Z w inc sch c A r).trans (iff_of_eq (congrFun e r))⟩
  · rintro ⟨c,p⟩
    have eq : Restriction_l (Mv_ssy_d N) c = J :=
      funext fun r => propext ((pair_read_l Z w inc sch c ν r).symm.trans (p ν r))
    exact eq ▸ restriction_ideal_l Z w c

include Z w in
/-- 无需饱和性。仅改变标准数码对中保留哪一项，就能实现所有相对理想。 -/
theoremₛ pair_universal_l (cnt : ∃ d : Nat → N.Domain, Function.Surjective d) :
    ∃ g : Nat → N.Domain, (∀ n, Num_d n (g n)) ∧
      ∀ J, RelativeIdeal_l (Mv_ssy_d N) J ↔
        ∃ c : Nat → Prop, ∀ A r, CanRead_l N (fun i => g (pick_l c i)) A r ↔ J r := by
  obtain ⟨p,num⟩ := Classical.axiomOfChoice (num_exists_l (ZF.modelsKP Z))
  have rise : Increasing_l N ν p :=
    ⟨fun i => num_mem_l Z.1 w (num i),fun _ _ v => num_lt_l Z.1 (num _) (num _) v⟩
  exact ⟨p,num,pair_classification_l Z w rise cnt (numeral_schedule_l Z w num)⟩

include Z w in
/-- 从指定内部自然数的后继开始，沿标准步数取连续的一列。 -/
theoremₛ consecutive_l {d} (dw : N.mem d ν) :
    ∃ g : Nat → N.Domain, Increasing_l N ν g ∧ Schedule_l N (kp_pair_l (ZF.modelsKP Z)) ν g ∧
      N.SuccessorOf (g 0) d ∧ ∀ i, N.SuccessorOf (g (i+1)) (g i) := by
  let kp := ZF.modelsKP Z
  let I := kp_pair_l kp
  obtainₛ F,fn,edge := ⟪x ∈ ν ↦ y ∈ ν | Formula.satisfies_isSuccessor_iff(y,x) ∧ y ∈ ν⟫ using I
  case total => exact w.1.2
  case unique =>
    rintro x _ y z ⟨a,_⟩ ⟨b,_⟩
    exact Z.1.eq_of_same_members y z fun i => (a i).trans (b i).symm
  obtain ⟨a,sa,aw⟩ := w.1.2 d dw
  obtain ⟨G,hG,start,next⟩ := ZFC.iterate_l I Z w fn aw
  have term n : ∃ y, N.mem y ν ∧ ∀ x, Num_d n x → N.PairMember I x y G := by
    obtain ⟨x,nx⟩ := num_exists_l kp n
    obtain ⟨y,yw,t⟩ := hG.2.2 x (num_mem_l Z.1 w nx)
    exact ⟨y,yw,fun _ ny => num_unique_l Z.1 nx ny ▸ t⟩
  obtain ⟨h,read⟩ := Classical.axiomOfChoice term
  have step i : N.SuccessorOf (h (i+1)) (h i) := by
    obtain ⟨x,nx⟩ := num_exists_l kp i
    obtain ⟨y,sy,_⟩ := w.1.2 _ (num_mem_l Z.1 w nx)
    exact ((edge _ _).mp (next _ _ _ _ sy ((read i).2 x nx)
      ((read (i+1)).2 y ⟨_,nx,sy⟩))).2.1
  refine ⟨h,⟨fun i => (read i).1,?_⟩,⟨G,hG,fun i => (read i).2⟩,?_,step⟩
  · intro i j l
    induction j with
    | zero => exact (Nat.not_lt_zero _ l).elim
    | succ j ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | s
      · exact (step _).predecessor_mem
      · exact (step j _).mpr (Or.inl (ih s))
  · obtain ⟨b,nb⟩ := num_exists_l kp 0
    have eq := hG.1.2 _ _ _ ((read 0).2 b nb) (start b nb)
    exact eq ▸ sa

include Z w in
/-- 可数非标准模型内，任给一个起点 d，在 d 以上同一个内部有界区间内，
用相邻数对逐项选择，可以实现标准系统上的所有相对理想。 -/
theoremₛ bounded_pair_l (cnt : ∃ f : Nat → N.Domain, Function.Surjective f)
    (ns : ¬ Omega_std_d ν) {d} (dw : N.mem d ν) :
    ∃ H, N.mem H ν ∧ ∃ g : Nat → N.Domain,
      Increasing_l N ν g ∧ N.SuccessorOf (g 0) d ∧ (∀ n, N.SuccessorOf (g (n+1)) (g n)) ∧
      (∀ n, N.mem d (g n) ∧ N.mem (g n) H) ∧
      ∀ J, RelativeIdeal_l (Mv_ssy_d N) J ↔
        ∃ c : Nat → Prop, ∀ A r, CanRead_l N (fun i => g (pick_l c i)) A r ↔ J r := by
  obtain ⟨a,rise,sch,first,next⟩ := consecutive_l Z w dw
  have all := (endpoint_iff_l Z w _ rise d).mpr sch
  obtain ⟨H,hw,upper⟩ := ceiling_l Z w rise ns all
  refine ⟨H,hw,a,rise,first,next,fun n => ⟨?_,upper _⟩,pair_classification_l Z w rise cnt sch⟩
  induction n with
  | zero => exact first.predecessor_mem
  | succ n ih => exact (next n _).mpr (Or.inl ih)

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
