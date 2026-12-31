import YesMetaZFC.Model.SetTheory.Multiverse.WindowAlgebra

/-! # 一张内部编号表每对选一个标记时的精确读法

对任意外部选择 c，取第 2i+c(i) 个位置。可读 r 当且仅当 r 和 r∩c
都在原模型的标准系统中。这里不给原模型增加点，也没有饱和性要求。
-/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u

variable {N : Structure.{u}} {ν A : N.Domain} {g : Nat → N.Domain}
  {r s : Nat → Prop} (Z : N.Models ZF) (w : N.IsOmega ν)
  (inc : Increasing_l N ν g)

include Z w inc in
theoremₛ reindex_l (sch : Schedule_l N (kp_pair_l (ZF.modelsKP Z)) ν g)
    (A : N.Domain) {f : Nat → Nat} (u : Strict_l f) (r : Nat → Prop) :
    CanRead_l N (fun i => g (f i)) A r ↔ Mv_ssy_d N (MarksOn_l f r) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  have e := (endpoint_iff_l Z w I inc A).mpr sch
  exact (subsequence_l Z w inc A u r).symm.trans (spectrum_l Z w I inc e _)

include Z in
theoremₛ trace_l {B : N.Domain} (p : ∀ n, Mv_trace_d B n ↔ r n)
    {n x} (nx : Num_d n x) : N.mem x B ↔ r n :=
  Iff.trans ⟨fun h => (show Mv_trace_d B n from ⟨x,nx,h⟩),
    fun ⟨_,m,t⟩ => num_unique_l Z.1 m nx ▸ t⟩ (p n)

include Z in
theoremₛ encoded_l {B : N.Domain}
    (p : ∀ n x, Num_d n x → (N.mem x B ↔ r n)) : Mv_ssy_d N r := by
  refine ⟨B,fun n => ⟨fun ⟨x,nx,b⟩ => (p _ _ nx).mp b,?_⟩⟩
  intro h
  obtain ⟨x,nx⟩ := num_exists_l (ZF.modelsKP Z) n
  exact ⟨x,nx,(p _ _ nx).mpr h⟩

include Z w in
theoremₛ ssy_union_l (a : Mv_ssy_d N r) (b : Mv_ssy_d N s) :
    Mv_ssy_d N (fun i => r i ∨ s i) := by
  obtain ⟨X,x⟩ := a
  obtain ⟨Y,y⟩ := b
  letₛ D := ⟪i ∈ ν | i ∈ X ∨ i ∈ Y⟫
  apply encoded_l Z (B := D)
  intro n i ni
  rw [hD,and_iff_right (num_mem_l Z.1 w ni),trace_l Z x ni,trace_l Z y ni]

include Z w in
theoremₛ ssy_diff_l (a : Mv_ssy_d N r) (b : Mv_ssy_d N s) :
    Mv_ssy_d N (fun i => r i ∧ ¬ s i) := by
  obtain ⟨X,x⟩ := a
  obtain ⟨Y,y⟩ := b
  letₛ D := ⟪i ∈ ν | i ∈ X ∧ ¬ i ∈ Y⟫
  apply encoded_l Z (B := D)
  intro n i ni
  rw [hD,and_iff_right (num_mem_l Z.1 w ni),trace_l Z x ni,trace_l Z y ni]

include Z w in
theoremₛ ssy_inter_l (a : Mv_ssy_d N r) (b : Mv_ssy_d N s) :
    Mv_ssy_d N (fun i => r i ∧ s i) := by
  obtain ⟨X,x⟩ := a
  obtain ⟨Y,y⟩ := b
  letₛ D := ⟪i ∈ ν | i ∈ X ∧ i ∈ Y⟫
  apply encoded_l Z (B := D)
  intro n i ni
  rw [hD,and_iff_right (num_mem_l Z.1 w ni),trace_l Z x ni,trace_l Z y ni]

include Z w in
/-- 任意固定步长 2 与初项 m 的标准数码，可在内部统一列出。 -/
private theorem step2_l {p : Nat → N.Domain} (num : ∀ i, Num_d i (p i)) (m : Nat) :
    Schedule_l N (kp_pair_l (ZF.modelsKP Z)) ν (fun i => p (2*i+m)) := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ F,fn,edge := ⟪x ∈ ν ↦ y ∈ ν |
    ∃ u ∈ ν, Formula.satisfies_isSuccessor_iff(u,x) ∧ Formula.satisfies_isSuccessor_iff(y,u) ∧ y ∈ ν⟫ using I
  case total =>
    intro x xw
    obtain ⟨u,s,uw⟩ := w.1.2 _ xw
    obtain ⟨y,t,yw⟩ := w.1.2 _ uw
    exact ⟨y,u,uw,s,t,yw⟩
  case unique =>
    rintro x _ y z ⟨u,_,a,b,_⟩ ⟨v,_,c,d,_⟩
    have eq := Z.1.eq_of_same_members u v fun i => (a i).trans (c i).symm
    subst v
    exact Z.1.eq_of_same_members y z fun i => (b i).trans (d i).symm
  case bound =>
    exact fun _ _ _ ⟨_,_,_,_,v⟩ => v
  obtain ⟨G,hG,zero,next⟩ := ZFC.iterate_l I Z w fn (num_mem_l Z.1 w (num m))
  refine ⟨G,hG,?_⟩
  intro k
  induction k with
  | zero =>
    intro x nx
    simpa only [Nat.mul_zero,Nat.zero_add] using zero x nx
  | succ k ih =>
    rintro x ⟨j,nj,sj⟩
    obtain ⟨y,_,xy⟩ := hG.2.2 x (num_mem_l Z.1 w (k := k+1) (x := x) ⟨j,nj,sj⟩)
    obtain ⟨_,u,_,a,b,_⟩ := (edge _ _).mp (next _ _ _ _ sj (ih _ nj) xy)
    have ny : Num_d (2*(k+1)+m) y := by
      rw [show 2*(k+1)+m = 2*k+m+2 by omega]
      exact ⟨u,⟨_,num _,a⟩,b⟩
    rw [num_unique_l Z.1 ny (num _)] at xy
    exact xy

include Z w in
theoremₛ numeral_schedule_l {p : Nat → N.Domain} (num : ∀ i, Num_d i (p i)) :
    Schedule_l N (kp_pair_l (ZF.modelsKP Z)) ν p := by
  have e : Increasing_l N ν p :=
    ⟨fun i => num_mem_l Z.1 w (num i),fun _ _ v => num_lt_l Z.1 (num _) (num _) v⟩
  apply (endpoint_iff_l Z w _ e ν).mp
  apply (can_read_mask_l Z w e _ _).mpr
  refine ⟨ν,fun _ m => m,?_⟩
  intro k y yk
  obtain ⟨i,ni⟩ := (num_members_l Z.1 (num k)).mp yk
  exact ⟨fun _ => ⟨i.val,i.isLt,trivial,num_unique_l Z.1 (num _) ni⟩,
    fun _ => num_mem_l Z.1 w ni⟩

include Z w in
theoremₛ ssy_step2_l (m : Nat) (r : Nat → Prop) :
    Mv_ssy_d N (MarksOn_l (fun i => 2*i+m) r) ↔ Mv_ssy_d N r := by
  obtain ⟨p,num⟩ := Classical.axiomOfChoice (num_exists_l (ZF.modelsKP Z))
  let I := kp_pair_l (ZF.modelsKP Z)
  have rise : Increasing_l N ν p :=
    ⟨fun i => num_mem_l Z.1 w (num i),fun _ _ v => num_lt_l Z.1 (num _) (num _) v⟩
  have st : Strict_l (fun i => 2*i+m) := by intro i j l; dsimp; omega
  have sub : Increasing_l N ν (fun i => p (2*i+m)) :=
    ⟨fun i => rise.1 _,fun i j l => rise.2 _ _ (st _ _ l)⟩
  have endpt := (endpoint_iff_l Z w I sub ν).mpr (step2_l Z w num m)
  exact (reindex_l Z w rise (numeral_schedule_l Z w num) ν st r).symm.trans (spectrum_l Z w I sub endpt r)

include Z w in
theoremₛ ssy_finite_l (stop : Stops_l r) : Mv_ssy_d N r := by
  obtain ⟨p,num⟩ := Classical.axiomOfChoice (num_exists_l (ZF.modelsKP Z))
  let I := kp_pair_l (ZF.modelsKP Z)
  have rise : Increasing_l N ν p :=
    ⟨fun i => num_mem_l Z.1 w (num i),fun _ _ v => num_lt_l Z.1 (num _) (num _) v⟩
  have endpt := (endpoint_iff_l Z w I rise ν).mpr (numeral_schedule_l Z w num)
  exact (spectrum_l Z w I rise endpt _).mp (read_stops_l Z w rise _ stop)

noncomputable def pick_l (c : Nat → Prop) (i : Nat) : Nat :=
  @ite Nat (c i) (Classical.propDecidable _) (2*i+1) (2*i)

theoremₛ pick_strict_l (c : Nat → Prop) : Strict_l (pick_l c) := by
  intro i j h
  unfold pick_l
  split <;> split <;> omega

theoremₛ pick_choice_l (c r : Nat → Prop) (i : Nat) :
    MarksOn_l (pick_l c) r i ↔
      MarksOn_l (fun n => 2*n+0) (fun n => r n ∧ ¬ c n) i ∨
      MarksOn_l (fun n => 2*n+1) (fun n => r n ∧ c n) i := by
  constructor
  · rintro ⟨n,v,rfl⟩
    by_cases cn : c n
    · exact Or.inr ⟨n,⟨v,cn⟩,by simp [pick_l,cn]⟩
    · exact Or.inl ⟨n,⟨v,cn⟩,by simp [pick_l,cn]⟩
  · rintro (⟨n,⟨v,w⟩,rfl⟩ | ⟨n,⟨v,w⟩,rfl⟩) <;> exact ⟨n,v,by simp [pick_l,w]⟩

include Z w in
theoremₛ ssy_pick_l (c r : Nat → Prop) :
    Mv_ssy_d N (MarksOn_l (pick_l c) r) ↔
      Mv_ssy_d N r ∧ Mv_ssy_d N (fun i => r i ∧ c i) := by
  let e (i : Nat) := 2*i+0
  let o (i : Nat) := 2*i+1
  let a i := r i ∧ ¬ c i
  let b i := r i ∧ c i
  have parts : MarksOn_l (pick_l c) r = fun i => MarksOn_l e a i ∨ MarksOn_l o b i :=
    funext fun i => propext (pick_choice_l c r i)
  rw [parts]
  constructor
  · intro read
    have sep {j k} (eq : e j = o k) : False := by unfold e o at eq; omega
    have left : Mv_ssy_d N a := by
      apply (ssy_step2_l Z w 0 a).mp
      have h := ssy_inter_l Z w read ((ssy_step2_l Z w 0 _).mpr (full_trace_l Z w))
      have eq : (fun i => (MarksOn_l e a i ∨ MarksOn_l o b i) ∧ MarksOn_l e (fun _ => True) i)
          = MarksOn_l e a := by
        funext i
        apply propext
        constructor
        · rintro ⟨p|⟨k,_,rfl⟩,⟨j,_,t⟩⟩
          · exact p
          · exact (sep t).elim
        · rintro ⟨k,v,t⟩
          exact ⟨Or.inl ⟨k,v,t⟩,k,trivial,t⟩
      exact eq ▸ h
    have right : Mv_ssy_d N b := by
      apply (ssy_step2_l Z w 1 b).mp
      have h := ssy_inter_l Z w read ((ssy_step2_l Z w 1 _).mpr (full_trace_l Z w))
      have eq : (fun i => (MarksOn_l e a i ∨ MarksOn_l o b i) ∧ MarksOn_l o (fun _ => True) i)
          = MarksOn_l o b := by
        funext i
        apply propext
        constructor
        · rintro ⟨⟨j,_,rfl⟩|p,⟨k,_,t⟩⟩
          · exact (sep t.symm).elim
          · exact p
        · rintro ⟨k,v,t⟩
          exact ⟨Or.inr ⟨k,v,t⟩,k,trivial,t⟩
      exact eq ▸ h
    have eq : (fun i => a i ∨ b i) = r := by
      funext i
      by_cases h : c i <;> simp [a,b,h]
    exact ⟨eq ▸ ssy_union_l Z w left right,right⟩
  · rintro ⟨read,second⟩
    have first : Mv_ssy_d N a := by
      have eq : (fun i => r i ∧ ¬ (r i ∧ c i)) = a := by
        funext i
        by_cases h : r i <;> simp [a,h]
      exact eq ▸ ssy_diff_l Z w read second
    exact ssy_union_l Z w ((ssy_step2_l Z w 0 a).mpr first) ((ssy_step2_l Z w 1 b).mpr second)

include Z w inc in
/-- 对内部可编号的 g，只在每一对标记间做一次外部选择。 -/
theoremₛ pair_read_l (sch : Schedule_l N (kp_pair_l (ZF.modelsKP Z)) ν g)
    (c : Nat → Prop) (A : N.Domain) (r : Nat → Prop) :
    CanRead_l N (fun i => g (pick_l c i)) A r ↔
      Mv_ssy_d N r ∧ Mv_ssy_d N (fun i => r i ∧ c i) :=
  (reindex_l Z w inc sch A (pick_strict_l c) r).trans (ssy_pick_l Z w c r)

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
