import YesMetaZFC.Model.SetTheory.Supertasks.Yablo
import YesMetaZFC.Model.SetTheory.Supertasks.UrnDeadline
import YesMetaZFC.Logic.Arithmetic.NatPairing

/-! # 以同一棵树控制取球日程和向前引用的真假方程

顶点为有限词的自然数码。每个顶点断言，所有较晚且不是该词合法延长的
顶点都假。真顶点必组成一条无界链。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Yablo
open Urn YesMetaZFC.Logic.Arithmetic.NatPairing
open Classical

noncomputable def node_l (p : Plan) : Nat → Nat
  | 0 => 0
  | n+1 => pair_l (node_l p n) (p n)+1

defₛ Compatible_l (T : Tree) (i j : Nat) : Prop :=
  ∃ p : Plan, ∃ a b, a < b ∧ node_l p a = i ∧ node_l p b = j ∧ ∀ k, k ≤ b → T (initial_l p k)

/-- 只删去合法前缀到延长词的引用。 -/
defₛ arrows_l (T : Tree) (i j : Nat) : Prop := i < j ∧ ¬ Compatible_l T i j

variable {p q : Plan} {a b i j : Nat} {T : Tree}

theoremₛ node_step_l (p : Plan) (n : Nat) : node_l p n < node_l p (n+1) := by
  rw [node_l]
  exact Nat.lt_succ_of_le (pair_le _ _).1

theoremₛ node_lt_l (p : Plan) (l : a < b) : node_l p a < node_l p b := by
  induction b with
  | zero => exact (Nat.not_lt_zero _ l).elim
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | s
    · exact node_step_l _ _
    · exact Nat.lt_trans (ih s) (node_step_l _ _)

theoremₛ node_ge_l (p : Plan) (n : Nat) : n ≤ node_l p n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.lt_of_le_of_lt ih (node_step_l _ _)

theoremₛ node_eq_l (e : node_l p a = node_l q b) :
    a = b ∧ Agree_l a p q := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => exact ⟨rfl,fun _ l => (Nat.not_lt_zero _ l).elim⟩
    | succ b => exact (Nat.succ_ne_zero _ e.symm).elim
  | succ a ih =>
    cases b with
    | zero => exact (Nat.succ_ne_zero _ e).elim
    | succ b =>
      rw [node_l,node_l] at e
      have eq := congrArg unpair_l (Nat.succ.inj e)
      rw [unpair_pair_l,unpair_pair_l] at eq
      obtain ⟨rfl,agree⟩ := ih (congrArg Prod.fst eq)
      refine ⟨rfl,fun i l => ?_⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | s
      · exact congrArg Prod.snd eq
      · exact agree i s

theoremₛ node_agree_l (e : Agree_l a p q) : node_l p a = node_l q a := by
  induction a with
  | zero => rfl
  | succ n ih =>
    rw [node_l,node_l,ih (fun _ v => e _ (Nat.lt_succ_of_lt v)),e _ (Nat.lt_succ_self _)]

theoremₛ Compatible_l.compare_l (c : Compatible_l T (node_l p a) (node_l q b)) :
    a < b ∧ Agree_l a p q := by
  obtain ⟨f,u,v,lt,x,y,_⟩ := c
  obtain ⟨rfl,ea⟩ := node_eq_l x
  obtain ⟨rfl,eb⟩ := node_eq_l y
  exact ⟨lt,fun i l => (ea i l).symm.trans (eb i (Nat.lt_trans l lt))⟩

defₛ On_l (p : Plan) (i : Nat) : Prop := ∃ k, node_l p k = i
noncomputable def truth_l (p : Plan) (i : Nat) := if On_l p i then 1 else 0

theoremₛ true_iff_l (p : Plan) (i : Nat) : truth_l p i = 1 ↔ On_l p i := by
  by_cases h : On_l p i <;> simp [truth_l,h]

theoremₛ path_kernel_l (path : Branch_l T p) : Kernel_l (arrows_l T) (truth_l p) := by
  refine ⟨fun i => by unfold truth_l; split <;> omega,fun i => ?_⟩
  unfold Eqn_l
  rw [true_iff_l]
  constructor
  · rintro ⟨a,rfl⟩ j ⟨l,no⟩
    have miss : ¬ On_l p j := by
      rintro ⟨b,rfl⟩
      apply no
      refine ⟨p,a,b,?_,rfl,rfl,fun k _ => path k⟩
      rcases Nat.lt_trichotomy a b with v | rfl | v
      · exact v
      · exact (Nat.lt_irrefl _ l).elim
      · exact (Nat.not_lt_of_ge (Nat.le_of_lt (node_lt_l p v)) l).elim
    exact ite_eq_right miss
  · intro all
    have hit : Compatible_l T i (node_l p (i+1)) := by
      apply Classical.byContradiction
      intro no
      have z := all _ ⟨node_ge_l p _,no⟩
      exact Nat.zero_ne_one (z.symm.trans ((true_iff_l _ _).mpr ⟨_,rfl⟩))
    obtain ⟨q,a,b,l,rfl',e,_⟩ := hit
    obtain ⟨_,agree⟩ := node_eq_l e
    exact ⟨a,(node_agree_l (fun k t => agree k (Nat.lt_trans t l))).symm.trans rfl'⟩

private theorem more_l {x : Plan} (ans : Kernel_l (arrows_l T) x) (m : Nat) :
    ∃ i, m ≤ i ∧ x i = 1 := by
  by_cases v : x m = 1
  · exact ⟨m,Nat.le_refl _,v⟩
  obtain ⟨j,h⟩ := (eqn_iff_l ans.1 _ m).mp (ans.2 m)
  exact ⟨j,Nat.le_of_lt (h.2 v).1.1,(h.2 v).2⟩

private theorem extend_l {x : Plan} (ans : Kernel_l (arrows_l T) x)
    (a : x i = 1) (b : x j = 1) (ij : i < j) : Compatible_l T i j := by
  apply Classical.byContradiction
  intro miss
  exact Nat.zero_ne_one (((ans.2 i).mp a j ⟨ij,miss⟩).symm.trans b)

private theorem agree_l {x : Plan} (ans : Kernel_l (arrows_l T) x)
    (k : x (node_l p a) = 1) (l : x (node_l q b) = 1) {i} (ia : i < a) (ib : i < b) :
    p i = q i := by
  rcases Nat.lt_trichotomy (node_l p a) (node_l q b) with v | e | v
  · exact (extend_l ans k l v).compare_l.2 _ ia
  · exact (node_eq_l e).2 _ ia
  · exact ((extend_l ans l k v).compare_l.2 _ ib).symm

private theorem arbitrarily_long_l {x : Plan} (ans : Kernel_l (arrows_l T) x) (k : Nat) :
    ∃ p n, k < n ∧ x (node_l p n) = 1 ∧ ∀ i, i ≤ n → T (initial_l p i) := by
  have next i (hit : x i = 1) : ∃ j, x j = 1 ∧ Compatible_l T i j := by
    obtain ⟨j,l,v⟩ := more_l ans (i+1)
    exact ⟨j,v,extend_l ans hit v l⟩
  induction k with
  | zero =>
    obtain ⟨i,_,m⟩ := more_l ans 0
    obtain ⟨j,t,p,a,b,l,_,rfl,good⟩ := next _ m
    exact ⟨p,b,Nat.lt_of_le_of_lt (Nat.zero_le a) l,t,good⟩
  | succ k ih =>
    obtain ⟨p,n,lt,v,_⟩ := ih
    obtain ⟨j,t,q,a,b,l,e,rfl,good⟩ := next _ v
    obtain ⟨rfl,_⟩ := node_eq_l e
    exact ⟨q,b,Nat.lt_of_le_of_lt lt l,t,good⟩

/-- 从任何解逐项复原同一条枝。真顶点恰好是枝的全部前缀。 -/
theoremₛ kernel_path_l {x : Plan} (ans : Kernel_l (arrows_l T) x) :
    ∃ p, Branch_l T p ∧ x = truth_l p := by
  obtain ⟨q,good⟩ := Classical.axiomOfChoice (arbitrarily_long_l ans)
  let p (i : Nat) := q i i
  have read {f n} (v : x (node_l f n) = 1) : Agree_l n p f := by
    intro i l
    obtain ⟨m,t,r,_⟩ := good i
    exact agree_l ans r v t l
  have branch : Branch_l T p := by
    intro k
    obtain ⟨n,lt,v,t⟩ := good k
    have eq : initial_l p k = initial_l (q k) k :=
      congrArg List.ofFn (funext fun i : Fin k => read v i.val (Nat.lt_trans i.isLt lt))
    exact eq ▸ t k (Nat.le_of_lt lt)
  refine ⟨p,branch,?_⟩
  have sub i (v : x i = 1) : truth_l p i = 1 := by
    obtain ⟨j,l,b⟩ := more_l ans (i+1)
    obtain ⟨f,n,m,_,rfl,_,_⟩ := extend_l ans v b l
    exact (true_iff_l p _).mpr ⟨n,node_agree_l (read v)⟩
  have both := path_kernel_l branch
  funext i
  by_cases t : truth_l p i = 1
  · have h : x i = 1 := by
      apply (ans.2 i).mpr
      intro j e
      have zero := (both.2 i).mp t _ e
      have no : x j ≠ 1 := fun a => Nat.zero_ne_one (zero.symm.trans (sub j a))
      have b := ans.1 j
      omega
    exact h.trans t.symm
  · have no : x i ≠ 1 := fun v => t (sub i v)
    have b := ans.1 i
    have c := both.1 i
    omega

theoremₛ kernel_tree_iff_l (T : Tree) : (∃ x, Kernel_l (arrows_l T) x) ↔ ∃ p, Branch_l T p :=
  ⟨fun ⟨_,k⟩ => (kernel_path_l k).imp fun _ h => h.1,fun ⟨_,b⟩ => ⟨_,path_kernel_l b⟩⟩

theoremₛ urn_iff_kernel_l (T : Tree) :
    (∃ r, Allowed_l T r ∧ ∀ i, ¬ Left_l r i) ↔ ∃ x, Kernel_l (arrows_l T) x :=
  (clear_iff_branch_l T).trans (kernel_tree_iff_l T).symm

theoremₛ truth_injective_l : Function.Injective truth_l := by
  intro f g eq
  funext i
  have p : truth_l f (node_l f (i+1)) = 1 := (true_iff_l _ _).mpr ⟨_,rfl⟩
  rw [eq] at p
  obtain ⟨j,v⟩ := (true_iff_l _ _).mp p
  exact (node_eq_l v.symm).2 _ (Nat.lt_succ_self _)

theoremₛ arrows_forward_l {i j} (e : arrows_l T i j) : i < j := e.1

/-- 第 i、j 两个顶点之间是否连边，只读长度至多 j 的标准树信息。 -/
theoremₛ arrows_local_l {S : Tree}
    (same : ∀ w : List Nat, w.length ≤ j → (T w ↔ S w)) :
    arrows_l T i j ↔ arrows_l S i j := by
  apply and_congr_right
  intro _
  apply not_congr
  refine exists_congr fun x => exists_congr fun a => exists_congr fun b =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun e =>
      forall_congr' fun k => forall_congr' fun le => same _ ?_
  have bound := node_ge_l x b
  simp only [initial_l,List.length_ofFn]
  exact Nat.le_trans le (e ▸ bound)

end YesMetaZFC.SetTheory.Supertasks.Yablo
