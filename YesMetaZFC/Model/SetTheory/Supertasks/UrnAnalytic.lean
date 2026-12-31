import YesMetaZFC.Model.SetTheory.Supertasks.PlanComplexity

/-! # 一只暂留球能实现恰好全部解析清空问题

输入实数 x 是一串普通自然数。有限检验可依赖预先给定的树关系；
连续性不要求这份关系本身可计算。 -/
namespace YesMetaZFC.SetTheory.Supertasks.Urn
open Classical

defₛ Clears_l (A : Plan → Plan → Prop) (x : Plan) : Prop :=
  ∃ r, A x r ∧ ∀ i, ¬ Left_l r i

/-- 参数与日程一起取有限前缀极限。逐球期限作为另一个自然数列见证。 -/
theoremₛ clears_analytic_l {A : Plan → Plan → Prop} (cl : ClosedPair_l A) :
    Analytic_l (Clears_l A) := by
  have e : Clears_l A = (fun x => ∃ y, A x y ∧ ∀ i, ∃ j, y j = i) := by
    exact funext fun _ => propext (exists_congr fun y => and_congr_right fun _ => (surj_iff_empty_l y).symm)
  rw [e]
  exact witness_analytic_l cl (fun i j y => y j = i) (fun i j => value_closed_l j i)

defₛ LocalTree_l (F : Plan → Tree) : Prop :=
  ∀ n x y, Agree_l n x y → ∀ w : List Nat, w.length ≤ n → (F x w ↔ F y w)

defₛ section_l (R : Plan → Plan → Prop) (x : Plan) (w : List Nat) : Prop :=
  ∃ u v, R u v ∧ Agree_l w.length u x ∧ initial_l v w.length = w

theoremₛ section_local_l (R : Plan → Plan → Prop) : LocalTree_l (section_l R) := by
  intro n x y eq w le
  have h := eq.weaken_l le
  exact ⟨fun ⟨u,v,r,e,b⟩ => ⟨u,v,r,e.trans_l h,b⟩,fun ⟨u,v,r,e,b⟩ => ⟨u,v,r,e.trans_l h.symm_l,b⟩⟩

theoremₛ initial_eq_l {p q : Plan} {n} (e : initial_l p n = initial_l q n) :
    Agree_l n p q := by
  intro i l
  have h := congrArg (fun w : List Nat => w[i]?) e
  simpa only [initial_l,List.getElem?_ofFn,l,dite_true,Option.some.injEq] using h

theoremₛ section_branch_l {R : Plan → Plan → Prop} (h : ClosedPair_l R) (x y : Plan) :
    Branch_l (section_l R x) y ↔ R x y := by
  constructor
  · intro b
    apply h
    intro n
    obtain ⟨u,v,p,a,e⟩ := b n
    have len : (initial_l y n).length = n := List.length_ofFn
    rw [len] at a e
    exact ⟨u,v,p,a,initial_eq_l e⟩
  · intro p n
    refine ⟨x,y,p,fun _ _ => rfl,?_⟩
    rw [show (initial_l y n).length = n from List.length_ofFn]

variable {F : Plan → Tree}

theoremₛ LocalTree_l.prefix_l (rule : LocalTree_l F) {n x y c}
    (e : Agree_l n x y) (p : Prefix_l (F x) n c) : Prefix_l (F y) n c := by
  intro k a v l
  have eq := (v k (Nat.lt_succ_self _)).2
  have bound : k ≤ a k := by
    have z := tally_compl_l c (a k)
    omega
  have length : (initial_l (gaps_l a) k).length ≤ n := by
    unfold initial_l
    rw [List.length_ofFn]
    omega
  exact ⟨fun t => (rule _ _ _ e _ length).mp ((p _ _ v l).1 t),(p _ _ v l).2⟩

theoremₛ LocalTree_l.closed_l (rule : LocalTree_l F) :
    ClosedPair_l (fun x r => Allowed_l (F x) r) := by
  intro x r all
  apply allowed_closed_l (F x)
  intro n
  obtain ⟨y,_,⟨c,p,rfl⟩,xy,a⟩ := all n
  have h := rule.prefix_l xy ((permit_iff_l _ _).mp p n)
  have clip : ∀ i, i < n → (Clip_l n c i ↔ c i) := fun _ l => and_iff_right l
  exact ⟨_,⟨_,(clip_iff_l _ _ _).mp h,rfl⟩,fun i s => (take_agree_l clip i s).trans (a i s)⟩

/-- 每组参数的日程都只差一球，且每批 n 个初始球都可在 n+2 步内清掉。 -/
structure Single_l (A : Plan → Plan → Prop) : Prop where
  closed : ClosedPair_l A
  one : ∀ x r, A x r → ∃ c, r = take_l c
  finite : ∀ x n, ∃ r, A x r ∧ ∀ i, i < n → Gone_l r (n+2) i

theoremₛ LocalTree_l.single_l (rule : LocalTree_l F) : Single_l (fun x r => Allowed_l (F x) r) :=
  ⟨rule.closed_l,fun _ _ ⟨c,_,e⟩ => ⟨c,e⟩,fun x => finite_clear_l (F x)⟩

/-- 逐前缀闭的规则族，恰好能刻画所有解析集。 -/
theoremₛ single_iff_analytic_l (P : Plan → Prop) :
    (∃ A, Single_l A ∧ ∀ x, Clears_l A x ↔ P x) ↔ Analytic_l P := by
  constructor
  · rintro ⟨A,s,eq⟩
    exact (show Clears_l A = P from funext fun x => propext (eq x)) ▸ clears_analytic_l s.closed
  · rintro ⟨R,cl,f⟩
    refine ⟨_,(section_local_l R).single_l,fun x => (clear_iff_branch_l _).trans ?_⟩
    exact (exists_congr (section_branch_l cl x)).trans (f x).symm

def pad_l (w : List Nat) (i : Nat) : Nat := w[i]?.getD 0

/-- 一个具体的有限检验。只要对角坐标已进入当前前缀，就读一次输入。
未进入的坐标等到更长的前缀再读。 -/
defₛ DiagTree_l (x : Plan) (w : List Nat) : Prop :=
  ∀ k, k ≤ w.length → slot_l x (pad_l w) k < w.length → x (slot_l x (pad_l w) k) ≠ 0

theoremₛ diag_local_l : LocalTree_l DiagTree_l := by
  intro n x y e w l
  unfold DiagTree_l
  refine forall_congr' fun k => forall_congr' fun m => ?_
  have eq : slot_l x (pad_l w) k = slot_l y (pad_l w) k := by
    unfold slot_l
    rw [Yablo.node_agree_l (e.weaken_l (Nat.le_trans m l))]
  rw [eq]
  exact forall_congr' fun b => by rw [e _ (Nat.lt_of_lt_of_le b l)]

theoremₛ pad_agree_l (p : Plan) (n : Nat) : Agree_l n (pad_l (initial_l p n)) p := by
  intro i l
  simp [pad_l,initial_l,l]

theoremₛ diag_branch_l (x p : Plan) :
    Branch_l (DiagTree_l x) p ↔ Universal_l x x p := by
  have read (n k : Nat) (l : k ≤ n) :
      slot_l x (pad_l (initial_l p n)) k = slot_l x p k := by
    unfold slot_l
    rw [Yablo.node_agree_l ((pad_agree_l p n).weaken_l l)]
  have len (n : Nat) : (initial_l p n).length = n := List.length_ofFn
  constructor
  · intro path k
    let n := k + slot_l x p k + 1
    have h := path n k
    rw [len,read n k (by unfold n; omega)] at h
    exact h (by unfold n; omega) (by unfold n; omega)
  · intro h n k l _
    rw [read n k ((len n) ▸ l)]
    exact h k

defₛ DiagClear_l (x : Plan) := Clears_l (fun z => Allowed_l (DiagTree_l z)) x

theoremₛ diag_clear_l : DiagClear_l = Diagonal_l := by
  exact funext fun x => propext ((clear_iff_branch_l _).trans (exists_congr (diag_branch_l x)))

/-- 此具体规则同时满足逐前缀可见、任意有限目标都容易完成、整体非 Borel。 -/
theoremₛ non_borel_l :
    Single_l (fun x => Allowed_l (DiagTree_l x)) ∧ Analytic_l DiagClear_l ∧ ¬ Borel_l DiagClear_l := by
  rw [diag_clear_l]
  exact ⟨diag_local_l.single_l,diagonal_analytic_l,diagonal_not_borel_l⟩

theoremₛ kernel_non_borel_l :
    ¬ Borel_l (fun x => ∃ y, Yablo.Kernel_l (Yablo.arrows_l (DiagTree_l x)) y) := by
  have eq : (fun x => ∃ y, Yablo.Kernel_l (Yablo.arrows_l (DiagTree_l x)) y) = DiagClear_l :=
    funext fun x => propext (Yablo.urn_iff_kernel_l _).symm
  rw [eq]
  exact non_borel_l.2.2

end YesMetaZFC.SetTheory.Supertasks.Urn
