import YesMetaZFC.Model.SetTheory.Multiverse.SparseTrace
import YesMetaZFC.SetTheory.DependentChoice
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u v

/-! # 放宽自然数序以后，完整窗口对标准系统提出的要求

在旧高度以下，要求两份读数的差集仍恰好是原来有限多个标记的像。
只要求逐一匹配旧点上的值则没有排除标记之间的新差异。
-/
variable {N : Structure.{v}} {ν A D X : N.Domain} {h : Nat → N.Domain}

/-- 只要求递增，不要求这些点在新模型的自然数序中共尾。 -/
defₛ Increasing_l (N : Structure.{v}) (ν : N.Domain) (h : Nat → N.Domain) : Prop :=
  (∀ n, N.mem (h n) ν) ∧ ∀ i j, i < j → N.mem (h i) (h j)

/-- 到每个旧标记为止，差异只能在指定的有限多个旧点上。 -/
defₛ ExactWindows_l (N : Structure.{v}) (h : Nat → N.Domain)
    (A X : N.Domain) (r : Nat → Prop) : Prop :=
  ∀ n y, N.mem y (h n) →
    ((¬ (N.mem y A ↔ N.mem y X)) ↔ ∃ i, i < n ∧ r i ∧ h i = y)

variable (Z : N.Models ZF) (hw : N.IsOmega ν)
  (I : kpair_convention_l.Interpretation N)
  (inc : Increasing_l N ν h)

include Z hw I inc in
/-- 逐个标准下标定位下一个标记。目标模型中最后的额外差异无需有任何规律。 -/
theoremₛ enumerate_l (sub : N.MemberSubset D ν)
    (exact' : ∀ n y, N.mem y (h n) → (N.mem y D ↔ ∃ i, i < n ∧ h i = y)) :
    ∃ g, N.IsSetFunctionFromTo I g ν D ∧
      ∀ n i, Num_d n i → N.PairMember I i (h n) g := by
  let kp := ZF.modelsKP Z
  have ord := hw.isOrdinal kp
  have mark n := (exact' (n+1) (h n) (inc.2 _ _ (Nat.lt_succ_self n))).mpr
    ⟨n,Nat.lt_succ_self _,rfl⟩
  letₛ R := ⟪x,y ∈ D | (x ∈ y ∧ ∀ z ∈ D, x ∈ z → y ⊆ z) ∨
    (y = x ∧ ∀ z ∈ D, ¬ (x ∈ z))⟫ using I with hR,rel
  have total x (xd : N.mem x D) : ∃ y, N.mem y D ∧ N.PairMember I x y R := by
    letₛ S := ⟪z ∈ D | x ∈ z⟫
    by_cases yes : ∃ y, N.mem y S
    · obtain ⟨y,m,least⟩ := ord.wellOrder.least S (fun y m => sub y ((hS _).mp m).1) yes
      obtain ⟨yd,xy⟩ := (hS y).mp m
      refine ⟨y,yd,(rel _ _).mpr ⟨xd,yd,Or.inl ⟨xy,?_⟩⟩⟩
      intro z zd xz
      rcases least z ((hS _).mpr ⟨zd,xz⟩) with e | yz
      · exact fun i a => (e i).mp a
      · exact (ord.mem (sub _ zd)).transitive _ yz
    · exact ⟨x,xd,(rel _ _).mpr ⟨xd,xd,Or.inr
        ⟨rfl,fun z zd xz => yes ⟨z,(hS _).mpr ⟨zd,xz⟩⟩⟩⟩⟩
  have fnR : N.IsSetFunctionFromTo I R D D := by
    refine ⟨⟨hR.1,?_⟩,?_,total⟩
    · intro x y z xy xz
      obtain ⟨_,yd,a⟩ := (rel _ _).mp xy
      obtain ⟨_,zd,b⟩ := (rel _ _).mp xz
      rcases a with ⟨u,left⟩ | ⟨e,no⟩ <;> rcases b with ⟨v,right⟩ | ⟨f,miss⟩
      · exact Z.1.eq_of_same_members _ _ (fun i => ⟨left z zd v i,right y yd u i⟩)
      · exact (miss _ yd u).elim
      · exact (no _ zd v).elim
      · exact e.trans f.symm
    · intro x
      constructor
      · intro xd
        obtain ⟨y,_,xy⟩ := total x xd
        exact ⟨y,xy⟩
      · exact fun ⟨_,p⟩ => ((rel _ _).mp p).1
  obtain ⟨g,fn,start,next⟩ := ZFC.iterate_l I Z hw fnR (mark 0)
  refine ⟨g,fn,?_⟩
  intro n
  induction n with
  | zero => exact fun i num => start i num
  | succ n ih =>
    rintro j ⟨i,ni,sj⟩
    have wj := num_mem_l Z.1 hw (k := n+1) (x := j) ⟨i,ni,sj⟩
    obtain ⟨y,yd,gy⟩ := fn.2.2 _ wj
    have forward := inc.2 n (n+1) (Nat.lt_succ_self n)
    rcases ((rel _ _).mp (next i j _ _ sj (ih _ ni) gy)).2.2 with ⟨xy,least⟩ | ⟨_,none⟩
    · have le := least _ (mark (n+1)) forward
      rcases ord.compare_eq_l Z.1 (sub _ yd) (inc.1 (n+1)) with eq | lt | gt
      · exact eq ▸ gy
      · obtain ⟨k,kn,rfl⟩ := (exact' _ _ lt).mp yd
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ kn) with rfl | l
        · exact (KP.mem_irrefl_d kp _ xy).elim
        · exact (KP.mem_irrefl_d kp _ ((ord.mem (inc.1 n)).transitive _ (inc.2 _ _ l) _ xy)).elim
      · exact (KP.mem_irrefl_d kp _ (le _ gt)).elim
    · exact (none _ (mark _) forward).elim

include Z hw I inc in
/-- 两个端点给出标记列，一份中间读数直接给出消息 r 的标准迹。 -/
theoremₛ recover_l {B} (all : ExactWindows_l N h A B (fun _ => True)) {r}
    (record : ExactWindows_l N h A X r) : Mv_ssy_d N r := by
  have kp := ZF.modelsKP Z
  letₛ D := ⟪y ∈ ν | ¬ (y ∈ A ↔ y ∈ B)⟫
  obtain ⟨g,fn,read⟩ := enumerate_l Z hw I inc (D := D) (fun i v => ((hD _).mp v).1) (by
    intro n y hy
    rw [hD, and_iff_right (hw.transitive kp _ (inc.1 n) _ hy),all _ _ hy]
    simp only [true_and])
  letₛ S := ⟪i ∈ ν | ∃ y, ⟨i,y⟩[_] ∈ g ∧ ¬ (y ∈ A ↔ y ∈ X)⟫ using I
  refine ⟨S,fun n => ?_⟩
  have gt := inc.2 _ _ (Nat.lt_succ_self n)
  constructor
  · rintro ⟨i,ni,mem⟩
    obtain ⟨_,y,p,diff⟩ := (hS i).mp mem
    have eq := fn.1.2 _ _ _ p (read n i ni)
    subst y
    obtain ⟨j,lt,yes,eq⟩ := (record _ _ gt).mp diff
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | l
    · exact yes
    · have bad := inc.2 j n l
      rw [eq] at bad
      exact (KP.mem_irrefl_d kp _ bad).elim
  · intro yes
    obtain ⟨i,ni⟩ := num_exists_l kp n
    exact ⟨i,ni,(hS _).mpr ⟨num_mem_l Z.1 hw ni,h n,read n i ni,
      (record _ _ gt).mpr ⟨n,Nat.lt_succ_self _,yes,rfl⟩⟩⟩

include Z hw I inc in
/-- 不要求所有读数有统一索引。只要每份旧窗口逐个保真，整个标准系统就已全满。 -/
theoremₛ full_system_l
    (all : ∀ r : Nat → Prop, ∃ X, ExactWindows_l N h A X r) (r : Nat → Prop) :
    Mv_ssy_d N r := by
  obtain ⟨B,b⟩ := all (fun _ => True)
  obtain ⟨X,x⟩ := all r
  exact recover_l Z hw I inc b x

include Z inc in
/-- 直接读单个旧标记的值是完整窗口保真的必要条件。 -/
theoremₛ ExactWindows_l.at_l {r} (p : ExactWindows_l N h A X r) (n : Nat) :
    (¬ (N.mem (h n) A ↔ N.mem (h n) X)) ↔ r n := by
  refine (p (n+1) _ (inc.2 _ _ (Nat.lt_succ_self n))).trans ⟨?_,
    fun v => ⟨n,Nat.lt_succ_self _,v,rfl⟩⟩
  rintro ⟨i,l,v,e⟩
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with rfl | lt
  · exact v
  · have bad := inc.2 i n lt
    rw [e] at bad
    exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ bad).elim

/-- 对任一外部可数名单作对角化，即使删去这些旧码，仍能保留所有消息。 -/
private theorem avoid_list_l {Y : Type v} {f : (Nat → Prop) → Y} (inj : Function.Injective f)
    (old : Nat → Y) : ∃ g : (Nat → Prop) → Y, Function.Injective g ∧ ∀ r i, g r ≠ old i := by
  let tag (r : Nat → Prop) (j : Nat) : Prop :=
    if j % 2 = 0 then r (j/2) else ¬ ∃ t, f t = old (j/2) ∧ t j
  have even r n : tag r (2*n) ↔ r n := by
    simp only [tag,show 2*n % 2 = 0 by omega,ite_true,show 2*n / 2 = n by omega]
  have odd r n : tag r (2*n+1) ↔ ¬ ∃ t, f t = old n ∧ t (2*n+1) := by
    simp only [tag,show (2*n+1) % 2 ≠ 0 by omega,ite_false,show (2*n+1) / 2 = n by omega]
  refine ⟨fun r => f (tag r),?_,?_⟩
  · intro r t eq
    have same := inj eq
    exact funext fun n => propext ((even r n).symm.trans
      ((iff_of_eq (congrFun same (2*n))).trans (even t n)))
  · intro r i eq
    have no : ¬ tag r (2*i+1) := fun yes => (odd r i).mp yes ⟨tag r,eq,yes⟩
    apply no
    apply (odd r i).mpr
    rintro ⟨t,tv,w⟩
    have et := inj (tv.trans eq.symm)
    exact no (et ▸ w)

/-- 只要求在离散的读点上匹配。内部有限表若收纳所有消息，删去任意
外部可数多个旧自然数后，还能在其编号界内放入连续统多个不同的新编号。 -/
theoremₛ new_numbers_l {F} (fin : Finite_d I ν F)
    (dist : ∀ r : Nat → Prop, ∃ Y, N.mem Y F ∧
      ∀ i, (¬ (N.mem (h i) A ↔ N.mem (h i) Y)) ↔ r i)
    (old : Nat → N.Domain) :
    ∃ m, N.mem m ν ∧ ∃ g : (Nat → Prop) → {i // N.mem i m},
      Function.Injective g ∧ ∀ r n, (g r).val ≠ old n := by
  obtain ⟨m,mw,f,fn,inj⟩ := fin
  have pick (r : Nat → Prop) :
      ∃ i : {i // N.mem i m}, ∃ Y, N.PairMember I Y i.val f ∧
        ∀ j, (¬ (N.mem (h j) A ↔ N.mem (h j) Y)) ↔ r j := by
    obtain ⟨Y,y,p⟩ := dist r
    obtain ⟨i,v,k⟩ := fn.2.2 Y y
    exact ⟨⟨i,v⟩,Y,k,p⟩
  obtain ⟨g,read⟩ := Classical.axiomOfChoice pick
  have embed : Function.Injective (fun r => (g r).val) := by
    intro r t eq
    obtain ⟨Y,y,ry⟩ := read r
    obtain ⟨X,x,rx⟩ := read t
    change (g r).val = (g t).val at eq
    have yx := inj Y X _ (eq ▸ y) x
    subst X
    exact funext fun i => propext ((ry i).symm.trans (rx i))
  classical
  let block (j : Nat) := if a : N.mem (old j) m then (⟨old j,a⟩ : {i // N.mem i m}) else g (fun _ => False)
  have ig : Function.Injective g := fun _ _ e => embed (congrArg Subtype.val e)
  obtain ⟨k,ik,avoid⟩ := avoid_list_l ig block
  refine ⟨m,mw,k,ik,?_⟩
  intro r n eq
  have a : N.mem (old n) m := eq ▸ (k r).property
  apply avoid r n
  apply Subtype.ext
  simpa only [block,dite_eq_left a] using eq

end YesMetaZFC.SetTheory.Multiverse.SparseTrace
