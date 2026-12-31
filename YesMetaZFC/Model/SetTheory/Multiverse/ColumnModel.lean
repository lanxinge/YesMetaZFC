import YesMetaZFC.Model.SetTheory.Multiverse.ColumnFilter
import YesMetaZFC.Model.SetTheory.Multiverse.SupportPower
import YesMetaZFC.Model.SetTheory.Multiverse.WindowAlgebra
import YesMetaZFC.Model.SetTheory.Multiverse.WindowPower

/-! # 同一初等扩张中的标记列及其共同完整型 -/
namespace YesMetaZFC.SetTheory.Multiverse.SparseTrace
open Definitional.Project Internal InnerModel
universe u v

/-- 允许带原模型任意参数，公式只涉及有限多个标记常元。 -/
noncomputable def marked_env_l {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain)
    (h : Nat → N.Domain) {n} (a : Fin n → Sum M.Domain Nat) : Env N n :=
  ⟨fun i => Sum.elim e h (a i),fun _ => h 0⟩

defₛ SameType_l {M : Structure.{u}} {N : Structure.{v}} (e : M.Domain → N.Domain)
    (h g : Nat → N.Domain) : Prop :=
  ∀ {n} (a : Fin n → Sum M.Domain Nat) (φ : Formula 1 n), φ.FreeClosed →
    (Formula.satisfies (marked_env_l e h a) φ ↔ Formula.satisfies (marked_env_l e g a) φ)

namespace Columns

variable {J : (Nat → Prop) → Prop} (ideal : SupportIdeal_l J)

/-- 按支撑理想限制第二、三列。第一列与外部长度 n 始终可见。 -/
def limits_l (ideal : SupportIdeal_l J) : SupportSystem_l Index where
  Level := {A // J A}
  inhabited := ⟨⟨_,ideal.empty_l⟩⟩
  rel A t u := t.1 = u.1 ∧ Agree_l A.val t.2 u.2
  join A B := by
    refine ⟨⟨_,ideal.join A.property B.property⟩,fun x y h => ?_⟩
    exact ⟨⟨h.1,fun i => ⟨(h.2 i).1,fun v => (h.2 i).2 (Or.inl v)⟩⟩,
      ⟨h.1,fun i => ⟨(h.2 i).1,fun v => (h.2 i).2 (Or.inr v)⟩⟩⟩

theoremₛ supported_l {α : Type u} {f : Index → α} :
    (limits_l ideal).Respects_l f ↔ ∃ A, J A ∧ Uses_l A f := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨a.val,a.property,fun _ _ _ p => h _ _ ⟨rfl,p⟩⟩
  · rintro ⟨A,p,h⟩
    refine ⟨⟨A,p⟩,?_⟩
    rintro ⟨m,x⟩ ⟨n,y⟩ ⟨e,ag⟩
    change m = n at e
    subst n
    exact h _ _ _ ag

variable (M : Structure.{u}) (U : Filter Nat)
noncomputable abbrev universe_l := (limits_l ideal).world_l M (measure_l U)
noncomputable abbrev embed_l := (limits_l ideal).diag_l M (measure_l U)

variable {M} (p : Nat → M.Domain)

theoremₛ access_l (a : Nat → Nat) (i : Nat) :
    (limits_l ideal).Respects_l (fun t => p (view_l a t.2 i)) := by
  refine (supported_l ideal).mpr ⟨_,ideal.single i,?_⟩
  intro n x y e
  simp only [view_l,(e i).2 rfl]

noncomputable def marks_l (a : Nat → Nat) (i : Nat) : (universe_l ideal M U).Domain :=
  (limits_l ideal).point_l M (measure_l U) (access_l ideal p a i)

/-- 在 S 上首列全开，其余位置选需要支撑的第二列。 -/
noncomputable def select_l (S : Nat → Prop) (i : Nat) : Nat :=
  @ite Nat (S i) (Classical.propDecidable _) 0 1

noncomputable abbrev row_l (S : Nat → Prop) := marks_l ideal U p (select_l S)

variable {U} (u : U.IsUltrafilter) (tail : ∀ k, U.sets (fun n => k ≤ n))

include u in
theoremₛ same_type_l (ext : Extensional M) (a b : Nat → Nat) :
    SameType_l (embed_l ideal M U) (marks_l ideal U p a) (marks_l ideal U p b) := by
  intro n params φ fc
  let σ (v : Nat → Nat) : Env M n := ⟨fun i => Sum.elim id (fun j => p (v j)) (params i),
    fun _ => p (v 0)⟩
  let P v := Formula.satisfies (σ v) φ
  have read c : Formula.satisfies (marked_env_l (embed_l ideal M U) (marks_l ideal U p c) params) φ ↔
      (measure_l U).sets (fun t => P (view_l c t.2)) := by
    apply (limits_l ideal).los_l M (ultra_l u) ext φ fc _ (fun t => σ (view_l c t.2))
    intro k
    simp only [marked_env_l,σ]
    cases params k <;> rfl
  exact (read a).trans ((view_iff_l u a b P).trans (read b).symm)

variable {p} {ω : M.Domain} (inc : Increasing_l M ω p)

include u tail inc in
theoremₛ rising_l (a : Nat → Nat) :
    Increasing_l (universe_l ideal M U) (embed_l ideal M U ω) (marks_l ideal U p a) := by
  constructor
  · intro i
    apply ((limits_l ideal).member_l M _ (access_l ideal p a i) ((limits_l ideal).const_l ω)).mpr
    exact (measure_l U).upward (measure_l U).univ_mem (fun _ _ => inc.1 _)
  · intro i j ij
    apply ((limits_l ideal).member_l M _ (access_l ideal p a i) (access_l ideal p a j)).mpr
    exact (measure_l U).upward (sorted_l u tail a j) (fun t b => inc.2 _ _ (b.2 _ _ ij b.1))

theoremₛ interval_l {d H : M.Domain} (a : Nat → Nat)
    (inside : ∀ i, M.mem d (p i) ∧ M.mem (p i) H) (i : Nat) :
    (universe_l ideal M U).mem (embed_l ideal M U d) (marks_l ideal U p a i) ∧
    (universe_l ideal M U).mem (marks_l ideal U p a i) (embed_l ideal M U H) := by
  let L := limits_l ideal
  exact ⟨(L.member_l M (measure_l U) (L.const_l d) (access_l ideal p a i)).mpr
    ((measure_l U).upward (measure_l U).univ_mem (fun _ _ => (inside _).1)),
    (L.member_l M (measure_l U) (access_l ideal p a i) (L.const_l H)).mpr
    ((measure_l U).upward (measure_l U).univ_mem (fun _ _ => (inside _).2))⟩

/-- 只有第 i 项换到第三列。 -/
def alternate_l (a : Nat → Nat) (i j : Nat) := if j = i then 2 else a j

theoremₛ unchanged_l (a : Nat → Nat) {i j} (ne : j ≠ i) :
    marks_l ideal U p (alternate_l a i) j = marks_l ideal U p a j := by
  apply ((limits_l ideal).eq_l M (measure_l U) _ _).mpr
  exact (measure_l U).upward (measure_l U).univ_mem fun t _ => by simp [view_l,alternate_l,ne]

include inc tail in
theoremₛ spare_gt_l (a : Nat → Nat) {i} (b : a i = 1) :
    (universe_l ideal M U).mem (marks_l ideal U p a i)
      (marks_l ideal U p (alternate_l a i) i) := by
  apply ((limits_l ideal).member_l M (measure_l U) _ _).mpr
  apply (measure_l U).upward (spare_l tail i)
  intro t l
  apply inc.2
  simpa only [view_l,b,alternate_l,ite_true] using l

include u in
/-- 每个内部集合至多在一个理想小集上能区分第二列与第三列。 -/
theoremₛ indistinguishable_l (a : Nat → Nat) (D : (universe_l ideal M U).Domain) :
    ∃ A, J A ∧ ∀ i, ¬ A i → a i = 1 →
      ((universe_l ideal M U).mem (marks_l ideal U p a i) D ↔
        (universe_l ideal M U).mem (marks_l ideal U p (alternate_l a i) i) D) := by
  let L := limits_l ideal
  obtain ⟨f,h,rfl⟩ := L.rep_l M (measure_l U) D
  obtain ⟨A,j,lim⟩ := (supported_l ideal).mp h
  refine ⟨A,j,fun i miss b => ?_⟩
  refine (L.member_l M _ _ h).trans (Iff.trans ?_ (L.member_l M _ _ h).symm)
  simpa only [view_l,b,alternate_l,ite_true] using shadow_l u lim miss (fun t n => M.mem (p n) t)

variable (Z : M.Models ZF) (hw : M.IsOmega ω)

include Z hw inc u tail in
/-- 任何合法差集若包含一个受限位置，又不能分辨两列，就会把第三列
插入下一个窗口。严格递增保证这一点有别于窗口中的每个合法标记。 -/
theoremₛ necessary_l (a : Nat → Nat) (A : (universe_l ideal M U).Domain)
    {r} (record : CanRead_l (universe_l ideal M U) (marks_l ideal U p a) A r) :
    J (fun i => r i ∧ a i = 1) := by
  let N := universe_l ideal M U
  let h := marks_l ideal U p a
  have z := (limits_l ideal).models_l M (ultra_l u) Z
  have w := (limits_l ideal).diagonal_omega_l M (ultra_l u) Z.1 hw
  have rise := rising_l ideal u tail inc a
  obtain ⟨D,_,m⟩ := (can_read_mask_l z w rise _ _).mp record
  obtain ⟨F,j,law⟩ := indistinguishable_l ideal (p := p) u a D
  apply ideal.lower _ j
  rintro i ⟨ri,ai⟩
  apply Classical.byContradiction
  intro miss
  have hit : N.mem (h i) D :=
    (m (i+1) _ (rise.2 i _ (Nat.lt_succ_self _))).mpr ⟨i,Nat.lt_succ_self _,ri,rfl⟩
  let t := marks_l ideal U p (alternate_l a i) i
  have bad : N.mem t D := (law i miss ai).mp hit
  have lower : N.mem (h i) t := spare_gt_l ideal tail inc a ai
  have upper : N.mem t (h (i+1)) := by
    have l := (rising_l ideal u tail inc (alternate_l a i)).2 i _ (Nat.lt_succ_self i)
    rw [unchanged_l ideal a (Nat.succ_ne_self i)] at l
    exact l
  exact m.gap_l z w rise lower upper bad

include Z in
private theorem mask_code_l (p : Nat → M.Domain) (S r : Nat → Prop)
    (small : J (fun i => r i ∧ ¬ S i)) :
    ∃ f : Index → M.Domain, (limits_l ideal).Respects_l f ∧
      ∀ t y, M.mem y (f t) ↔
        ∃ i, i < t.1 ∧ r i ∧ p (view_l (select_l S) t.2 i) = y := by
  obtain ⟨f,code⟩ := Classical.axiomOfChoice (fun t : Index =>
    finite_code_l Z r (fun i => p (view_l (select_l S) t.2 i)) t.1)
  refine ⟨f,(supported_l ideal).mpr ⟨_,small,?_⟩,code⟩
  intro n x y ag
  apply Z.1.eq_of_same_members
  intro z
  rw [code,code]
  refine exists_congr fun i => and_congr_right fun _ => and_congr_right fun v => ?_
  by_cases si : S i
  · simp only [select_l,si,ite_true,view_l,(ag i).1]
  · simp only [view_l,(ag i).2 ⟨v,si⟩]

include Z hw inc u tail in
/-- 每个允许支撑的消息以它的有限截断为代表。在任一个固定窗口上
只需从有限多个候选下标中确定一个，故没有额外读点。 -/
theoremₛ sufficient_l (S : Nat → Prop) (A : (universe_l ideal M U).Domain)
    {r} (small : J (fun i => r i ∧ ¬ S i)) :
    CanRead_l (universe_l ideal M U) (row_l ideal U p S) A r := by
  let L := limits_l ideal
  let D := measure_l U
  let a := select_l S
  have z := L.models_l M (ultra_l u) Z
  have w := L.diagonal_omega_l M (ultra_l u) Z.1 hw
  obtain ⟨f,h,code⟩ := mask_code_l ideal Z p S r small
  apply (can_read_mask_l z w (rising_l ideal u tail inc a) _ _).mpr
  refine ⟨L.point_l M D h,?_,?_⟩
  · intro i
    obtain ⟨g,hg,rfl⟩ := L.rep_l M D i
    intro m
    apply (L.member_l M D hg (L.const_l ω)).mpr
    apply D.upward ((L.member_l M D hg h).mp m)
    intro t mt
    obtain ⟨k,_,_,e⟩ := (code _ _).mp mt
    exact e ▸ inc.1 _
  · intro k i
    obtain ⟨g,hg,rfl⟩ := L.rep_l M D i
    intro l
    constructor
    · intro m
      have hits : D.sets (fun t => ∃ j, j < k ∧ r j ∧ p (view_l a t.2 j) = g t) := by
        apply D.upward (D.inter_mem (D.inter_mem ((L.member_l M D hg h).mp m)
          ((L.member_l M D hg (access_l ideal p a k)).mp l)) (sorted_l u tail a k))
        rintro t ⟨⟨mem,lt⟩,kn,sorted⟩
        obtain ⟨j,jn,v,e⟩ := (code _ _).mp mem
        refine ⟨j,?_,v,e⟩
        have less : M.mem (p (view_l a t.2 j)) (p (view_l a t.2 k)) := e.symm ▸ lt
        have kp := ZF.modelsKP Z
        rcases Nat.lt_trichotomy j k with b | rfl | b
        · exact b
        · exact (KP.mem_irrefl_d kp _ less).elim
        · exact (KP.mem_irrefl_d kp _ (((hw.isOrdinal kp).mem (inc.1 _)).transitive _
            (inc.2 _ _ (sorted k j b jn)) _ less)).elim
      obtain ⟨j,jk,t⟩ := WindowPower.uniform_lt_l (ultra_l u) k
        (fun j t => r j ∧ p (view_l a t.2 j) = g t) hits
      exact ⟨j,jk,(D.const_iff_l (ultra_l u).1 _).mp (D.upward t (fun _ v => v.1)),
        (L.eq_l M D (access_l ideal p a j) hg).mpr (D.upward t (fun _ v => v.2))⟩
    · rintro ⟨j,_,v,e⟩
      rw [← e]
      exact (L.member_l M D (access_l ideal p a j) h).mpr
        (D.upward (sorted_l u tail a j) (fun t b => (code _ _).mpr ⟨j,b.1,v,rfl⟩))

include Z hw inc u tail in
theoremₛ read_iff_l (S : Nat → Prop) (A : (universe_l ideal M U).Domain) (r : Nat → Prop) :
    CanRead_l (universe_l ideal M U) (row_l ideal U p S) A r ↔ J (fun i => r i ∧ ¬ S i) := by
  refine ⟨fun h => ?_,sufficient_l ideal u tail inc Z hw S A⟩
  apply ideal.lower _ (necessary_l ideal u tail inc Z hw (select_l S) A h)
  exact fun i p => ⟨p.1,by simp [select_l,p.2]⟩

include Z hw inc u tail in
theoremₛ full_l : ∀ r, Mv_ssy_d (universe_l ideal M U) r := by
  let L := limits_l ideal
  have z := L.models_l M (ultra_l u) Z
  have w := L.diagonal_omega_l M (ultra_l u) Z.1 hw
  apply full_system_l z w (kp_pair_l (ZF.modelsKP z))
    (rising_l ideal u tail inc (select_l (fun _ => True))) (A := embed_l ideal M U ω)
  intro r
  exact (read_iff_l ideal u tail inc Z hw (fun _ => True) _ r).mpr
    (ideal.lower (fun i v => v.2 trivial) ideal.empty_l)

end Columns
end YesMetaZFC.SetTheory.Multiverse.SparseTrace
