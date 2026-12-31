import YesMetaZFC.Model.Forcing.Applications.Cohen.SparseGeneric
import YesMetaZFC.Model.Forcing.Applications.Cohen.Flip
import YesMetaZFC.Model.Forcing.Applications.Cohen.RowNames
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.FiniteImage
namespace YesMetaZFC.Model.Forcing.Internal.SparseCohen
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Multiverse.SparseTrace
universe u

variable {M : Structure.{u}} {ω Y B R o l : M.Domain}
  {U : M.Domain → Prop}

/-- Fn(ω,2) 在模型内的具体呈现。 -/
structure Coin (M : Structure.{u}) (Z : M.Models ZF) (ω Y B R o l : M.Domain) : Prop where
  nat : M.IsOmega ω
  colors : Pair_d M Y o l
  diff : o ≠ l
  cond : ∀ p, M.mem p B ↔ Fn_d (kp_pair_l (ZF.modelsKP Z)) ω ω Y p
  le : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p
  order : Cond_order_d M B R B

defₛ Bit_l (M : Structure.{u}) (l : M.Domain) (G : M.Domain → Prop) (i : M.Domain) : Prop :=
  ∃ p, G p ∧ Entry_d M i l p

/-- 只在单个条件的定义域上借用旧掩码。外部 A 本身无须有内部代码。 -/
defₛ Turn_l (M : Structure.{u}) (B o l : M.Domain) (G : M.Domain → Prop)
    (A : M.Domain → Prop) (p : M.Domain) : Prop :=
  M.mem p B ∧ ∃ D, (∀ i y, Entry_d M i y p → (M.mem i D ↔ A i)) ∧
    ∃ q, Cflip_d D o l p q ∧ G q

variable {Z : M.Models ZF} (c : Coin M Z ω Y B R o l)

private theorem flip_agree_l {D S p q}
    (ag : ∀ i y, Entry_d M i y p → (M.mem i D ↔ M.mem i S))
    (f : Cflip_d D o l p q) : Cflip_d S o l p q := by
  refine ⟨f.1,fun v => (f.2 v).trans ?_⟩
  apply exists_congr
  intro w
  apply and_congr_right
  intro wp
  refine ⟨?_,?_⟩
  · rintro ⟨a,b,d,code,pair,t⟩
    have eq := ag a b ⟨w,code,wp⟩
    exact ⟨a,b,d,code,pair,by simpa only [Cflip_val_d,eq] using t⟩
  · rintro ⟨a,b,d,code,pair,t⟩
    have eq := ag a b ⟨w,code,wp⟩
    exact ⟨a,b,d,code,pair,by simpa only [Cflip_val_d,eq] using t⟩

namespace Coin
include c

/-- 条件在模型中有限，因此它的全部输入都被一个内部自然数同时盖住。 -/
theoremₛ support_l {p} (hp : M.mem p B) :
    ∃ b, M.mem b ω ∧ ∀ i y, Entry_d M i y p → M.mem i b := by
  have fn := (c.cond _).mp hp
  let I := kp_pair_l (ZF.modelsKP Z)
  letₛ D := ⟪i ∈ ω | ∃ y, entry_sat_l(i,y,p)⟫
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => p⟩
  let φ : BinarySchema 0 := {code := closedₛ set! (i t) ⟪∃ y, ⌜kpair_m⌝ₚ(t,i,y)⟫}
  have rr t i : φ.denote ρ t i ↔ ∃ y, KPair_d M t i y := by
    simp only [schema_eval,φ,Formula.satisfies_exists_iff,kpair_sat_l M Z.1]
    rfl
  have fd : Finite_d I ω D := by
    refine ZF.finite_defined_image_l I Z c.nat fn.2 φ ρ ?_ ?_ ?_
    · intro t m
      obtain ⟨i,y,r⟩ := fn.1.1.1 t m
      exact ⟨i,(rr _ _).mpr ⟨y,r⟩⟩
    · intro t _ i j a b
      obtain ⟨_,x⟩ := (rr _ _).mp a
      obtain ⟨_,y⟩ := (rr _ _).mp b
      exact (kpair_injective_l M x y).1
    · intro i
      constructor
      · intro h
        obtain ⟨_,y,t,r,m⟩ := (hD i).mp h
        exact ⟨t,m,(rr _ _).mpr ⟨y,r⟩⟩
      · rintro ⟨t,m,a⟩
        obtain ⟨y,r⟩ := (rr _ _).mp a
        exact (hD _).mpr ⟨(fn.1.2 i y ⟨t,r,m⟩).1,y,t,r,m⟩
  obtain ⟨b,w,sub⟩ := ZF.finite_nat_bound_l I Z c.nat fd (fun i h => ((hD _).mp h).1)
  exact ⟨b,w,fun i y a => sub _ ((hD _).mpr ⟨(fn.1.2 i y a).1,y,a⟩)⟩

theoremₛ local_l (G : M.Domain → Prop) : LocalFilter_l M ω (Turn_l M B o l G) := by
  intro p
  by_cases hp : M.mem p B
  · obtain ⟨b,w,bound⟩ := c.support_l hp
    refine ⟨b,w,fun x y h => ⟨?_,?_⟩⟩
    · rintro ⟨u,D,e,q,v⟩
      exact ⟨u,D,fun i t a => (e i t a).trans (h i (bound _ _ a)),q,v⟩
    · rintro ⟨u,D,e,q,v⟩
      exact ⟨u,D,fun i t a => (e i t a).trans (h i (bound _ _ a)).symm,q,v⟩
  · obtain ⟨b,_,w⟩ := c.nat.1.1
    exact ⟨b,w,fun _ _ _ => iff_of_false (fun h => hp h.1) (fun h => hp h.1)⟩

theoremₛ old_aut_l (U : M.Domain → Prop) (S : M.Domain) :
    ∃ F, Aut_d M B R B F ∧ Turn_l M B o l U (fun i => M.mem i S) = Pull_generic_d M F U := by
  obtain ⟨F,aut,edge⟩ := fn_flip_l Z c.colors c.cond c.le S
  have eq : Turn_l M B o l U (fun i => M.mem i S) = Pull_generic_d M F U := by
    funext p
    apply propext
    constructor
    · rintro ⟨hp,D,h,q,f,u⟩
      exact ⟨q,(edge _ _).mpr ⟨hp,flip_agree_l h f⟩,u⟩
    · rintro ⟨q,e,u⟩
      obtain ⟨hp,f⟩ := (edge p q).mp e
      exact ⟨hp,S,fun _ _ _ => Iff.rfl,q,f,u⟩
  exact ⟨F,aut,eq⟩

theoremₛ old_l (G : Generic_d M B R B U) (S : M.Domain) :
    Generic_d M B R B (Turn_l M B o l U (fun i => M.mem i S)) := by
  obtain ⟨F,aut,eq⟩ := c.old_aut_l U S
  rw [eq]
  exact (aut_extension_l c.order Z aut G).1

private theorem one_value_l (G : Generic_d M B R B U)
    {p q i x y} (a : U p) (b : U q) (px : Entry_d M i x p) (qy : Entry_d M i y q) : x = y := by
  obtain ⟨v,u,l,r⟩ := G.directed _ _ a b
  have funv := ((c.cond v).mp (G.proper _ u).1).1.1
  obtain ⟨j,pair,m⟩ := px
  obtain ⟨k,code,n⟩ := qy
  exact funv.2 i x y ⟨j,pair,((c.le _ _).mp l).2.2 _ m⟩ ⟨k,code,((c.le _ _).mp r).2.2 _ n⟩

omit c in
private theorem flip_at_l (Z : M.Models ZF) {A : M.Domain → Prop} {p i x}
    (h : Turn_l M B o l U A p) (v : Entry_d M i x p) :
    (A i → ∀ y, (x = o ∧ y = l ∨ x = l ∧ y = o) → ∃ q, U q ∧ Entry_d M i y q) ∧
    (¬ A i → ∃ q, U q ∧ Entry_d M i x q) := by
  obtain ⟨_,D,agree,q,f,u⟩ := h
  have edge := cflip_entry_l Z.1 (KP.exists_pair (ZF.modelsKP Z)) f
  exact ⟨fun a y flip => ⟨q,u,(edge i y).mpr ⟨x,v,Or.inl ⟨(agree i x v).mpr a,flip⟩⟩⟩,
    fun a => ⟨q,u,(edge i x).mpr ⟨x,v,Or.inr ⟨fun d => a ((agree i x v).mp d),rfl⟩⟩⟩⟩

theoremₛ read_turn_l (G : Generic_d M B R B U) {A}
    (T : Generic_d M B R B (Turn_l M B o l U A)) {i} (iw : M.mem i ω) :
    Bit_l M l (Turn_l M B o l U A) i ↔ Diff_l (Bit_l M l U) A i := by
  have split (x) (hx : M.mem x Y) : x = o ∨ x = l := (c.colors x).mp hx
  obtain ⟨p,v,x,px⟩ := fn_input_l c.order Z T c.nat c.cond c.le
    ⟨o,(c.colors o).mpr (Or.inl rfl)⟩ iw
  have move := flip_at_l (Z := Z) v px
  have off {G : M.Domain → Prop} (g : Generic_d M B R B G)
      (q) (w : G q) (e : Entry_d M i o q) : ¬ Bit_l M l G i := by
    rintro ⟨r,u,z⟩
    exact c.diff (c.one_value_l g w u e z)
  rcases split _ (((c.cond _).mp v.1).1.2 _ _ px).2 with h | h
  · subst x
    have nt := off T p v px
    by_cases a : A i
    · have bit : Bit_l M l U i := move.1 a l (Or.inl ⟨rfl,rfl⟩)
      simp [Diff_l,nt,a,bit]
    · obtain ⟨q,u,e⟩ := move.2 a
      have nb := off G q u e
      simp [Diff_l,nt,a,nb]
  · subst x
    have bt : Bit_l M l (Turn_l M B o l U A) i := ⟨p,v,px⟩
    by_cases a : A i
    · obtain ⟨q,u,e⟩ := move.1 a o (Or.inr ⟨rfl,rfl⟩)
      have nb := off G q u e
      simp [Diff_l,bt,a,nb]
    · have bit : Bit_l M l U i := move.2 a
      simp [Diff_l,bt,a,bit]

/-- 取任何一个实际泛滤，找出可以随意安排的外部共尾坐标。
每种安排都得到同一偏序上的真正泛滤，并逐个内部自然数读回位值。 -/
theoremₛ all_turns_l (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (G : Generic_d M B R B U) (start : M.Domain) :
    ∃ h, Marks_l M ω h ∧ (∀ n, M.mem start ω → M.mem start (h n)) ∧
      ∀ r : Nat → Prop, ∃ V, Generic_d M B R B V ∧
        ∀ i, M.mem i ω → (Bit_l M l V i ↔ Twist_l h (Bit_l M l U) r i) := by
  obtain ⟨h,marks,above,all⟩ := generic_fusion_l Z c.nat count (c.local_l U) (c.old_l G) start
  exact ⟨h,marks,above,fun r => ⟨_,all r,fun _ iw => c.read_turn_l G (all r) iw⟩⟩

/-- 掩码不动条件的任何输入，条件本身仍在新滤中。 -/
theoremₛ keep_l (G : Generic_d M B R B U) {p} (u : U p) {A : M.Domain → Prop}
    (off : ∀ i y, Entry_d M i y p → ¬ A i) : Turn_l M B o l U A p := by
  have pb := (G.proper _ u).1
  have relation := ((c.cond p).mp pb).1.1.1
  obtain ⟨D,empty,_⟩ := c.nat.1.1
  refine ⟨pb,D,fun i y v => iff_of_false (empty i) (off i y v),p,⟨relation,?_⟩,u⟩
  intro v
  constructor
  · intro a
    obtain ⟨i,x,h⟩ := relation v a
    exact ⟨v,a,i,x,x,h,h,Or.inr ⟨empty i,rfl⟩⟩
  · rintro ⟨w,a,i,x,y,q,t,h | ⟨_,rfl⟩⟩
    · exact (empty _ h.1).elim
    · exact kpair_unique_l M Z.1 q t ▸ a

/-- 可在保留特定条件的前提下，同时写入任意外部消息。 -/
theoremₛ anchored_l (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (G : Generic_d M B R B U) {p b} (u : U p) (bw : M.mem b ω) :
    ∃ h, Marks_l M ω h ∧ (∀ n, M.mem b (h n)) ∧
      ∀ r : Nat → Prop, ∃ V, Generic_d M B R B V ∧ V p ∧
        ∀ i, M.mem i ω → (Bit_l M l V i ↔ Twist_l h (Bit_l M l U) r i) := by
  obtain ⟨a,aw,bd⟩ := c.support_l (G.proper _ u).1
  obtain ⟨d,dw,ad,bc⟩ := joint_bound_l Z c.nat aw bw
  obtain ⟨v,s,vw⟩ := c.nat.1.2 d dw
  have ord := c.nat.isOrdinal (ZF.modelsKP Z)
  obtain ⟨h,marks,high,all⟩ := generic_fusion_l Z c.nat count (c.local_l U) (c.old_l G) v
  have vh n := high n vw
  have dh n := (ord.mem (marks.inside n)).transitive v (vh n) d s.predecessor_mem
  have above n : M.mem b (h n) := by
    rcases ord.compare_eq_l Z.1 bw dw with eq | lt | gt
    · exact eq.symm ▸ dh n
    · exact (ord.mem (marks.inside n)).transitive _ (dh n) _ lt
    · exact (KP.mem_irrefl_d (ZF.modelsKP Z) _ (bc _ gt)).elim
  refine ⟨h,marks,above,fun r => ⟨_,all r,c.keep_l G u ?_,fun _ iw => c.read_turn_l G (all r) iw⟩⟩
  rintro _ y e ⟨n,_,rfl⟩
  exact KP.mem_irrefl_d (ZF.modelsKP Z) _
    ((ord.mem dw).transitive (h n) (ad _ (bd _ _ e)) d (dh n))

end Coin
end YesMetaZFC.Model.Forcing.Internal.SparseCohen
