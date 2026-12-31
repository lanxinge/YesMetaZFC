import YesMetaZFC.Model.SetTheory.Multiverse.SparseFusion
import YesMetaZFC.Model.Forcing.Applications.Cohen.Flip
import YesMetaZFC.Model.Forcing.Applications.Cohen.RowNames
import YesMetaZFC.SetTheory.Card.FiniteOrdinal
import YesMetaZFC.SetTheory.Card.FiniteImage
/-! # 任意稀疏修改同时保持泛性

泛性按每对参数拆分。每个检查只需保护有限多个真假判定和见证条件。
应用外部融合得到共尾标记列，列上所有位串都给出泛滤。
-/
namespace YesMetaZFC.Model.Forcing.Internal.SparseCohen
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Multiverse.SparseTrace
universe u
open YesMetaZFC.Logic.Arithmetic.PrimitiveRecursive

variable {M : Structure.{u}} {ω B R z : M.Domain} {U : M.Domain → Prop}

private def Clause_l (M : Structure.{u}) (B R z : M.Domain) (V : M.Domain → Prop)
    (p q : M.Domain) : Prop :=
  (∃ a, V a) ∧
    (V p → M.mem p B ∧ p ≠ z) ∧
    (V p → M.mem q B → Entry_d M p q R → V q) ∧
    (V p → V q → ∃ a, V a ∧ Entry_d M a p R ∧ Entry_d M a q R) ∧
    (V p → Dense_d M B R z (fun t => M.mem t q) p → ∃ a, V a ∧ M.mem a q)

/-- 只保留本次检查用到的实际见证，不为所有稠密集一起选取地面函数。 -/
private theorem protect_l (G : Generic_d M B R z U) (p q : M.Domain) :
    ∃ L : List M.Domain, ∀ V : M.Domain → Prop,
      (∀ i ∈ L, U i ↔ V i) → Clause_l M B R z V p q := by
  obtain ⟨a,ua⟩ := G.inhabited
  have pair : ∃ b, U b ∧ (U p → U q → Entry_d M b p R ∧ Entry_d M b q R) := by
    by_cases h : U p ∧ U q
    · obtain ⟨b,hb,u⟩ := G.directed p q h.1 h.2
      exact ⟨b,hb,fun _ _ => u⟩
    · exact ⟨a,ua,fun u v => (h ⟨u,v⟩).elim⟩
  have dense : ∃ c, U c ∧ (U p → Dense_d M B R z (fun t => M.mem t q) p → M.mem c q) := by
    by_cases h : U p ∧ Dense_d M B R z (fun t => M.mem t q) p
    · obtain ⟨c,hc,m⟩ := G.meets p h.1 q h.2
      exact ⟨c,hc,fun _ _ => m⟩
    · exact ⟨a,ua,fun u v => (h ⟨u,v⟩).elim⟩
  obtain ⟨b,hb,meet⟩ := pair
  obtain ⟨c,hc,get⟩ := dense
  refine ⟨[p,q,b,c] ,fun V same => ?_⟩
  have hp := same p (by simp)
  have hq := same q (by simp)
  have vb := (same b (by simp)).mp hb
  have vc := (same c (by simp)).mp hc
  exact ⟨⟨b,vb⟩,fun p' => G.proper p (hp.mpr p'),fun p' m y => hq.mp (G.upward p q (hp.mpr p') m y),
    fun p' q' => ⟨b,vb,meet (hp.mpr p') (hq.mpr q')⟩,fun p' d => ⟨c,vc,get (hp.mpr p') d⟩⟩

/-- 对所有输入掩码，给定条件是否入滤仅由有界多个掩码位置决定。 -/
defₛ LocalFilter_l (M : Structure.{u}) (ω : M.Domain)
    (V : (M.Domain → Prop) → M.Domain → Prop) : Prop :=
  ∀ p, ∃ b, M.mem b ω ∧ ∀ x y, Agree_l M b x y → (V x p ↔ V y p)

variable (Z : M.Models ZF) (hw : M.IsOmega ω)
include Z hw

private theorem protect_list_l {V} (localV : LocalFilter_l M ω V) (L : List M.Domain) :
    ∃ b, M.mem b ω ∧ ∀ x y, Agree_l M b x y → ∀ p ∈ L, V x p ↔ V y p := by
  induction L with
  | nil =>
    obtain ⟨a,_,aw⟩ := hw.1.1
    exact ⟨a,aw,fun _ _ _ _ h => nomatch h⟩
  | cons p L ih =>
    obtain ⟨c,cw,rest⟩ := ih
    obtain ⟨d,dw,first⟩ := localV p
    obtain ⟨b,bw,l,r⟩ := joint_bound_l Z hw cw dw
    refine ⟨b,bw,?_⟩
    intro x y eq v m
    rcases List.mem_cons.mp m with rfl | h
    · exact first x y (fun i e => eq i (r i e))
    · exact rest x y (fun i e => eq i (l i e)) v h

theoremₛ generic_fusion_l (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    {V} (localV : LocalFilter_l M ω V)
    (old : ∀ A, Generic_d M B R z (V (fun i => M.mem i A))) (start : M.Domain) :
    ∃ h, Marks_l M ω h ∧ (∀ n, M.mem start ω → M.mem start (h n)) ∧
      ∀ r : Nat → Prop, Generic_d M B R z (V (MarksOn_l h r)) := by
  obtain ⟨d,onto⟩ := count
  let req := fun n y => Clause_l M B R z (V y) (d (fst_l n)) (d (snd_l n))
  have near n : Near_l M ω (req n) := by
    intro A
    obtain ⟨L,test⟩ := protect_l (old A) (d (fst_l n)) (d (snd_l n))
    obtain ⟨b,w,see⟩ := protect_list_l Z hw localV L
    exact ⟨b,w,fun y eq => test _ (see _ y eq)⟩
  obtain ⟨h,marks,above,hit⟩ := fusion_l Z hw ⟨d,onto⟩ start req near
  refine ⟨h,marks,above,fun r => ?_⟩
  have ok p q : Clause_l M B R z (V (MarksOn_l h r)) p q := by
    obtain ⟨i,rfl⟩ := onto p
    obtain ⟨j,rfl⟩ := onto q
    simpa only [req,fst_pair_l,snd_pair_l] using hit r (YesMetaZFC.Logic.Arithmetic.NatPairing.pair_l i j)
  exact ⟨fun p => (ok p p).2.1,(ok B B).1,fun p q => (ok p q).2.2.1,
    fun p q => (ok p q).2.2.2.1,fun p u q => (ok p q).2.2.2.2 u⟩

end YesMetaZFC.Model.Forcing.Internal.SparseCohen
