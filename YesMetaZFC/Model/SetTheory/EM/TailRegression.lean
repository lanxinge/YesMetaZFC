import YesMetaZFC.Model.SetTheory.EM.StandardTupleTable
import YesMetaZFC.Model.SetTheory.EM.StandardIndiscernibles
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasureTail

/-! # 正规测度给项的实际回归取值 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel LargeCardinal
universe u
variable {M : Structure.{u}}

theorem em_tail_exists_l {H : M.Domain}
    (ord : ∀ x, M.mem x H → M.IsOrdinal x)
    (next : ∀ x, M.mem x H → ∃ y, M.mem y H ∧ M.mem x y)
    (n : Nat) {x : M.Domain} (hx : M.mem x H) :
    ∃ a : Fin (n+1) → M.Domain, a 0 = x ∧ (∀ i, M.mem (a i) H) ∧
      ∀ i j, i < j → M.mem (a i) (a j) := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x,rfl,fun _ => hx,fun i j hij => (by omega : False).elim⟩
  | succ n ih =>
    obtain ⟨y,hy,xy⟩ := next x hx
    obtain ⟨a,ay,ha,inc⟩ := ih hy
    refine ⟨Fin.cases x a,rfl,Fin.cases hx ha,?_⟩
    intro i j
    refine Fin.cases (fun j => ?_) (fun i j => ?_) i j
    · refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j _ => ?_) j
      change M.mem x (a j)
      by_cases eq : j = 0
      · simpa only [eq,ay] using xy
      · have h : (0 : Fin (n+1)) < j := Nat.pos_of_ne_zero (fun e => eq (Fin.ext e))
        exact (ord (a j) (ha j)).transitive (a 0) (inc 0 j h) x (ay.symm ▸ xy)
    · refine Fin.cases (fun h => (Nat.not_lt_zero _ h).elim) (fun j h => ?_) j
      exact inc i j (Nat.lt_of_succ_lt_succ h)

/-- 两段相隔的尾列在同一个源公式下确实取同值。正规性用在由实际元组表
    构造的最小回归函数上。 -/
theorem st_separated_values_l (z : M.Models ZF) {ω κ U H c X R : M.Domain}
    (hw : M.IsOmega ω) (ord : M.IsOrdinal κ) (src : Smem_d (kp_pair_l (ZF.modelsKP z)) c X R)
    (tr : M.TransitiveSet X) (sub : M.MemberSubset κ X)
    (hU : FilterZF.Maximal_d (ℳ := M) κ U) (nc : Ed_nonprincipal_d U)
    (cp : Ed_complete_d κ κ U) (nm : Nm_normal_d κ U) (hH : M.mem H U)
    {n m : Nat} (φ : Formula 1 (n+1+m+1)) (cl : φ.FreeClosed)
    (p : Fin m → M.Domain) (hp : ∀ i, M.mem (p i) X)
    (ready : ∀ (a : Fin (n+1) → M.Domain) (ha : ∀ i, M.mem (a i) H),
      (∀ i j, i < j → M.mem (a i) (a j)) → ∃ y, ∃ hy : M.mem y (a 0),
        Definitional.Semantics.satisfies Semantics.interpretation
          (pr_env_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.1.2.1 a p y
            (fun i => sub _ (hU.1.1 H hH _ (ha i))) hp
            (tr (a 0) (sub _ (hU.1.1 H hH _ (ha 0))) y hy)) φ) :
    ∃ (a b : Fin (n+1) → M.Domain) (y : M.Domain),
      ∃ ha : ∀ i, M.mem (a i) H, ∃ hb : ∀ i, M.mem (b i) H, ∃ hy : M.mem y κ,
      (∀ i j, i < j → M.mem (a i) (a j)) ∧ (∀ i j, i < j → M.mem (b i) (b j)) ∧
      (∀ i j, M.mem (a i) (b j)) ∧
      Definitional.Semantics.satisfies Semantics.interpretation
        (pr_env_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.1.2.1 a p y
          (fun i => sub _ (hU.1.1 H hH _ (ha i))) hp (sub y hy)) φ ∧
      Definitional.Semantics.satisfies Semantics.interpretation
        (pr_env_l (kp_pair_l (ZF.modelsKP z)) (R := R) src.1.2.1 b p y
          (fun i => sub _ (hU.1.1 H hH _ (hb i))) hp (sub y hy)) φ := by
  let k := ZF.modelsKP z
  let I := kp_pair_l k
  have HK := hU.1.1 H hH
  obtain ⟨N,hN⟩ := num_exists_l k (n+1)
  obtain ⟨o,ho⟩ := num_exists_l k 0
  obtain ⟨F,func⟩ := ZF.exists_functionSpace z I N H
  let σ : Env M 1 := ⟨fun _ => N,fun _ => N⟩
  let ψ : UnarySchema 1 := { code := closedₛ Formula.isIncreasingOrdinalSequence kpair_convention_l .newest (.bound 1) }
  obtain ⟨S,sep⟩ := ZF.separation_exists_d z ψ σ F
  have typed s : M.mem s S ↔ M.IsSetFunctionFromTo I s N H ∧ M.IsIncreasingOrdinalSequence I s N :=
    (sep s).trans (and_congr (func s) (readₛ Formula.satisfies_isIncreasingOrdinalSequence_iff I z.1 ..))
  obtain ⟨V,table⟩ := st_tuple_table_l z (S := S) src tr sub φ cl p hp
  have total x (hx : M.mem x H) : ∃ s y, M.mem s S ∧ Rd_entry_d o x s ∧ Rd_entry_d s y V ∧ M.mem y x := by
    obtain ⟨a,ax,ha,inc⟩ := em_tail_exists_l (fun j hj => ord.mem (HK j hj))
      (fun j hj => nm_large_unbounded_l z ord hU nc cp hH j (HK j hj)) n hx
    obtain ⟨N',s,hN',sa,_,si⟩ := wt_increasing_sequence_l I k hw ord a (fun i => HK _ (ha i)) inc
    have eq := num_unique_l z.1 hN' hN
    subst N'
    have hS := (typed s).mpr ⟨sa.function_l I k hN ha,si⟩
    obtain ⟨y,yx,hy⟩ := ready a ha inc
    have yκ := ord.transitive x (HK x hx) y (ax ▸ yx)
    exact ⟨s,y,hS,(sa.entries o x).mpr ⟨0,ho,ax⟩,
      (table a s y (fun i => sub _ (HK _ (ha i))) sa hS yκ).mpr hy,ax ▸ yx⟩
  obtain ⟨x,x',s,t,y,hx,_,hs,ht,_,ot,sy,ty,yx,before⟩ :=
    nm_equal_separated_l z hw ord hU nc cp nm hH
      (fun s hs => ⟨N,num_mem_l z.1 hw hN,((typed s).mp hs).1.mono_target_l I HK⟩) total
  have vector s (hs : M.mem s S) : ∃ a : Fin (n+1) → M.Domain, Wt_seq_d I a s ∧
      (∀ i, M.mem (a i) H) ∧ ∀ i j, i < j → M.mem (a i) (a j) := by
    obtain ⟨a,sa,ha⟩ := wt_seq_decode_l I k hN ((typed s).mp hs).1
    refine ⟨a,sa,ha,?_⟩
    intro i j ij
    obtain ⟨p,hp⟩ := num_exists_l k i.val
    obtain ⟨q,hq⟩ := num_exists_l k j.val
    exact ((typed s).mp hs).2.2 p (num_lt_l z.1 hp hN i.isLt) q (num_lt_l z.1 hq hN j.isLt)
      (num_lt_l z.1 hp hq ij) (a i) (a j)
      ((sa.entries p (a i)).mpr ⟨i,hp,rfl⟩) ((sa.entries q (a j)).mpr ⟨j,hq,rfl⟩)
  obtain ⟨a,sa,ha,ia⟩ := vector s hs
  obtain ⟨b,tb,hb,ib⟩ := vector t ht
  have first : b 0 = x' := ((typed t).mp ht).1.1.2 o (b 0) x'
    ((tb.entries o (b 0)).mpr ⟨0,ho,rfl⟩) ot
  have hy := ord.transitive x (HK x hx) y yx
  refine ⟨a,b,y,ha,hb,hy,ia,ib,?_,(table a s y _ sa hs hy).mp sy,(table b t y _ tb ht hy).mp ty⟩
  intro i j
  obtain ⟨q,hq⟩ := num_exists_l k i.val
  have le := before q (a i) ((sa.entries q (a i)).mpr ⟨i,hq,rfl⟩)
  refine Fin.cases (first.symm ▸ le) (fun j => ?_) j
  exact (ord.mem (HK _ (hb j.succ))).transitive (b 0) (ib 0 j.succ (by simp)) (a i) (first.symm ▸ le)

end YesMetaZFC.SetTheory.Internal
