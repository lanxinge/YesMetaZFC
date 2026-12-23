import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Alternating

/-! # 交替序列严格递增并且共尾于整棵树
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e j f i x y r n z t h D q p u α η B B' s T : M.Domain}

variable {m : M.Domain}

/-- 共尾枝在自身的极限点处闭合。取越过缺失点的第一条边，
它的前驱会给该点以下的旧节点一个严格界。 -/
theoremₛ It_branch_d.closed_l (k : M.Models KP) (order : It_order_d α T)
    (branch : It_branch_d α T B) (qa : M.mem q α)
    (dense : ∀ p, M.mem p q → ∃ i, M.mem i B ∧ M.mem i q ∧ M.mem p i) : M.mem q B := by
  apply Classical.byContradiction
  intro out
  haveₛ⟨t,tb,le⟩ := branch.cofinal q qa
  haveₛ⟨j,next⟩ := itp_next_l k ⟨t,tb,le.resolve_left fun eq => out (eq.symm ▸ tb)⟩
  haveₛ⟨_,p,_,pred,pb,small,_⟩ := next.crossing_l k order branch
  haveₛ⟨i,ib,iq,pi⟩ := dense p (small.resolve_left fun eq => out (eq ▸ pb))
  have ij := (order.ordinal.mem (branch.subset _ next.1)).transitive _ next.2.1 _ iq
  have ip := ((pred.2 _).mp (branch.forward_l order ib next.1 (.inr ij))).resolve_left
    fun eq => KP.mem_irrefl_d k j (eq ▸ ij)
  rcases order.forward _ _ ip with rfl | lt
  · exact KP.mem_irrefl_d k _ pi
  · exact KP.mem_irrefl_d k _ ((order.ordinal.mem (branch.subset _ ib)).transitive _ pi _ lt)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (seq : Itp_alternating_d ω α B B' f)
include Z hw seq

private set_predicate Itp_range_lt_d / itp_range_lt_m (f q) in M :=
  ⟪∀ n y, rd_entry0_sat_l(n,y,f) → y ∈ q⟫

variable (order : It_order_d α T) (branch : It_branch_d α T B) (other : It_branch_d α T B')
include order branch other

/-- 若序列有严格上界，取其中最小的 q。任一更小的界均被打破，
再走两步就在两枝上分别得到更晚的点。于是 q 同时属于两枝。 -/
theoremₛ Itp_alternating_d.cofinal_l (ia : M.mem i α) :
    ∃ n x, Rd_entry_d n x f ∧ M.mem i x := by
  have ord := order.ordinal
  letₛ D := ⟪q ∈ α | Itp_range_lt_d(f,q)⟫ with read
  have over u : ¬ M.mem u D := by
    intro ud
    haveₛ⟨q,qd,min⟩ := KP.mem_minimal_exists_d k (set := D) ⟨u,ud⟩
    obtain ⟨qa,upper⟩ := (read q).mp qd
    have oq := ord.mem qa
    have dense p (pq : M.mem p q) :
        (∃ x, M.mem x B ∧ M.mem x q ∧ M.mem p x) ∧
        (∃ y, M.mem y B' ∧ M.mem y q ∧ M.mem p y) := by
      have hit : ∃ n x, Rd_entry_d n x f ∧ ¬ M.mem x p := by
        apply Classical.byContradiction
        intro no
        exact min p ((read p).mpr ⟨ord.transitive _ qa _ pq,
          fun n x nx => Classical.byContradiction fun h => no ⟨n,x,nx,h⟩⟩) pq
      haveₛ⟨n,x,nx,notLow⟩ := hit
      haveₛ⟨r,nr,rw⟩ := hw.1.2 _ (seq.graph.bound_l nx).1
      haveₛ⟨s,rs,sw⟩ := hw.1.2 _ rw
      haveₛ⟨y,ya,ry⟩ := seq.graph.2.1 _ rw
      haveₛ⟨z,za,sz⟩ := seq.graph.2.1 _ sw
      have xy := (seq.step nr nx ry).lt_l
      have py := (oq.compare_eq_l Z.1 pq (upper _ _ nx)).elim (fun e => e.symm ▸ xy)
        fun h => (ord.mem ya).transitive _ xy _ (h.resolve_right notLow)
      have step := seq.step rs ry sz
      have pz := (ord.mem za).transitive _ step.lt_l _ py
      rcases step with ⟨yb,next⟩ | ⟨yb,next⟩
      · exact ⟨⟨y,yb,upper _ _ ry,py⟩,z,next.1,upper _ _ sz,pz⟩
      · exact ⟨⟨z,next.1,upper _ _ sz,pz⟩,y,yb,upper _ _ ry,py⟩
    have qb := branch.closed_l k order qa fun p h => (dense p h).1
    have qb' := other.closed_l k order qa fun p h => (dense p h).2
    haveₛ⟨n,_,nw⟩ := hw.1.1
    haveₛ⟨x,_,nx⟩ := seq.graph.2.1 _ nw
    rcases seq.lone nx with ⟨xb,no⟩ | ⟨xb,no⟩
    · exact no (other.down _ _ (branch.forward_l order xb qb (.inr (upper _ _ nx))) qb')
    · exact no (branch.down _ _ (other.forward_l order xb qb' (.inr (upper _ _ nx))) qb)
  apply Classical.byContradiction
  intro no
  apply over i
  refine (read i).mpr ⟨ia,?_⟩
  intro n x nx
  haveₛ⟨r,nr,rw⟩ := hw.1.2 _ (seq.graph.bound_l nx).1
  haveₛ⟨y,ya,ry⟩ := seq.graph.2.1 _ rw
  have xy := (seq.step nr nx ry).lt_l
  rcases ord.compare_eq_l Z.1 ya ia with eq | yi | iy
  · exact eq ▸ xy
  · exact (ord.mem ia).transitive _ yi _ xy
  · exact (no ⟨r,y,ry,iy⟩).elim

end YesMetaZFC.SetTheory.LargeCardinal
