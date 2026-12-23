import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.History

/-! # 交错临界点列共尾于全部支撑界的上确界
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c e R j d d' f g i x y r δ n t F F' u v α B B' : M.Domain}
variable {L s T G ξ ζ m' ν L' δ' O : M.Domain}

variable {m : M.Domain}

/-- 第 n 项取越过第 n 个节点的那条边的临界点。 -/
set_predicate Itp_crit_at_d / itp_crit_at_m (T R f n d) in M using (Extensional M) :=
  ⟪∃ m j u ξ L F, KP.succ0_sat_l(m,n) ∧ rd_entry0_sat_l(m,j,f) ∧ Itp_use_d(T,R,j,u,ξ,d,L,F)⟫

structure Itp_critical_d (ω δ T R f g : M.Domain) : Prop where
  graph : Fn0_d ω δ g
  read : ∀ n d, Rd_entry_d n d g ↔ M.mem n ω ∧ Itp_crit_at_d T R f n d

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models
variable (sel : Itp_selected_parent_d ω α T O G R)
include sel
variable (branch : It_branch_d α T B) (other : It_branch_d α T B') (seq : Itp_alternating_d ω α B B' f)
include branch other seq

omit sel in
theoremₛ Itp_alternating_d.critical_l (all : Itp_history_d ω T O G R α δ) :
    ∃ g, Itp_critical_d ω δ T R f g := by
  obtainₛ (point) g,fn,read := ⟪n ∈ ω ↦ d ∈ δ | Itp_crit_at_d(T,R,f,n,d)⟫ using I
  case value =>
    intro n nw
    haveₛ⟨m,nm,mw⟩ := tree.omega.1.2 _ nw
    haveₛ⟨i,_,ni⟩ := seq.graph.2.1 _ nw
    haveₛ⟨j,_,mj⟩ := seq.graph.2.1 _ mw
    haveₛ⟨u,ξ,d,L,F,use,_⟩ := (seq.step nm ni mj).active_l Z tree branch other (seq.lone ni)
    refine ⟨d,use.below_l CM tree models all,⟨m,j,u,ξ,L,F,nm,mj,use⟩,?_⟩
    rintro d' ⟨m',v,t,ζ,L',F',nm',mv,use'⟩
    obtain rfl := Structure.SuccessorOf.eq Z.1 nm nm'
    obtain rfl := (fn0_function_l k seq.graph).1.2 _ _ _ mj mv
    exact (use.unique_l Z tree use').2.2.1
  exact ⟨g,fn0_of_function_l k fn,read⟩

variable (crit : Itp_critical_d ω δ T R f g)
include crit

theoremₛ Itp_critical_d.steps_l (ni : Rd_entry_d n i f) (nm : M.SuccessorOf m n)
    (nd : Rd_entry_d n d g) (md : Rd_entry_d m d' g) :
    M.mem d d' ∧ ∃ ν, M.IsOrdinal ν ∧ Itp_history_d ω T O G R i ν ∧
      M.mem d ν ∧ M.MemberSubset ν d' := by
  haveₛ⟨_,_,j,u,ξ,L,F,nm',mj,first⟩ := (crit.read _ _).mp nd
  haveₛ⟨_,s,v,t,ζ,L',F',ms,sv,second⟩ := (crit.read _ _).mp md
  obtain rfl := Structure.SuccessorOf.eq Z.1 nm nm'
  obtain ⟨lt,_,mid⟩ := (seq.step nm ni mj).interleave_l CM tree models sel branch other
    (seq.lone ni) (seq.lone mj) (seq.step ms mj sv) first second
  exact ⟨lt,mid⟩

theoremₛ Itp_critical_d.cofinal_l (all : Itp_history_d ω T O G R α δ) :
    M.IsCofinalOrdinalSequence I g ω δ := by
  haveₛ⟨δ',od,hist⟩ := tree.history_l CM models α
  obtain rfl := Z.1.eq_of_same_members δ δ' fun y => (all y).trans (hist y).symm
  refine ZF.cofinal_steps_l I Z tree.omega od (fn0_function_l k crit.graph) ?_ ?_
  · intro n m d e nm nd me
    haveₛ⟨_,_,ni⟩ := seq.graph.2.1 _ (crit.graph.bound_l nd).1
    exact (crit.steps_l CM tree models sel branch other seq ni nm nd me).1
  · intro x xd
    haveₛ⟨r,ra,hit⟩ := (all x).mp xd
    haveₛ⟨n,i,ni,ri⟩ := seq.cofinal_l Z tree.omega tree.diagram.order branch other ra
    have nw := (seq.graph.bound_l ni).1
    haveₛ⟨m,nm,mw⟩ := tree.omega.1.2 _ nw
    haveₛ⟨d,_,nd⟩ := crit.graph.2.1 _ nw
    haveₛ⟨e,_,me⟩ := crit.graph.2.1 _ mw
    haveₛ⟨_,ν,_,cut,_,sub⟩ := crit.steps_l CM tree models sel branch other seq ni nm nd me
    exact ⟨m,e,me,sub _ ((cut _).mpr ⟨r,ri,hit⟩)⟩

end YesMetaZFC.SetTheory.LargeCardinal
