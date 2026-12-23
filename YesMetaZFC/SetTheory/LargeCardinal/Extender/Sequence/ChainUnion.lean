import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sequence.TestChains

/-! # 由下降节点列取并恢复全部有限前缀
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X R j d f i x y a b r n z t h D q p u v m B : M.Domain}
variable {s T G K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (links : Eb_links_d ω d T R)
    (fn : Fn0_d ω T G) (desc : Wf_desc_d R G)
include Z hw links fn desc

omit Z in
/-- 下降链中每个节点都有更长的后继。第一个节点可以非空，
相邻长度也可以跳跃。 -/
private theoremₛ eb_advance_l (at' : Rd_entry_d a s G) :
    ∃ b t, Rd_entry_d b t G ∧ Eb_next_d ω d T t s := by
  haveₛ⟨b,succ,bw⟩ := hw.1.2 _ (fn.bound_l at').1
  haveₛ⟨t,tt,bt⟩ := fn.2.1 _ bw
  exact ⟨b,t,bt,(links s (fn.bound_l at').2 t tt).mp (desc a b s t succ at' bt)⟩

/-- 用内部 ω 的最小性证明链的长度无界。 -/
private theoremₛ eb_long_l (i : M.Domain) (iw : M.mem i ω) :
    ∃ b t, Rd_entry_d b t G ∧ ∃ u, M.mem u T ∧ Fn0_d i d u ∧ M.MemberSubset u t := by
  obtainₛ D,cut := ⟪r ∈ ω | ∃ a u m, rd_entry0_sat_l(a,u,G) ∧ m ∈ ω ∧ Fn0_d(m,d,u) ∧ r ∈ m⟫
  have ow := hw.isOrdinal k
  have reach {a u r m} (at' : Rd_entry_d a u G) (fu : Fn0_d m d u) (rm : M.mem r m) :
      ∃ b t, Rd_entry_d b t G ∧ ∃ v, M.mem v T ∧ Fn0_d r d v ∧ M.MemberSubset v t := by
    haveₛ⟨b,t,bt,n,_,l,lw,fn',_,nl,_,prev⟩ := eb_advance_l hw links fn desc at'
    obtain rfl := fu.domain_eq_l Z.1 fn'
    exact ⟨b,t,bt,prev r ((ow.mem lw).transitive _ nl _ rm)⟩
  have ind : M.IsInductive D := by
    constructor
    · haveₛ⟨z,zero,zw⟩ := hw.1.1
      haveₛ⟨u,_,zu⟩ := fn.2.1 _ zw
      haveₛ⟨b,t,bt,n,_,l,lw,_,ft,nl,_⟩ := eb_advance_l hw links fn desc zu
      exact ⟨z,zero,(cut z).mpr ⟨zw,b,t,l,bt,lw,ft,(ow.mem lw).empty_mem_of_nonempty k ⟨n,nl⟩ zero⟩⟩
    intro r rd
    haveₛ⟨rw,a,u,m,au,mw,fu,rm⟩ := (cut _).mp rd
    haveₛ⟨j,succ,jw⟩ := hw.1.2 _ rw
    haveₛ⟨b,t,bt,n,_,l,lw,fn',ft,nl,_⟩ := eb_advance_l hw links fn desc au
    obtain rfl := fu.domain_eq_l Z.1 fn'
    have sub : M.MemberSubset j m := by
      intro x xj
      rcases (succ _).mp xj with h | eq
      · exact (ow.mem mw).transitive _ rm _ h
      exact (Z.1.eq_of_same_members _ _ eq).symm ▸ rm
    have jl := KP.ordinal_mem_transitive_of_subset_l k (ow.mem jw) (ow.mem mw)
      sub (ow.mem lw).transitive nl
    exact ⟨j,succ,(cut _).mpr ⟨jw,b,t,l,bt,lw,ft,jl⟩⟩
  haveₛ⟨_,a,u,m,au,_,fu,im⟩ := (cut _).mp (hw.2 D ind i iw)
  exact reach au fu im

/-- 下降列的值域之并是所求赋值。取值域和并都只用有限基运算。 -/
theoremₛ Eb_links_d.union_l (cl : Rd_closed_d X) (gx : M.mem G X) :
    ∃ f, M.mem f X ∧ Eb_d ω d T f := by
  haveₛ⟨B,bx,ran⟩ := cl.exists_l k .range gx gx gx
  haveₛ⟨f,fx,un⟩ := cl.exists_l k .union bx bx bx
  have sub {a s} (h : Rd_entry_d a s G) : M.MemberSubset s f :=
    fun _ hs => (un _).mpr ⟨s,(ran _).mpr ⟨a,h⟩,hs⟩
  have node {a s} (h : Rd_entry_d a s G) : ∃ n, M.mem n ω ∧ Fn0_d n d s := by
    haveₛ⟨_,_,_,n,nw,_,_,fs,_⟩ := eb_advance_l hw links fn desc h
    exact ⟨n,nw,fs⟩
  have inc := ZF.cc_increasing_of_successor_l I Z hw (fn0_function_l k fn) (by
    intro i j s t succ a b
    haveₛ⟨_,_,_,_,_,_,_,st,_⟩ := (links s (fn.bound_l a).2 t (fn.bound_l b).2).mp
      (desc _ _ _ _ succ a b)
    exact st)
  have unique {s i x y} (sb : M.mem s B) (a : Rd_entry_d i x s) (b : Rd_entry_d i y s) : x = y := by
    haveₛ⟨_,as'⟩ := (ran s).mp sb
    haveₛ⟨_,_,fs⟩ := node as'
    exact (fn0_function_l k fs).1.2 _ _ _ a b
  have initial i (iw : M.mem i ω) : ∃ s, M.mem s T ∧ Fn0_d i d s ∧ M.MemberSubset s f := by
    haveₛ⟨_,_,at',s,st,fs,small⟩ := eb_long_l Z hw links fn desc i iw
    exact ⟨s,st,fs,fun p h => sub at' _ (small _ h)⟩
  refine ⟨f,fx,⟨?_,?_,?_⟩,initial⟩
  · intro p pf
    haveₛ⟨s,sb,ps⟩ := (un _).mp pf
    haveₛ⟨_,as'⟩ := (ran s).mp sb
    haveₛ⟨n,nw,fs⟩ := node as'
    haveₛ⟨i,ii,x,xd,tag⟩ := fs.1 _ ps
    exact ⟨i,(hw.isOrdinal k).transitive _ nw _ ii,x,xd,tag⟩
  · intro i iw
    haveₛ⟨m,succ,mw⟩ := hw.1.2 _ iw
    haveₛ⟨s,_,fs,sf⟩ := initial m mw
    haveₛ⟨x,xd,p,tag,ps⟩ := fs.2.1 i succ.predecessor_mem
    exact ⟨x,xd,p,tag,sf _ ps⟩
  · rintro i _ x _ y _ ⟨p,px,pf⟩ ⟨q,qy,qf⟩
    haveₛ⟨s,sb,ps⟩ := (un p).mp pf
    haveₛ⟨t,tb,qt⟩ := (un q).mp qf
    haveₛ⟨a,as'⟩ := (ran s).mp sb
    haveₛ⟨b,bt⟩ := (ran t).mp tb
    rcases (hw.isOrdinal k).compare_eq_l Z.1 (fn.bound_l as').1 (fn.bound_l bt).1 with rfl | ab | ba
    · obtain rfl := (fn0_function_l k fn).1.2 _ _ _ as' bt
      exact unique sb ⟨p,px,ps⟩ ⟨q,qy,qt⟩
    · exact unique tb ⟨p,px,inc _ _ _ _ ab as' bt _ ps⟩ ⟨q,qy,qt⟩
    exact unique sb ⟨p,px,ps⟩ ⟨q,qy,inc _ _ _ _ ba bt as' _ qt⟩

end YesMetaZFC.SetTheory.LargeCardinal
