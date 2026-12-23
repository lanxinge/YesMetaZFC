import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionGraph
import YesMetaZFC.SetTheory.Card.Cofinality.Existence

/-! # 短共尾列的二元反射障碍
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω R d f g i x y a r δ A n z h C s ξ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 在首行记录定义域，在后继行记录函数值。所有代码均为二元列。
目标是使反射点同时超过原定义域，并在同一个点界住全部函数值。 -/
set_predicate Ek_shift_d / ek_shift_m (z ξ f i y) in M using (Extensional M) :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ Formula.satisfies_extensionalEq_iff_eq(y,ξ)) ∨
    ∃ r ∈ ξ, KP.succ0_sat_l(i,r) ∧ rd_entry0_sat_l(r,y,f)⟫

theoremₛ ek_shift_l (zero : Num_d 0 z) (ox : M.IsOrdinal ξ) (fn : M.IsSetFunction I f)
    (δ : M.Domain) :
    ∃ g, M.IsSetFunction I g ∧ ∀ i y, Rd_entry_d i y g ↔
      M.mem i δ ∧ M.mem y δ ∧ Ek_shift_d z ξ f i y := by
  obtainₛ g,rel,read := ⟪i,y ∈ δ | Ek_shift_d(z,ξ,f,i,y)⟫ using I
  refine ⟨g,⟨rel.1,?_⟩,read⟩
  intro i x y ix iy
  rcases ((read _ _).mp ix).2.2 with ⟨iz,xr⟩ | ⟨r,rx,ri,fx⟩ <;>
    rcases ((read _ _).mp iy).2.2 with ⟨iz',yr⟩ | ⟨s,_,si,fy⟩
  · exact xr.trans yr.symm
  · exact (zero _ (iz ▸ si.predecessor_mem)).elim
  · exact (zero _ (iz' ▸ ri.predecessor_mem)).elim
  obtain rfl := ri.predecessor_eq Z.1 (ox.mem rx) si
  exact fn.2 _ _ _ fx fy

/-- 任意短共尾列给出一个不能通过反射检验的二元关系。 -/
theoremₛ Ek_tower_d.counter_l (tower : Ek_tower_d ω δ C)
    (xd : M.mem ξ δ) (cf : M.IsCofinalOrdinalSequence I f ξ δ) :
    ∃ n A, M.mem n ω ∧ Eg_arity_d δ n A ∧ ¬ Ek_check_d ω δ C A := by
  have hw := tower.omega
  haveₛ⟨z,zero,zw⟩ := hw.1.1
  haveₛ⟨o,zo,ow⟩ := hw.1.2 _ zw
  haveₛ⟨n,on',nw⟩ := hw.1.2 _ ow
  have zn := (on' _).mpr (.inl zo.predecessor_mem)
  have ne : z ≠ o := fun eq => zero _ (eq.symm ▸ zo.predecessor_mem)
  have ox := tower.limit.1.mem xd
  haveₛ⟨g,fn,read⟩ := ek_shift_l Z zero ox cf.isSetFunctionFromTo.1 δ
  haveₛ⟨A,graph⟩ := ek_graph_l Z δ n z o g
  refine ⟨n,A,nw,fun _ h => ((graph _).mp h).1,?_⟩
  intro check
  haveₛ⟨d,dd,wd,card,closed⟩ := graph.closed_l Z tower nw zn on'.predecessor_mem ne fn check
  have zd := card.2.1.transitive _ wd _ zw
  have zδ := tower.limit.1.transitive _ dd _ zd
  have small := closed z ξ ((read _ _).mpr ⟨zδ,xd,.inl ⟨rfl,rfl⟩⟩) zd xd
  haveₛ⟨R,ran,join⟩ := cf.isLimit.2.2
  haveₛ⟨y,yr,dy⟩ := (join d).mp dd
  haveₛ⟨i,iy⟩ := (ran _).mp yr
  have ix := cf.isSetFunctionFromTo.input_mem_of_pairMember iy
  have yd := cf.isSetFunctionFromTo.output_mem_of_pairMember iy
  haveₛ⟨r,or',ir⟩ := KP.ordinal_successor_l k (ox.mem ix)
  have sub : M.MemberSubset r ξ := fun a ar => ((ir _).mp ar).elim
    (ox.transitive _ ix _) (fun eq => (Z.1.eq_of_same_members _ _ eq).symm ▸ ix)
  have rd := KP.ordinal_mem_transitive_of_subset_l k or' ox sub card.2.1.transitive small
  have rδ := tower.limit.1.transitive _ dd _ rd
  have lt := closed r y ((read _ _).mpr ⟨rδ,yd,.inr ⟨i,ix,ir,iy⟩⟩) rd yd
  exact KP.mem_irrefl_d k d (card.2.1.transitive _ lt _ dy)

end YesMetaZFC.SetTheory.LargeCardinal
