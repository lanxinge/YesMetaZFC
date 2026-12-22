import YesMetaZFC.SetTheory.Ord.NondecreasingRange
import YesMetaZFC.SetTheory.Ideal.Club

/-! # 连续非降列的值域与积点

对值域的任意积点 ξ，第一次达到或超过 ξ 的位置是非零极限，且该处恰取值 ξ。
截到该位置以前所得的值域等于原值域与 ξ 的交，允许同一个值重复出现。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ρ β ξ η i j f C τ r : M.Domain}

variable (Z : M.Models ZF) (s : M.IsNondecreasingOrdinalSequence I f ρ)
    (cont : M.IsContinuousOrdinalSequence I f ρ) (ran : M.IsRangeOf I C f)
local_alias "k" => ZF.modelsKP Z
include Z s cont ran

omit cont in
/-- 即使 ξ 不是积点，ξ 以下的值也恰好由首次达到 ξ 的位置以前的各项给出。 -/
theoremₛ oc_nondecreasing_first_l (o : M.IsOrdinal ξ)
    (reach : ∃ y, M.mem y C ∧ ¬ M.mem y ξ) :
    ∃ i x, M.mem i ρ ∧ M.PairMember I i x f ∧ M.MemberSubset ξ x ∧
      ∀ j y, M.PairMember I j y f → (M.mem j i ↔ M.mem y ξ) := by
  have ord := s.1.1.1
  obtainₛ B,t := ⟪i ∈ ρ | ∃ x, ⟨i,x⟩[_] ∈ f ∧ x ∉ ξ⟫ using I
  obtain_dep ⟨y,yc,ny⟩ := reach
  obtain_dep ⟨l,ly⟩ := (ran y).mp yc
  obtain_dep ⟨i,ib,least⟩ := ord.least_eq_l Z.1 (fun j h => ((t j).mp h).1)
    ⟨l,(t l).mpr ⟨(s.1.1.2.2 l).mpr ⟨y,ly⟩,y,ly,ny⟩⟩
  obtain_dep ⟨ir,x,ix,nx⟩ := (t i).mp ib
  have oi := ord.mem ir
  have ox := s.1.2 i ir x ix
  have sub : M.MemberSubset ξ x := by
    rcases KP.ordinal_trichotomy_l k o ox with e | lt | gt
    · exact e ▸ fun _ h => h
    · exact ox.transitive ξ lt
    · exact (nx gt).elim
  have cut j v (jv : M.PairMember I j v f) : M.mem j i ↔ M.mem v ξ := by
    refine ⟨fun ji => ?_,fun h => s.reflect_l I k jv ix (sub v h)⟩
    apply Classical.byContradiction
    intro nv
    rcases least j ((t j).mpr ⟨ord.transitive i ir j ji,v,jv,nv⟩) with e | ij
    · exact KP.mem_irrefl_d k i (e.symm ▸ ji)
    · exact KP.mem_irrefl_d k i (oi.transitive j ji i ij)
  exact ⟨i,x,ir,ix,sub,cut⟩

theoremₛ oc_nondecreasing_cut_l (o : M.IsOrdinal ξ) (acc : Oc_acc_d C ξ)
    (reach : ∃ y, M.mem y C ∧ ¬ M.mem y ξ) :
    ∃ i, M.mem i ρ ∧ M.IsLimitOrdinal i ∧ M.PairMember I i ξ f ∧
      ∀ j y, M.PairMember I j y f → (M.mem j i ↔ M.mem y ξ) := by
  obtain_dep ⟨i,x,ir,ix,sub,cut⟩ := oc_nondecreasing_first_l I Z s ran o reach
  have ord := s.1.1.1
  have oi := ord.mem ir
  have lim : M.IsLimitOrdinal i := by
    obtain_dep ⟨a,ax,ac⟩ := acc.1
    obtain_dep ⟨j,ja⟩ := (ran a).mp ac
    refine ⟨oi,⟨j,(cut j a ja).mpr ax⟩,?_⟩
    intro u ui
    obtain_dep ⟨z,uz⟩ := (s.1.1.2.2 u).mp (ord.transitive i ir u ui)
    obtain_dep ⟨v,vx,zv,vc⟩ := acc.2 z ((cut u z uz).mp ui)
    obtain_dep ⟨w,wv⟩ := (ran v).mp vc
    exact ⟨w,(cut w v wv).mpr vx,s.reflect_l I k uz wv zv⟩
  obtain_dep ⟨g,D,res,r,un⟩ := cont.2 i ir x ⟨lim,ix⟩
  have eq : x = ξ := by
    apply Z.1.eq_of_same_members
    intro v
    refine ⟨fun vx => ?_,sub v⟩
    obtain_dep ⟨z,zd,vz⟩ := (un v).mp vx
    obtain_dep ⟨j,jz⟩ := (r z).mp zd
    obtain ⟨ji,e⟩ := (res.2 j z).mp jz
    exact o.transitive z ((cut j z e).mp ji) v vz
  exact ⟨i,ir,lim,eq ▸ ix,cut⟩

theoremₛ oc_nondecreasing_range_l (o : M.IsOrdinal β) (sub : M.MemberSubset C β)
    (cof : Oc_unbounded_d β C) : Oc_club_d β C := by
  refine ⟨⟨sub,?_⟩,cof⟩
  intro ξ xb acc
  obtain_dep ⟨y,yc,xy⟩ := cof ξ xb
  have ny : ¬ M.mem y ξ := fun yx => KP.mem_irrefl_d k y ((o.mem (sub y yc)).transitive ξ xy y yx)
  obtain_dep ⟨i,_,_,ix,_⟩ := oc_nondecreasing_cut_l I Z s cont ran (o.mem xb) acc ⟨y,yc,ny⟩
  exact (ran ξ).mpr ⟨i,ix⟩

end YesMetaZFC.SetTheory.Ideal
