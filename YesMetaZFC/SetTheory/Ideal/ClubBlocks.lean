import YesMetaZFC.SetTheory.Ideal.ClubGaps

/-! # 含零 club 的半开区间分解

每个点属于惟一的相邻区间 [a,b)。若 γ 不是起点的积点，
则有一个相邻区间使得 a < γ ≤ b。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {ν C x a b c d γ : M.Domain}
  (k : M.Models KP) (o : M.IsOrdinal ν)

set_predicate Oc_block_d / oc_block_m (C a b x) in M using k.1 :=
  ⟪a ∈ C ∧ Oc_gap_top_d(C,a,b) ∧ x ∈ b ∧ (Formula.satisfies_extensionalEq_iff_eq(a,x) ∨ a ∈ x)⟫

include k o

theoremₛ Oc_gap_top_d.unique_l (sub : M.MemberSubset C ν)
    (p : Oc_gap_top_d C x a) (q : Oc_gap_top_d C x b) : a = b := by
  rcases p.2.2 b q.1 q.2.1 with e | ab
  · exact e
  rcases q.2.2 a p.1 p.2.1 with e | ba
  · exact e.symm
  · exact (KP.mem_irrefl_d k b ((o.mem (sub b q.1)).transitive a ab b ba)).elim

theoremₛ Oc_block_d.unique_l (sub : M.MemberSubset C ν)
    (p : Oc_block_d C a b x) (q : Oc_block_d C c d x) : a = c ∧ b = d := by
  have not_lt {a b c d} (p : Oc_block_d C a b x) (q : Oc_block_d C c d x) (ac : M.mem a c) : False := by
    have xb := p.2.2.1
    have ob := o.mem (sub b p.2.1.1)
    have cb := q.2.2.2.elim (fun e => e.symm ▸ xb) (ob.transitive x xb c)
    rcases p.2.1.2.2 c q.1 ac with e | bc
    · exact KP.mem_irrefl_d k b (e.symm ▸ cb)
    · exact KP.mem_irrefl_d k b (ob.transitive c cb b bc)
  rcases o.compare_eq_l k.1 (sub a p.1) (sub c q.1) with eq | ac | ca
  · exact ⟨eq,p.2.1.unique_l k o sub (eq.symm ▸ q.2.1)⟩
  · exact (not_lt p q ac).elim
  · exact (not_lt q p ca).elim

variable (club : Oc_club_d ν C) (zero : ∃ z, M.mem z C ∧ ∀ y, ¬ M.mem y z)
include club zero

theoremₛ oc_block_l (xn : M.mem x ν) : ∃ a b, Oc_block_d C a b x := by
  obtain_dep ⟨z,zc,e⟩ := zero
  obtain ⟨⟨b,top⟩,base⟩ := oc_gap_l k o club xn
  obtain_dep ⟨a,h⟩ := base.resolve_left (fun f => e x (f z zc))
  exact ⟨a,b,h.1,oc_gap_top_of_base_l k o club.1.1 xn h top,top.2.1,h.2.1⟩

theoremₛ oc_block_limit_l (lim : M.IsLimitOrdinal γ) (gn : M.MemberSubset γ ν)
    (na : ¬ Oc_acc_d C γ) :
    ∃ a b, M.mem a C ∧ Oc_gap_top_d C a b ∧ M.mem a γ ∧ M.MemberSubset γ b := by
  have gap : ∃ x, M.mem x γ ∧ ∀ y, M.mem y γ → M.mem x y → ¬ M.mem y C := by
    apply Classical.byContradiction
    intro no
    have next x (xg : M.mem x γ) : ∃ y, M.mem y γ ∧ M.mem x y ∧ M.mem y C :=
      Classical.byContradiction fun h => no ⟨x,xg,fun y yg xy yc => h ⟨y,yg,xy,yc⟩⟩
    obtain_dep ⟨x,xg⟩ := lim.2.1
    exact na ⟨(next x xg).imp fun _ h => ⟨h.1,h.2.2⟩,next⟩
  obtain_dep ⟨x,xg,stop⟩ := gap
  obtain_dep ⟨a,b,ac,top,xb,ax⟩ := oc_block_l k o club zero (gn x xg)
  refine ⟨a,b,ac,top,ax.elim (fun e => e.symm ▸ xg) (lim.1.transitive x xg a),?_⟩
  have ob := o.mem (club.1.1 b top.1)
  rcases KP.ordinal_trichotomy_l k lim.1 ob with eq | gb | bg
  · exact eq ▸ fun _ h => h
  · exact ob.transitive γ gb
  · exact (stop b bg xb top.1).elim

end YesMetaZFC.SetTheory.Ideal
