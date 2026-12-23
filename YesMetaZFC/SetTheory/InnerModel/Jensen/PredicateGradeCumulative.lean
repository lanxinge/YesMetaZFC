import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeComplement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProjectum

/-! # 可定义集合沿内部次数的单调性
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j P i b A n h D F α m E B G A' ρ σ τ ν : M.Domain}
variable {θ K : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B R) (cl : Ra_closed_d B X)
include Z hw oa lx hs cl

/-- 单表可定义的集合沿内部次数向上保留。用第一次失败的行反证，
把归纳所需的断言写成模型内部的集合分离式。 -/
theoremₛ Rg_set_d.raise_l (ot : M.IsOrdinal θ) (tx : M.MemberSubset θ X)
    (toLevel : Rth_level_d k ω c X θ m G τ)
    (high : Rth_above_d k ω c X θ ω m) (wt : M.mem ω τ)
    (below : Rth_level_d k ω c X θ n D σ) (nm : M.MemberSubset n m)
    (graph : Rg_set_d k ω c X D σ E) : Rg_set_d k ω c X G τ E := by
  have om := hw.members_areOrdinals k m toLevel.unfold_l.1
  have on' := hw.members_areOrdinals k n below.unfold_l.1
  letₛ b := ⟪succₛ(m)⟫
  obtainₛ P,read := ⟪i ∈ b | n ⊆ i ∧ ∃ A ρ, Rth_level_d(ω,c,X,θ,i,A,ρ) ∧
    ¬ Rg_set_d(ω,c,X,A,ρ,E)⟫ using I
  apply Classical.byContradiction
  intro no
  haveₛ⟨i,ip,least⟩ := KP.mem_minimal_exists_d k ⟨m,(read _).mpr
    ⟨hb.predecessor_mem,nm,G,τ,toLevel,no⟩⟩
  haveₛ⟨ib,ni,A',ρ,lev,fail⟩ := (read i).mp ip
  have oi := hw.members_areOrdinals k i lev.unfold_l.1
  have wr : M.mem ω ρ := by
    rcases (hb i).mp ib with im | eq
    · exact high _ im _ _ lev
    obtain rfl := Z.1.eq_of_same_members i m eq
    obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot toLevel
    exact wt
  have lt : M.mem n i := by
    rcases KP.ordinal_trichotomy_l k on' oi with eq | h | h
    · subst i
      obtain ⟨rfl,rfl⟩ := lev.unique_l Z hw ot below
      exact (fail graph).elim
    · exact h
    exact (KP.mem_irrefl_d k i (ni i h)).elim
  rcases lev.unfold_l.2.2 with ⟨zero,_⟩ | ⟨j,ji,F,ν,step,prev,next⟩
  · exact zero _ lt
  have oj := oi.mem ji
  have nj : M.MemberSubset n j := ((step n).mp lt).elim (oj.transitive _)
    (fun eq => Z.1.eq_of_same_members n j eq ▸ fun _ h => h)
  have jb : M.mem j b := by
    rcases (hb _).mp ib with im | eq
    · exact (hb _).mpr (.inl (om.transitive _ im _ ji))
    exact (hb _).mpr (.inl ((eq j).mp ji))
  have prior : Rg_set_d k ω c X F ν E := Classical.byContradiction fun bad =>
    least j ((read _).mpr ⟨jb,nj,F,ν,prev,bad⟩) ji
  have sub : M.MemberSubset ν X := fun _ h => tx _ (prev.unfold_l.2.1.sub_l ot _ h)
  have inc : M.MemberSubset ρ X := fun _ h => tx _ (lev.unfold_l.2.1.sub_l ot _ h)
  have test := prior.verdict_l Z hw oa lx hs cl sub next (lev.unfold_l.2.1.2 _ wr) (inc _ wr) wr true
  obtain ⟨_,_,_,_,_,_,_,_,_,low⟩ := graph
  exact fail (test.code_l Z hw hs inc (ja_value_trans_l K lx) cl.1
    (E := E) (fun _ h => ((low _).mp h).1))

end YesMetaZFC.SetTheory.InnerModel
