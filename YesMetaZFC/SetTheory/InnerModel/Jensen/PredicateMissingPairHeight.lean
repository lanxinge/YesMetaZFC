import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingPair

/-! # 投射内最早缺失与全高度的等价比较
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω P i x a b h D u Q ρ θ : M.Domain}

variable {k : M.Models KP}

theoremₛ Rmp_valid_d.mono_l (sub : M.MemberSubset ρ θ) (hp : Rmp_valid_d k ω ρ P a) :
    Rmp_valid_d k ω θ P a := by
  haveₛ⟨⟨⟨fin,pr,high⟩,ord,ne,ar⟩,wa⟩ := hp
  exact ⟨⟨⟨fin,fun _ x => sub _ (pr _ x),high⟩,ord,ne,fun _ x => sub _ (ar _ x)⟩,wa⟩

/-- 比原对更早的候选，其所有参数已经小于原来的上界 ρ。 -/
theoremₛ Rmp_valid_d.below_l (tr : M.TransitiveSet ρ) (hp : Rmp_valid_d k ω ρ P a)
    (hq : Rmp_valid_d k ω θ Q b) (lt : Ot_lt_d Q b P a) : Rmp_valid_d k ω ρ Q b := by
  haveₛ⟨⟨⟨fin,_,high⟩,ord,ne,_⟩,wb⟩ := hq
  have pr := hp.1.1.2.1
  have ar := hp.1.2.2.2
  have bound {u} (ur : M.MemberSubset u ρ) (small : ∀ x, M.mem x Q → ¬ M.mem x P → M.mem x u) :
      M.MemberSubset Q ρ := fun x xq =>
    (Classical.em (M.mem x P)).elim (pr _) (fun no => ur _ (small x xq no))
  rcases lt with ⟨i,ip,_,bi,low⟩ | ⟨_,ba,low⟩
  · have ir := tr _ (pr _ ip)
    exact ⟨⟨⟨fin,bound ir low,high⟩,ord,ne,fun _ h => ir _ (bi _ h)⟩,wb⟩
  exact ⟨⟨⟨fin,bound ar low,high⟩,ord,ne,tr _ (ar _ ba)⟩,wb⟩

/-- 可以在投射内寻找最早缺表对，得到的仍是整个高度上的最早者。 -/
theoremₛ Rmp_first_d.height_l (tr : M.TransitiveSet ρ) (sub : M.MemberSubset ρ θ)
    (first : Rmp_first_d k ω ρ D h P a) : Rmp_first_d k ω θ D h P a :=
  ⟨first.1.mono_l sub,first.2.1,fun Q b valid lt =>
    first.2.2 Q b (first.1.below_l tr valid lt) lt⟩

end YesMetaZFC.SetTheory.InnerModel
