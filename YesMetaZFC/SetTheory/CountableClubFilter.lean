import YesMetaZFC.SetTheory.CountableClubBasis

/-! # 可数子集的 club 滤子与平稳检验 -/

namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}}
variable {ω W : M.Domain}

variable {𝒞 : OrderedPairConvention}

/-- 性质在一个内部 club 上处处成立。性质本身不必有模型中的集合码。 -/
def Cc_on_club_d (I : 𝒞.Interpretation M) (ω W : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∃ F, Cc_club_d I ω W F ∧ ∀ N, M.mem N F → P N

/-- 性质与每个内部 club 相交，不把外部谓词当作内部集合使用。 -/
def Cc_frequent_d (I : 𝒞.Interpretation M) (ω W : M.Domain) (P : M.Domain → Prop) : Prop :=
  ∀ F, Cc_club_d I ω W F → ∃ N, M.mem N F ∧ P N

variable {I : 𝒞.Interpretation M} {P Q : M.Domain → Prop}

theoremₛ Cc_on_club_d.mono_l (one : Cc_on_club_d I ω W P) (step : ∀ N, P N → Q N) :
    Cc_on_club_d I ω W Q := by
  haveₛ⟨F,club,read⟩ := one
  exact ⟨F,club,fun N h => step _ (read N h)⟩

theoremₛ Cc_on_club_d.some_l (Z : M.Models ZF) (hw : M.IsOmega ω) (one : Cc_on_club_d I ω W P) :
    ∃ N, P N := by
  haveₛ⟨F,club,read⟩ := one
  haveₛ⟨N,nf,_⟩ := (club.basis_l I Z hw).1
  exact ⟨N,read N nf⟩

theoremₛ Cc_frequent_d.meet_l (one : Cc_frequent_d I ω W P) (two : Cc_on_club_d I ω W Q) :
    ∃ N, P N ∧ Q N := by
  haveₛ⟨F,club,read⟩ := two
  haveₛ⟨N,nf,good⟩ := one _ club
  exact ⟨N,good,read N nf⟩

theoremₛ cc_frequent_iff_l : Cc_frequent_d I ω W P ↔ ¬ Cc_on_club_d I ω W (fun N => ¬ P N) := by
  constructor
  · intro hp bad
    haveₛ⟨_,yes,no⟩ := hp.meet_l bad
    exact no yes
  intro no F club
  exact Classical.byContradiction fun miss => no ⟨F,club,fun N nf pn => miss ⟨N,nf,pn⟩⟩

end YesMetaZFC.SetTheory
