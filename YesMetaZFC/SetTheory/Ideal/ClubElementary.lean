import YesMetaZFC.SetTheory.Ideal.ClubFinitary
import YesMetaZFC.Model.SetTheory.Embedding.Elementary
import YesMetaZFC.Model.SetTheory.Reflection.RankSkolem

/-! # 正则不可数基数上的初等子结构 club -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable {ω κ c X R F : M.Domain}

/-- 给定一条连续小集列，固定一张司寇伦选择图。
所得 club 上的每个原有阶段都对全部模型内公式初等。 -/
theoremₛ Oc_filtration_d.elementary_club_l (CM : M.Models ZFC)
    (hw : M.IsOmega ω) (wk : M.mem ω κ) (reg : M.IsRegularCardinal I κ)
    (model : Smdl_d I c X R) (fil : Oc_filtration_d I κ X F) :
    ∃ Γ, Oc_club_d κ Γ ∧ ∀ i V, M.mem i Γ → M.PairMember I i V F →
      M.IsLimitOrdinal i ∧ ∃ e S, Ssub_d I c e X R V S ∧ Selem_d I ω c e := by
  have Z := ZFC.models_zf_l CM
  haveₛ⟨u,C,S,T,D,f,sk⟩ := ssk_exists_l I CM hw c model.2.1
  letₛ j := ⟪idₛ(ω)⟫ using I
  have size := ZF.countable_product_l I Z hw (scode_countable_l I Z hw sk.codes) ⟨j,hj.1⟩ sk.labels
  haveₛ⟨Γ,club,read⟩ := fil.closed_club_l I Z hw wk reg wk size sk.graph
  refine ⟨Γ,club,?_⟩
  intro i V ig iv
  have ⟨lim,closed⟩ := read i V ig iv
  have sub := (fil.2.2.1 i V iv).1
  exact ⟨lim,selem_of_skolem_l I Z hw model sk.codes sub (sk.point_mem_l I Z hw model closed)
    (sk.closed_l I sub closed)⟩

end YesMetaZFC.SetTheory.Ideal
