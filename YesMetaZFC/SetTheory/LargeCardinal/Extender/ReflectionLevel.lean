import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorHeight
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHereditaryCut

/-! # 共同载体的内部后继基数层
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω e d f x A h H μ C U θ : M.Domain}

/-- 载体 C 内高度为 d⁺ 的传递层。只记录在含有 C 的传递模型中可重读的
有界性质。构造时用的 Jensen 谓词可能不属于该模型。 -/
structure Ek_level_d (ω C d θ H : M.Domain) : Prop where
  above : M.mem ω d
  index : Ra_card_d d C
  lt : M.mem d θ
  card : Ra_card_d θ C
  limit : M.IsLimitOrdinal θ
  transitive : M.TransitiveSet H
  closed : Rd_closed_d H
  height : Ra_height_d θ H
  mem : M.mem H C
  numbers : Ra_local_size_d d θ H
  agree : Ra_agree_d d H C
  hereditary : ∀ x, M.mem x H ↔ Ra_hered_d d C x

/-- 这确为 C 的内部后继。任何中间的基数都会被层中已有的单射压小。 -/
theoremₛ Ek_level_d.next_l (h : Ek_level_d ω C d θ H)
    (big : Ra_card_d μ C) (dm : M.mem d μ) : ¬ M.mem μ θ := by
  intro mt
  haveₛ⟨f,fh,inj⟩ := h.numbers _ mt
  exact big.2.2 _ dm ⟨f,h.agree.sub _ fh,inj⟩

theoremₛ Ek_level_d.unique_l (k : M.Models KP)
    (first : Ek_level_d ω C d θ H) (second : Ek_level_d ω C d μ U) :
    θ = μ ∧ H = U := by
  have eq := k.1.eq_of_same_members H U fun x => (first.hereditary x).trans (second.hereditary x).symm
  rcases KP.ordinal_trichotomy_l k first.limit.1 second.limit.1 with e | lt | gt
  · exact ⟨e,eq⟩
  · exact (second.next_l first.card first.lt lt).elim
  exact (first.next_l second.card second.lt gt).elim

end YesMetaZFC.SetTheory.LargeCardinal
