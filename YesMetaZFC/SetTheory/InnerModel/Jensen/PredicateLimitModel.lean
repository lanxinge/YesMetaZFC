import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLimit
import YesMetaZFC.SetTheory.InnerModel.Order.Relation

/-! # 在 KP 中给直极限的实际图配备谓词结构码 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X A Y B f g j k' p' x y a b c d R S : M.Domain}
variable {U V P Q e h t : M.Domain} {n : Nat}
variable {L : M.Domain → M.Domain → M.Domain → Prop}

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k

theoremₛ spred_kp_l (ne : ∃ x, M.mem x X) (sub : M.MemberSubset A X) :
    ∃ c R, Spred_d I c X A R := by
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ .disj (.mem (.bound 1) .newest)
      (.conj (Formula.extensionalEq (.bound 1) .newest) (.mem (.bound 1) (.bound 2)))
    delta0 := deltaₛ .disj (.mem ..) (.conj (.atom ..) (.mem ..)) }
  let ρ : Env M 1 := ⟨fun _ => A,fun _ => A⟩
  obtain_dep ⟨R,rel⟩ := rw_rel_exists_l k φ ρ X
  obtain_dep ⟨c,tag⟩ := I.total X R
  refine ⟨c,R,⟨tag,ne,?_,fun _ _ => rel.bounded_l.entry_l⟩,sub,?_⟩
  · intro t ht
    obtain_dep ⟨x,_,y,_,key⟩ := rel.bounded_l t ht
    exact ⟨x,y,key⟩
  · intro x y
    refine (rel.entry_l k).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,
      Formula.satisfies_mem_iff,Formula.satisfies_extensionalEq_iff_eq k.1]
    rfl

theoremₛ Pl_cone_d.sigma_l (cone : Pl_cone_d k L Y B) (leg : L X A f)
    (ne : ∃ x, M.mem x X) (sub : M.MemberSubset B Y) :
    Spred_s1_emb_d I X A Y B f := by
  obtain_dep ⟨x,xx⟩ := ne
  obtain_dep ⟨y,yy,_⟩ := (cone.inject leg).1.2.2 _ xx
  obtain_dep ⟨d,S,sy⟩ := spred_kp_l k ⟨y,yy⟩ sub
  obtain_dep ⟨_,_,_,_,_,_,⟨c,R,_,_,sx,_,_⟩,_⟩ := cone.later leg y yy
  exact ⟨c,R,d,S,sx,sy,cone.elementary_l k sy sx leg⟩

end YesMetaZFC.SetTheory.InnerModel
