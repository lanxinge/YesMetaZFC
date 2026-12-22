import YesMetaZFC.Model.SetTheory.Internal.QuotientPredicate
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameLanguage

/-! # 名字结构中的有限标号与四元组

在原结构中用一个有序对区分旧谓词与新记录。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} {n l : Nat} (k : M.Models KP)
    {D : UnarySchema l} {G : BinarySchema l} {σ : Env N l}
local_alias "I" => kp_pair_l k
variable {X P c R : M.Domain} {name : N.Domain → M.Domain → Prop} (src : Spred_d I c X P R)
local_alias "U" => smdl_structure_l I (R := R) src.1.2.1
local_alias "Def" => Iq_def_d (N := U) σ (fun z x => name z x.val)
variable (tr : M.TransitiveSet X) (read : Iq_read_d (N := U) D G σ (fun z x => name z x.val))
include tr read

theoremₛ Iq_read_d.tag_l (r : Nat) (p i : Fin n) :
    Def (fun y : Fin n → U.Domain => Ra_tag_d r X (y p).val (y i).val) := by
  let body : Formula 1 (n+1) := .conj (num0_m r .newest)
    (kpair0_m (.bound p.succ) .newest (.bound i.succ))
  have closed : body.FreeClosed := by
    simp -implicitDefEqProofs [body,Definitional.Formula.FreeClosed]
  have delta : body.IsDelta0 := .conj (num0_delta_l ..) (kpair0_delta_l ..)
  apply read.define_l (.existsE (pr_base_m body)) (pr_base_closed_l _ closed)
  intro η
  have test (z : U.Domain) : Formula.satisfies (η.push z) (pr_base_m body) ↔
      Num_d r z.val ∧ KPair_d M (η.bound p).val z.val (η.bound i).val := by
    apply (pr_base_sat_l I k src tr _ body delta).trans
    simp only [body,Formula.satisfies_conj_iff,num0_sat_l k.1 r,kpair0_sat_l k.1]
    rfl
  simp only [Formula.satisfies_exists_iff,test]
  exact ⟨fun ⟨z,h⟩ => ⟨z.val,z.property,h⟩,fun ⟨z,zx,h⟩ => ⟨⟨z,zx⟩,h⟩⟩

theoremₛ Iq_read_d.quad_l (p i j a b : Fin n) :
    Def (fun y : Fin n → U.Domain => Rd_quad_d (y p).val (y i).val (y j).val (y a).val (y b).val) := by
  let body : Formula 1 (n+1) := .conj (kpair0_m .newest (.bound a.succ) (.bound b.succ))
    (rd_triple0_m (.bound p.succ) (.bound i.succ) (.bound j.succ) .newest)
  have closed : body.FreeClosed := by simp -implicitDefEqProofs [body,Definitional.Formula.FreeClosed]
  have delta : body.IsDelta0 := .conj (kpair0_delta_l ..) (rd_triple0_delta_l ..)
  apply read.define_l (.existsE (pr_base_m body)) (pr_base_closed_l _ closed)
  intro η
  have test (z : U.Domain) : Formula.satisfies (η.push z) (pr_base_m body) ↔
      KPair_d M z.val (η.bound a).val (η.bound b).val ∧
      Rd_triple_d (η.bound p).val (η.bound i).val (η.bound j).val z.val := by
    apply (pr_base_sat_l I k src tr _ body delta).trans
    simp only [body,Formula.satisfies_conj_iff,kpair0_sat_l k.1,rd_triple0_sat_l k.1]
    rfl
  simp only [Formula.satisfies_exists_iff,test]
  refine ⟨fun ⟨z,h⟩ => ⟨z.val,h⟩,?_⟩
  rintro ⟨z,ab,q,jz,iq⟩
  have zx := (jz.mem_l M tr (iq.mem_l M tr (η.bound p).property).2).2
  exact ⟨⟨z,zx⟩,ab,q,jz,iq⟩

end YesMetaZFC.SetTheory.Internal
