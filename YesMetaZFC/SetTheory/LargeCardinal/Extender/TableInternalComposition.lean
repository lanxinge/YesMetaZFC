import YesMetaZFC.SetTheory.LargeCardinal.Extender.TableComposition
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceComposition

/-! # 已属于同一模型的反射表在该模型中复合
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω c R d d' f g P x y A V t H q μ E B C Q U W G : M.Domain}
variable {Q' q' K m : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 两张实表均在末站时，在该站内作通常的函数复合。无需另行传入定义域或值域。 -/
theoremₛ Ek_reflect_d.internal_comp_l (src : Ep_source_d I ω μ K W R)
    (first : Ek_reflect_d ω A d d' V U E) (second : Ek_reflect_d ω A d' μ U W H)
    (ew : M.mem E W) (hw : M.mem H W) :
    ∃ G, M.mem G W ∧ Ek_reflect_d ω A d μ V W G := by
  haveₛ⟨G,result,comp⟩ := first.comp_l k second
  haveₛ⟨P,Q,_,q,f⟩ := first.2.2.1
  haveₛ⟨Q',B,q',_,g⟩ := second.2.2.1
  obtain rfl := Z.1.eq_of_same_members Q Q' fun t => (q t).trans (q' t).symm
  haveₛ⟨c,m⟩ := src.code
  have tr := src.transitive
  have pw := sc_function_domain_mem_l Z src.omega tr m src.theory ew f
  have qw := sc_function_domain_mem_l Z src.omega tr m src.theory hw g
  have toW : Fn0_d Q W H := g.retarget_l fun _ _ xy => (rd_entry_transitive_l tr hw xy).2
  haveₛ⟨C,cw,cc⟩ := sc_compose_l Z src.omega tr m src.theory pw qw ew hw f toW
  have eq : C = G := by
    haveₛ⟨_,_,_,_,fg⟩ := result.2.2.1
    apply (fn0_function_l k cc.1).1.1.eq_of_pairMember_iff Z.1 (fn0_function_l k fg).1.1
    intro x y
    exact (cc.entry_l f toW).trans (comp x y).symm
  exact ⟨G,eq ▸ cw.1,result⟩

end YesMetaZFC.SetTheory.LargeCardinal
