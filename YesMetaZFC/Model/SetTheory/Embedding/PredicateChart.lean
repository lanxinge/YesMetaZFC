import YesMetaZFC.Model.SetTheory.Embedding.FiniteArrowCheck
import YesMetaZFC.Model.SetTheory.ReducedPower.SourceModelCheck

/-! # 谓词结构之间完整初等图的有界检验

把两份结构及其有限赋值真值表放在同一集合 D 内。只要求 D 容纳这些见证，
允许它同时容纳与初等图有关的其他证书。
-/

namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}
variable {C J J' : M.Domain}

set_predicate Spred0_d / spred0_m (c X A R) in M using (Extensional M) :=
  ⟪Smdl0_d(c,X,R) ∧ A ⊆ X ∧ ∀ x ∈ X, ∀ y ∈ X,
    rd_entry0_sat_l(x,y,R) ↔ x ∈ y ∨ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧ x ∈ A⟫

theoremₛ spred0_delta_l {n} (c X A R : Term n) : (spred0_m c X A R).IsDelta0 :=
  .conj (smdl0_delta_l ..) (.conj (.atom ..) (.forallMem _ (.forallMem _
    (.iff (rd_entry0_delta_l ..) (.disj (.mem ..) (.conj (.atom ..) (.mem ..)))))))

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k

theoremₛ spred0_iff_l : Spred0_d c X A R ↔ Spred_d I c X A R := by
  constructor
  · rintro ⟨c0,sub,rel⟩
    have mdl := (smdl0_iff_l k).mp c0
    refine ⟨mdl,sub,fun x y => ⟨fun xy => ?_,?_⟩⟩
    · obtain ⟨xx,yx⟩ := mdl.2.2.2 x y xy
      exact ⟨xx,yx,(rel x xx y yx).mp xy⟩
    · exact fun ⟨xx,yx,h⟩ => (rel x xx y yx).mpr h
  · rintro ⟨mdl,sub,rel⟩
    exact ⟨(smdl0_iff_l k).mpr mdl,sub,fun x xx y yx =>
      (rel x y).trans ⟨fun h => h.2.2,fun h => ⟨xx,yx,h⟩⟩⟩

set_predicate Sft_copy_d / sft_copy_m (ω L C X A Y B j D) in M using k, k.1 :=
  ⟪∃ c ∈ D, ∃ R ∈ D, ∃ d ∈ D, ∃ S ∈ D, Spred0_d(c,X,A,R) ∧ Spred0_d(d,Y,B,S) ∧
    ∃ J ∈ D, ∃ V ∈ D, ∃ T ∈ D, ∃ U ∈ D, Sft_arrow_d(ω,L,C,X,R,Y,S,j,J,V,T,U)⟫

theoremₛ sft_copy_delta_l {n} (ω L C X A Y B j D : Term n) :
    (sft_copy_m ω L C X A Y B j D).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.conj (spred0_delta_l ..)
    (.conj (spred0_delta_l ..) (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
      (sft_arrow_delta_l ..))))))))))

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I₀" => kp_pair_l K

theoremₛ Sft_copy_d.read_l (hw : M.IsOmega ω) (prod : M.IsCartesianProduct I₀ P ω ω)
    (ops : M.IsCartesianProduct I₀ L ω P) (codes : Scode_d I₀ ω C)
    (h : Sft_copy_d K ω L C X A Y B j D) : Spred_emb_d I₀ ω X A Y B j := by
  obtain_dep ⟨c,_,R,_,d,_,S,_,left,right,_,_,_,_,_,_,_,_,check⟩ := h
  have src := (spred0_iff_l K).mp left
  have dst := (spred0_iff_l K).mp right
  exact ⟨c,R,d,S,src,dst,check.read_l Z hw prod ops codes src.1 dst.1⟩

end YesMetaZFC.SetTheory.Internal
