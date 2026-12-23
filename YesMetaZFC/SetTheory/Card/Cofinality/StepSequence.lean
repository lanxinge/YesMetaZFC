import YesMetaZFC.SetTheory.Card.Cofinality.Countable

/-! # 从相邻项的不等式得到内部严格共尾列 -/

namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
variable (Z : M.Models ZF) {ω α f : M.Domain}
local_alias "k" => ZF.modelsKP Z

private set_predicate Cc_rise_d / cc_rise_m (x y) in M := ⟪x ∈ y⟫

include Z in
theoremₛ cofinal_steps_l (hw : M.IsOmega ω) (oa : M.IsOrdinal α)
    (fn : M.IsSetFunctionFromTo I f ω α)
    (step : ∀ ⦃m n x y⦄, M.SuccessorOf n m → M.PairMember I m x f → M.PairMember I n y f → M.mem x y)
    (cover : ∀ ⦃i⦄, M.mem i α → ∃ n x, M.PairMember I n x f ∧ M.mem i x) :
    M.IsCofinalOrdinalSequence I f ω α := by
  let η : Env M 0 := ⟨Fin.elim0,fun _ => f⟩
  let φ : BinarySchema 0 := { code := closedₛ cc_rise_m (.bound 1) .newest }
  have read x y : φ.denote η x y ↔ M.mem x y := readₛ cc_rise_sat_l ((η.push x).push y) ..
  have inc := rel_chain_l I Z φ η hw fn
    (fun x y z _ _ za xy yz =>
      (oa.mem za).transitive y ((read _ _).mp yz) x ((read _ _).mp xy))
    (fun _ _ _ _ succ xi yj => (read _ _).mpr (step succ xi yj))
  have ord : M.IsOrdinalValuedSequence I f ω :=
    ⟨⟨hw.isOrdinal k,fn.1,fn.2.1⟩,fun _ _ _ h => oa.mem (fn.output_mem_of_pairMember h)⟩
  have lim : M.IsLimitOrdinal α := by
    haveₛ⟨z,_,zw⟩ := hw.1.1
    haveₛ⟨x,xa,_⟩ := fn.2.2 _ zw
    refine ⟨oa,⟨x,xa⟩,?_⟩
    intro i ia
    haveₛ⟨_,y,ny,iy⟩ := cover ia
    exact ⟨y,fn.output_mem_of_pairMember ny,iy⟩
  letₛ D := ⟪ranₛ(f)⟫ using I with ran
  refine ⟨lim,⟨ord,fun m _ n _ mn x y mx ny => (read _ _).mp (inc m n x y mn mx ny)⟩,
    ⟨oa,ord,D,ran,?_⟩,fun _ _ _ h => fn.output_mem_of_pairMember h⟩
  intro i
  constructor
  · intro ia
    haveₛ⟨n,x,nx,ix⟩ := cover ia
    exact ⟨x,(ran x).mpr ⟨n,nx⟩,ix⟩
  · rintro ⟨x,xd,ix⟩
    haveₛ⟨_,nx⟩ := (ran x).mp xd
    exact oa.transitive _ (fn.output_mem_of_pairMember nx) _ ix

end YesMetaZFC.SetTheory.ZF
