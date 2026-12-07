import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! # 在有界 Woodin 集上构造内部递增序列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

/-- 逐次取界内的最小严格后继 Woodin。原 ZF 的函数图递归覆盖内部全部自然数。 -/
theorem wd_bounded_sequence_l (Z : M.Models ZF) {ω a Λ : M.Domain}
    (hw : M.IsOmega ω) (hΛ : M.IsOrdinal Λ) (ha : M.mem a Λ)
    (cof : ∀ x, M.mem x Λ → ∃ y, M.mem y Λ ∧ M.mem x y ∧ Woodin_d I y) :
    ∃ A o κ, Wd_sequence_d I ω A ∧ (∀ x, ¬ M.mem x o) ∧ M.PairMember I o κ A ∧
      M.mem a κ ∧ ∀ i y, M.PairMember I i y A → M.mem y Λ := by
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => Λ⟩
  let V : UnarySchema 0 := { code := closedₛ woodin_m (𝒞 := kpair_convention_l) .newest }
  obtain ⟨X, hX⟩ := ZF.separation_exists_d Z V ρ Λ
  have read x : M.mem x X ↔ M.mem x Λ ∧ Woodin_d I x :=
    (hX x).trans (and_congr_right fun _ => readₛ woodin_sat_l I Z.1 ..)
  let ξ : Env M 1 := ⟨fun _ => X, fun _ => Λ⟩
  let φ : BinarySchema 1 := {
    code := closedₛ .conj (.mem (.bound 1) .newest) (.conj (.mem .newest (.bound 2))
      (Formula.forallMem (.bound 2) (.imp (.mem (.bound 2) .newest) (Formula.subset (.bound 1) .newest)))) }
  have sat x y : φ.denote ξ x y ↔ M.mem x y ∧ M.mem y X ∧
      ∀ z, M.mem z X → M.mem x z → M.MemberSubset y z := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_forallMem_iff,Formula.satisfies_imp_iff,Formula.satisfies_subset_iff]
    rfl
  have total x (hx : M.mem x X) : ∃ y, φ.denote ξ x y := by
    let ψ : UnarySchema 1 := { code := .mem 1 0 }
    obtain ⟨S,hS⟩ := ZF.separation_exists_d Z ψ (ρ.push x) X
    have cut y : M.mem y S ↔ M.mem y X ∧ M.mem x y := hS y
    obtain_dep ⟨y,hy,hxy,wy⟩ := cof x ((read x).mp hx).1
    obtain_dep ⟨z,hz,least⟩ := hΛ.wellOrder.least S (fun t ht => ((read t).mp ((cut t).mp ht).1).1)
      ⟨y,(cut y).mpr ⟨(read y).mpr ⟨hy,wy⟩,hxy⟩⟩
    have ⟨zX,xz⟩ := (cut z).mp hz
    refine ⟨z,(sat x z).mpr ⟨xz,zX,fun t tX xt => ?_⟩⟩
    rcases least t ((cut t).mpr ⟨tX,xt⟩) with e | zt
    · exact fun b hb => (e b).mp hb
    · exact (hΛ.mem ((read t).mp tX).1).transitive.memberSubset zt
  obtain_dep ⟨f,hf,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ξ total (by
    intro x _ y z hy hz
    obtain_dep ⟨xy,yX,l⟩ := (sat x y).mp hy
    obtain_dep ⟨xz,zX,r⟩ := (sat x z).mp hz
    exact Z.1.eq_of_same_members y z (fun t => ⟨l z zX xz t,r y yX xy t⟩))
    (fun x y _ h => ((sat x y).mp h).2.1)
  obtain_dep ⟨κ,hκ,aκ,wκ⟩ := cof a ha
  obtain_dep ⟨A,fn,start,step⟩ := ZFC.iterate_l I Z hw hf ((read κ).mpr ⟨hκ,wκ⟩)
  obtain_dep ⟨o,ho,_⟩ := hw.1.1
  have val i y (e : M.PairMember I i y A) := (read y).mp (fn.output_mem_of_pairMember e)
  let rel : BinarySchema 0 := { code := .mem 1 0 }
  have inc := ZF.rel_chain_l I Z rel ρ hw fn
    (fun x y z _ _ hz xy yz => (hΛ.mem ((read z).mp hz).1).transitive y yz x xy)
    (fun i j x y s ix jy => ((sat x y).mp ((graph x y).mp (step i j x y s ix jy)).2).1)
  exact_pack ⟨A,o,κ,⟨fn.1,fn.2.1,fun i y e => (val i y e).2,inc⟩,ho,start o ho,aκ,fun i y e => (val i y e).1⟩

end YesMetaZFC.SetTheory.LargeCardinal
