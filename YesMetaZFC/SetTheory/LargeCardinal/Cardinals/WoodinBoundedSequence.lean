import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinInitial

/-! # 在有界 Woodin 集上构造内部递增序列 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project
universe u
variable {M : Structure.{u}} (I : kpair_convention_l.Interpretation M)

/-- 逐次取界内的最小严格后继 Woodin。原 ZF 的函数图递归覆盖内部全部自然数。 -/
theoremₛ wd_bounded_sequence_l (Z : M.Models ZF) {ω a Λ}
    (hw : M.IsOmega ω) (hΛ : M.IsOrdinal Λ) (ha : M.mem a Λ)
    (cof : ∀ x, M.mem x Λ → ∃ y, M.mem y Λ ∧ M.mem x y ∧ Woodin_d I y) :
    ∃ A o κ, Wd_sequence_d I ω A ∧ (∀ x, ¬ M.mem x o) ∧ M.PairMember I o κ A ∧
      M.mem a κ ∧ ∀ i y, M.PairMember I i y A → M.mem y Λ := by
  let ρ : Env M 0 := ⟨Fin.elim0, fun _ => Λ⟩
  obtainₛ X, read := ⟪x ∈ Λ | Woodin_d(x)⟫ using I
  obtainₛ f, hf, graph := ⟪x ∈ X ↦ y ∈ X | x ∈ y ∧ y ∈ X ∧ ∀ z ∈ X, x ∈ z → y ⊆ z⟫ using I
  case total =>
    intro x hx
    obtainₛ S, cut := ⟪y ∈ X | x ∈ y⟫
    obtain_dep ⟨y,hy,hxy,wy⟩ := cof x ((read x).mp hx).1
    obtain_dep ⟨z,hz,least⟩ := hΛ.wellOrder.least S (fun t ht => ((read t).mp ((cut t).mp ht).1).1)
      ⟨y,(cut y).mpr ⟨(read y).mpr ⟨hy,wy⟩,hxy⟩⟩
    have ⟨zX,xz⟩ := (cut z).mp hz
    refine ⟨z,⟨xz,zX,fun t tX xt => ?_⟩⟩
    rcases least t ((cut t).mpr ⟨tX,xt⟩) with e | zt
    · exact fun b hb => (e b).mp hb
    · exact (hΛ.mem ((read t).mp tX).1).transitive.memberSubset zt
  case unique =>
    intro x _ y z hy hz
    obtain_dep ⟨xy,yX,l⟩ := hy
    obtain_dep ⟨xz,zX,r⟩ := hz
    exact Z.1.eq_of_same_members y z (fun t => ⟨l z zX xz t,r y yX xy t⟩)
  obtain_dep ⟨κ,hκ,aκ,wκ⟩ := cof a ha
  obtain_dep ⟨A,fn,start,step⟩ := ZFC.iterate_l I Z hw hf ((read κ).mpr ⟨hκ,wκ⟩)
  obtain_dep ⟨o,ho,_⟩ := hw.1.1
  have val i y (e : M.PairMember I i y A) := (read y).mp (fn.output_mem_of_pairMember e)
  let rel : BinarySchema 0 := { code := .mem 1 0 }
  have inc := ZF.rel_chain_l I Z rel ρ hw fn
    (fun x y z _ _ hz xy yz => (hΛ.mem ((read z).mp hz).1).transitive y yz x xy)
    (fun i j x y s ix jy => (((graph x y).mp (step i j x y s ix jy)).2).1)
  exact_pack ⟨A,o,κ,⟨fn.1,fn.2.1,fun i y e => (val i y e).2,inc⟩,ho,start o ho,aκ,fun i y e => (val i y e).1⟩

end YesMetaZFC.SetTheory.LargeCardinal
