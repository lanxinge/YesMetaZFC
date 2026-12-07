import YesMetaZFC.SetTheory.Card.InfiniteBound
import YesMetaZFC.SetTheory.FunctionRetraction

/-! # 无限基数上的共尾重复列

对 κ×κ 编号并读取第一坐标。若某一行的编号有界，该行就把 κ
单射到一个更小的序数，与 κ 的基数性矛盾。
-/
namespace YesMetaZFC.SetTheory.ZF
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

theorem ord_repeat_l (Z : M.Models ZF) {ω κ : M.Domain} (hw : M.IsOmega ω)
    (inf : M.IsInfiniteCardinal I ω κ) :
    ∃ F, M.IsSetFunctionFromTo I F κ κ ∧ ∀ α β, M.mem α κ → M.mem β κ →
      ∃ i, M.mem i κ ∧ M.mem β i ∧ M.PairMember I i α F := by
  let w := omega_cardinal_l I Z hw
  have lim := infiniteCardinal_isLimitOrdinal Z I hw w inf
  obtain ⟨P,prod⟩ := exists_cartesianProduct Z I κ κ
  obtain ⟨g,gi⟩ := cartesianSquare_cardinalLessOrEqual_of_selfMultiplication Z I
    ⟨inf.1,Structure.Equinumerous.refl Z I κ⟩ prod (infiniteCardinal_selfMultiplication Z I hw w inf)
  obtain ⟨o,hο⟩ := lim.2.1
  obtain ⟨p,pair⟩ := I.total o o
  obtain_dep ⟨R,Rf,retract⟩ := injection_retract_l I Z gi (fun _ h => h) ((prod p).mpr ⟨o,hο,o,hο,pair⟩)
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => κ⟩
  let φ : BinarySchema 0 := {code := closedₛ .existsE (𝒞.code (.bound 2) (.bound 1) .newest)}
  have read p a : φ.denote ρ p a ↔ ∃ b, I.Codes p a b := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,I.realizes]
    rfl
  obtain_dep ⟨L,Lf,left⟩ := exists_setFunctionFromTo_of_denote Z I φ ρ (source := P) (target := κ)
    (fun p hp => by obtain_dep ⟨a,_,b,_,ab⟩ := (prod p).mp hp; exact ⟨a,(read p a).mpr ⟨b,ab⟩⟩)
    (fun p _ a b ha hb => by
      obtain ⟨x,hx⟩ := (read p a).mp ha
      obtain ⟨y,hy⟩ := (read p b).mp hb
      exact (I.injective hx hy).1)
    (fun p a hp ha => by
      obtain ⟨b,hb⟩ := (read p a).mp ha
      obtain_dep ⟨a',h',b',_,h⟩ := (prod p).mp hp
      exact (I.injective h hb).1 ▸ h')
  obtain_dep ⟨F,Ff,comp⟩ := exists_compositionFunction Z I Rf Lf
  refine ⟨F,Ff,fun α β hα hβ => ?_⟩
  let σ : Env M 1 := ⟨fun _ => α,fun _ => α⟩
  let ψ : BinarySchema 1 := {code := closedₛ 𝒞.code .newest (.bound 2) (.bound 1)}
  have law a b : ψ.denote σ a b ↔ I.Codes b α a := readₛ I.realizes ..
  obtain_dep ⟨H,Hf,Hd⟩ := exists_setFunctionFromTo_of_denote Z I ψ σ (source := κ) (target := P)
    (fun a _ => (I.total α a).imp fun p hp => (law a p).mpr hp)
    (fun a _ p q hp hq => I.unique ((law a p).mp hp) ((law a q).mp hq))
    (fun a p ha hp => (prod p).mpr ⟨α,hα,a,ha,(law a p).mp hp⟩)
  have Hi : M.IsSetInjectionFromTo I H κ P := ⟨Hf,fun a b p ap bp =>
    (I.injective ((law a p).mp ((Hd a p).mp ap).2) ((law b p).mp ((Hd b p).mp bp).2)).2⟩
  obtain_dep ⟨J,Jf,jrow⟩ := exists_compositionFunction Z I Hf gi.1
  have injective a b i (ai : M.PairMember I a i J) (bi : M.PairMember I b i J) : a = b := by
    obtain_dep ⟨_,p,hp,pi⟩ := (jrow a i).mp ai
    obtain_dep ⟨_,q,hq,qi⟩ := (jrow b i).mp bi
    obtain rfl := gi.2 p q i pi qi
    exact Hi.2 a b p hp hq
  have found : ∃ p i, M.PairMember I p i g ∧ (∃ a, I.Codes p α a) ∧ M.mem β i := by
    apply Classical.byContradiction
    intro no
    obtain_dep ⟨b,bκ,bβ⟩ := lim.2.2 β hβ
    have sub : M.MemberSubset b κ := lim.1.transitive b bκ
    have into : M.IsSetFunctionFromTo I J κ b := ⟨Jf.1,Jf.2.1,fun a ha => by
      obtain_dep ⟨i,hi,ai⟩ := Jf.2.2 a ha
      obtain_dep ⟨_,p,hp,pi⟩ := (jrow a i).mp ai
      have nb : ¬ M.mem β i := fun h => no ⟨p,i,pi,⟨a,(law a p).mp ((Hd a p).mp hp).2⟩,h⟩
      rcases lim.1.wellOrder.linear.compare i hi β hβ with eq | lt | gt
      · exact ⟨i,(Z.1.eq_of_same_members i β eq).symm ▸ bβ,ai⟩
      · exact ⟨i,(lim.1.mem bκ).transitive β bβ i lt,ai⟩
      · exact (nb gt).elim⟩
    exact (inf.1.2 b bκ (equinumerous_of_cardinalLessOrEqual Z I (exists_inclusionInjection Z I sub)
      ⟨J,into,injective⟩)).elim
  obtain_dep ⟨p,i,pi,⟨a,code⟩,bi⟩ := found
  have hi := gi.1.output_mem_of_pairMember pi
  exact ⟨i,hi,bi,(comp i α).mpr
    ⟨hi,p,retract p i pi,(left p α).mpr ⟨gi.1.input_mem_of_pairMember pi,(read p α).mpr ⟨a,code⟩⟩⟩⟩

end YesMetaZFC.SetTheory.ZF
