import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyHistory
import YesMetaZFC.SetTheory.LargeCardinal.Extender.IndexedCritical
import YesMetaZFC.SetTheory.LargeCardinal.Extender.RawAgreementRead

/-! # 实际复制历史的所有内部有限结点保持连续统闭性 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Ic_continuum_step_d / ic_continuum_step_m (H G τ ω i) in M using Z.1, I :=
  ⟪i ∈ ω → ∀ X A π z W α, Ic_at_d(H,i,X,A,π,z,W,α) →
    Ec_closed_d(τ,W) ∧ ∀ k g, it_map_sat_l(G,k,i,g) → ∀ x, Formula.satisfies_isOrdinal_iff(x) →
      Formula.satisfies_cardinalLessOrEqual_iff(x,τ) → rd_entry0_sat_l(x,x,g)⟫

/-- 对原模型的内部自然数作强归纳。活动步同时使用所属结点与施加前驱的闭性，
    空操作读取同一行。两个前驱都严格低于后继编号。 -/
theorem Ic_history_d.continuum_l (CM : M.Models ZFC)
    {ω c T Q G E L H Q' G' o X₀ A₀ π₀ z₀ W₀ α₀ τ P : M.Domain}
    (tree : It_tree_d Z ω c ω T Q G E)
    (hist : Ic_history_d Z ω T Q G E L ω H T Q' G')
    (empty : ∀ a, ¬ M.mem a o) (root : Ic_at_d H o X₀ A₀ π₀ z₀ W₀ α₀)
    (start : Ec_closed_d τ W₀) (pow : M.IsPowerSetOf P ω) (card : M.IsCardinalOf I τ P) :
    ∀ i X A π z W α, M.mem i ω → Ic_at_d H i X A π z W α →
      Ec_closed_d τ W ∧ ∀ k g, It_map_d G' k i g → ∀ x, M.IsOrdinal x → M.CardinalLessOrEqual I x τ → Rd_entry_d x x g := by
  let hKP := ZF.modelsKP Z
  let diag := hist.diagram
  let ρ : Env M 4 := ⟨fun i => [ω,τ,G',H].get i,fun _ => ω⟩
  let φ : UnarySchema 4 := { code := closedₛ ic_continuum_step_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest }
  have sat i : φ.denote ρ i ↔ Ic_continuum_step_d Z H G' τ ω i :=
    readₛ ic_continuum_step_sat_l Z Z (ρ.push i) ..
  have refl {j X A π z V α g} (atj : Ic_at_d H j X A π z V α) (cl : Ec_closed_d τ V)
      (jg : It_map_d G' j j g) : ∀ x, M.IsOrdinal x → M.CardinalLessOrEqual I x τ → Rd_entry_d x x g := by
    obtain ⟨_,_,jz,row⟩ := hist.row_l Z atj
    obtain ⟨_,_,R,_,_,_,_,_,m,_,src,_,_,_,_⟩ := row
    have map := diag.elementary j j g z V R z V R jg jz jz m.1 m.1
    intro x ox small
    obtain ⟨y,_,xy⟩ := map.1.1.2.2 x (cl.small_ordinal_mem_l Z src.source m ox small)
    exact (diag.identity j g jg x y xy).symm ▸ xy
  intro j C B ψ v V γ hj aj
  apply (sat j).mp (ZF.mem_ind_l M Z I φ ρ ?_ j) hj C B ψ v V γ aj
  intro j ih
  apply (sat j).mpr
  intro hj C B ψ v V γ aj
  classical
  by_cases nonempty : ∃ x, M.mem x j
  · obtain ⟨i,hi,succ⟩ := tree.omega.exists_predecessor_of_mem_of_nonempty Z hj nonempty
    obtain ⟨k,b,a,d,f,p,pred,hb,ha,hd,kjf,hp,step⟩ := tree.steps i j hj succ
    obtain ⟨_,X,A,π,z,W,α,ak,_,hz,parent⟩ := hist.at_l Z
      (tree.omega.transitive hKP j hj k pred.1)
    obtain ⟨_,Y,D,σ,u,U,β,ai,_,hu,owner⟩ := hist.at_l Z hi
    have parentData := (sat k).mp (ih k pred.1) (tree.omega.transitive hKP j hj k pred.1) X A π z W α ak
    have ownerClosed := (sat i).mp (ih i succ.predecessor_mem) hi Y D σ u U β ai
    obtain ⟨g,hg⟩ := hist.diagram.map_l Z (tree.diagram.map_bound_l Z kjf)
    have finish (cl : Ec_closed_d τ V) (fix : ∀ x, M.IsOrdinal x → M.CardinalLessOrEqual I x τ → Rd_entry_d x x g) :
        Ec_closed_d τ V ∧ ∀ l f, It_map_d G' l j f → ∀ x, M.IsOrdinal x → M.CardinalLessOrEqual I x τ → Rd_entry_d x x f := by
      refine ⟨cl,fun l f hf x ox small => ?_⟩
      by_cases eq : l = j
      · exact refl aj cl (eq ▸ hf) x ox small
      · have lk := ((pred.2 l).mp (diag.map_bound_l Z hf)).resolve_left eq
        obtain ⟨a,ha⟩ := diag.map_l Z lk
        exact diag.comp l k j a g f ha hg hf x x x (parentData.2 l a ha x ox small) (fix x ox small)
    rcases step with ⟨pad,ki,_,_⟩ | ⟨κ,r,F,_,_,_,_,payload,_⟩
    · obtain ⟨same,fixed⟩ := hist.pads i j p succ hj hp pad
      obtain ⟨e,ie,row⟩ := ai
      have an : Ic_at_d H j Y D σ u U β := ⟨e,(same e).mp ie,row⟩
      have eq := (an.unique_l hKP hist.function aj).2.2.2.2.1
      have cl : Ec_closed_d τ V := eq ▸ ownerClosed.1
      refine finish cl (fun x ox small => ?_)
      obtain ⟨_,_,jv,row⟩ := hist.row_l Z aj
      obtain ⟨_,_,R₁,_,_,_,_,_,m₁,_,_,_,_,_,_⟩ := row
      obtain ⟨_,_,R,_,_,_,_,_,mW,_,sW,_,_,_,_⟩ := parent
      have map := diag.elementary k j g z W R v V R₁ hg hz jv mW.1 m₁.1
      obtain ⟨y,_,xy⟩ := map.1.1.2.2 x (parentData.1.small_ordinal_mem_l Z sW.source mW ox small)
      have hg' : It_map_d G' i j g := ki ▸ hg
      exact (fixed g x y hg' xy).symm ▸ xy
    · obtain ⟨κ',r',F',_,_,_,ultra,ag,qual⟩ := hist.steps i j k
        Y D σ u U β X A π z W α C B ψ v V γ p κ r F g succ pred ai ak aj hp payload hg
      obtain ⟨_,_,R,_,_,_,_,_,mW,_,sW,_,_,_,_⟩ := parent
      obtain ⟨_,_,S,_,_,_,_,_,mU,_,sU,_,_,_,_⟩ := owner
      obtain ⟨_,_,_,next⟩ := hist.row_l Z aj
      obtain ⟨_,_,T₀,_,_,_,_,_,mV,_,_,_,_,_,_⟩ := next
      obtain ⟨S',_,_,mU',loc,strength,inacc⟩ := qual
      have eq := (smdl_unique_l I mU'.1 mU.1).2
      subst S'
      obtain ⟨hwU,hκU,_,_,pre⟩ := (it_local_mem_l I ⟨u,mU⟩).mp loc
      simp only [ex_short_m,ex_pre_m,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at pre
      have oκ := (loc.ordinals_l hKP sU.source.transitive ⟨u,mU⟩).1
      obtain ⟨Kᵤ,aU⟩ := sU.source.rebase_l hκU (oκ.transitive ω pre.1.2.2.1)
        (sc_ordinal_small_l Z tree.omega sU.source.transitive mU sU.source.theory hκU oκ)
      have reverse : Ea_agree_d ω κ' U W := fun n D B hn hd sub => (ag n D B hn hd sub).symm
      obtain ⟨K𝓌,aW⟩ := reverse.subset_l.alphabet_l Z aU sW.source oκ
      obtain ⟨hierarchy,xp,_,_⟩ := sW.read_l Z
      obtain ⟨_,op,oc,closure⟩ := sU.read_l Z
      obtain ⟨regular,sizes⟩ := closure r' inacc
      have limit := inacc.limit_l hKP sU.source.transitive (sU.source.algebra_l hKP).pair
      have branches := (sU.closed.bounded_l I).branch_l hKP tree.omega sU.source.transitive mU hwU
      obtain ⟨cl,fix⟩ := ultra.continuum_closed_l Z CM aW aU ag pow card parentData.1 ownerClosed.1
        branches hierarchy xp op oc regular sizes limit loc strength mW mV
      exact finish cl fix
  · have jo := Z.1.eq_of_same_members j o (fun x =>
      ⟨fun h => (nonempty ⟨x,h⟩).elim,fun h => (empty x h).elim⟩)
    subst j
    have cl : Ec_closed_d τ V := (root.unique_l hKP hist.function aj).2.2.2.2.1 ▸ start
    refine ⟨cl,fun l f hf x ox small => ?_⟩
    have eq := (diag.order.forward l o (diag.map_bound_l Z hf)).resolve_right (empty l)
    exact refl aj cl (eq ▸ hf) x ox small

end YesMetaZFC.SetTheory.LargeCardinal
