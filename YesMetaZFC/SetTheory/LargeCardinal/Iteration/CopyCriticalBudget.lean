import YesMetaZFC.SetTheory.LargeCardinal.Iteration.CopyContinuum
import YesMetaZFC.SetTheory.LargeCardinal.Game.RawCritical
import YesMetaZFC.Tactic.Witness.Let

/-! # 原根切片给工作复制的指定临界点界 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate Ic_fixed_step_d / ic_fixed_step_m (H G ξ ω i) in M using Z.1 :=
  ⟪i ∈ ω → ∀ X A π z W α, Ic_at_d(H,i,X,A,π,z,W,α) →
    ξ ∈ W ∧ ∀ k g, it_map_sat_l(G,k,i,g) → ∀ x, x ∈ ξ ∨ esp_eq(x,ξ) → rd_entry0_sat_l(x,x,g)⟫

/-- 原根序数在所有原所属模型中的根腿像都低于其活动临界点。
    复制方块和内部自然数强归纳使这条不等式在工作侧成为同一个地面临界点下界。 -/
theoremₛ Ic_history_d.fixed_budget_l
    {ω c T Q G E L H Q' G' o X₀ A₀ π₀ z₀ W₀ α₀ R₀ γ₀ D₀ C₀ a ξ}
    (tree : It_tree_d Z ω c ω T Q G E) (hist : Ic_history_d Z ω T Q G E L ω H T Q' G')
    (raw : Tg_raw_critical_d I X₀ R₀ γ₀ D₀ C₀ o Q G E)
    (empty : ∀ x, ¬ M.mem x o) (root : Ic_at_d H o X₀ A₀ π₀ z₀ W₀ α₀)
    (aD : M.mem a D₀) (aγ : Rd_entry_d a γ₀ R₀) (aξ : Rd_entry_d a ξ π₀) :
    ∀ j X A π z W α, M.mem j ω → Ic_at_d H j X A π z W α →
      M.mem ξ W ∧ ∀ k g, It_map_d G' k j g → ∀ x, M.mem x ξ ∨ x = ξ → Rd_entry_d x x g := by
  let kp := ZF.modelsKP Z
  let diag := hist.diagram
  obtain_dep ⟨_,_,_,r₀⟩ := hist.row_l Z root
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,s₀,h₀,_,_,m₀⟩ := r₀
  have aX := m₀.1.1.input_mem_of_pairMember aξ
  have ξW₀ := s₀.source.transitive A₀ h₀ ξ (m₀.1.1.output_mem_of_pairMember aξ)
  have point {W x : M.Domain} (tr : M.TransitiveSet W) (h : M.mem ξ W) (hx : M.mem x ξ ∨ x = ξ) : M.mem x W :=
    hx.elim (tr ξ h x) (fun e => e.symm ▸ h)
  have refl {j X A π z V α g} (atj : Ic_at_d H j X A π z V α) (h : M.mem ξ V)
      (jg : It_map_d G' j j g) (x : M.Domain) (hx : M.mem x ξ ∨ x = ξ) : Rd_entry_d x x g := by
    obtain_dep ⟨_,_,jz,row⟩ := hist.row_l Z atj
    obtain_dep ⟨_,_,R,_,_,_,_,_,m,_,src,_,_,_,_⟩ := row
    have map := diag.elementary j j g z V R z V R jg jz jz m.1 m.1
    obtain_dep ⟨y,_,xy⟩ := map.1.1.2.2 x (point src.source.transitive h hx)
    exact (diag.identity j g jg x y xy).symm ▸ xy
  have all : ∀ s, M.mem s ω → ∀ j, M.mem j s → Ic_fixed_step_d H G' ξ ω j := by
    apply tree.omega.induction
    · letₛ S := ⟪s ∈ ω | ∀ j ∈ s, ic_fixed_step_sat_l(H, G', ξ, ω, j)⟫ with hs
      exact ⟨S, hs⟩
    · exact fun _ he j hj => (he j hj).elim
    · intro j hj ih s hs l hl
      rcases (hs l).mp hl with hlj | eq
      · exact ih l hlj
      · have eq := Z.1.eq_of_same_members l j eq
        subst l
        intro _ C B ψ v V γ aj
        classical
        by_cases nonempty : ∃ x, M.mem x j
        · obtain_dep ⟨i,hi,succ⟩ := tree.omega.exists_predecessor_of_mem_of_nonempty Z hj nonempty
          obtain_dep ⟨k,b,d,e,f,p,pred,_,_,_,kjf,hp,step⟩ := tree.steps i j hj succ
          have hk := tree.omega.transitive kp j hj k pred.1
          obtain_dep ⟨_,X,A,π,z,W,α,ak,_,hz,parent⟩ := hist.at_l Z hk
          obtain_dep ⟨cY,Y,D,σ,u,U,β,ai,ic,_,owner⟩ := hist.at_l Z hi
          have kfix := ih k pred.1 hk X A π z W α ak
          have ifix := ih i succ.predecessor_mem hi Y D σ u U β ai
          obtain_dep ⟨g,hg⟩ := diag.map_l Z (tree.diagram.map_bound_l Z kjf)
          obtain_dep ⟨_,_,jv,next⟩ := hist.row_l Z aj
          obtain_dep ⟨_,_,R,_,_,_,_,_,mW,_,sW,_,_,_,_⟩ := parent
          obtain_dep ⟨_,_,T₀,_,_,_,_,_,mV,_,_,_,_,_,_⟩ := next
          have map := diag.elementary k j g z W R v V T₀ hg hz jv mW.1 mV.1
          have edge : ∀ x, M.mem x ξ ∨ x = ξ → Rd_entry_d x x g := by
            rcases step with ⟨pad,ki,_,_⟩ | ⟨κ,ℓ,F,_,_,_,_,payload,_⟩
            · have fixed := (hist.pads i j p succ hj hp pad).2
              intro x hx
              obtain_dep ⟨y,_,xy⟩ := map.1.1.2.2 x (point sW.source.transitive kfix.1 hx)
              exact (fixed g x y (ki ▸ hg) xy).symm ▸ xy
            · obtain_dep ⟨κ',ℓ',F',κκ',_,_,ultra,ag,qual⟩ := hist.steps i j k
                Y D σ u U β X A π z W α C B ψ v V γ p κ ℓ F g succ pred ai ak aj hp payload hg
              obtain_dep ⟨Rᵧ,Sᵧ,S,dy,_,_,mY,mD,mU,_,sU,_,_,_,σmap⟩ := owner
              obtain_dep ⟨c',Y',R',C',q,γ',V',t,ic',mY',oq,slice,lower⟩ := raw i p κ ℓ F hp payload
              have ce := tree.diagram.model_function.2 i c' cY ic' ic
              obtain_dep ⟨hy,hr⟩ := smdl_unique_l I (ce ▸ mY') mY
              subst Y' R'
              obtain_dep ⟨a',_,aa'⟩ := slice.injection.1.2.2 a aD
              have a'κ := lower a' ((slice.endpoint.2.2 a').mpr ⟨a,aX,aγ,aa'⟩)
              obtain_dep ⟨q',oq'⟩ := diag.map_l Z ((hist.order o i).mpr ⟨tree.diagram.order.root_l Z empty i hi,hi⟩)
              have a'ξ := hist.squares o i X₀ A₀ π₀ z₀ W₀ α₀ Y D σ u U β q q' root ai oq oq'
                a ξ a' ξ aξ (slice.root a a' aa') (ifix.2 o q' oq' ξ (.inr rfl))
              have below := ((mD.2 ξ κ').mp ((σmap.relation_l I Z tree.omega mY mD.1 a'ξ κκ').mp a'κ)).2.2
              obtain_dep ⟨S',_,_,mU',loc,_,_⟩ := qual
              have eq := (smdl_unique_l I mU'.1 mU.1).2
              subst S'
              obtain_dep ⟨_,hκU,_,_,pre⟩ := (it_local_mem_l I ⟨u,mU⟩).mp loc
              rw [ex_short_m,Formula.satisfies_conj_iff,ex_pre_m,Formula.satisfies_conj_iff,
                Formula.satisfies_conj_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff] at pre
              have oκ := (loc.ordinals_l kp sU.source.transitive ⟨u,mU⟩).1
              obtain ⟨Kᵤ,aU⟩ := sU.source.rebase_l hκU (oκ.transitive ω pre.1.2.2.1)
                (sc_ordinal_small_l Z tree.omega sU.source.transitive mU sU.source.theory hκU oκ)
              have rev : Ea_agree_d ω κ' U W := fun n A B hn hd sub => (ag n A B hn hd sub).symm
              obtain ⟨K𝓌,aW⟩ := rev.subset_l.alphabet_l Z aU sW.source oκ
              obtain_dep ⟨_,op,_,_⟩ := sU.read_l Z
              obtain_dep ⟨P,pU,sets⟩ := op Kᵤ aU.finite.mem_l
              have measures := (loc.measures_l Z aU.omega (aU.read_source_l Z) aU.code aU.theory
                (sf_finite_power_l Z aU.omega aU.transitive aU.code aU.theory (aU.finite_l kp) pU sets)).transfer_l rev
              obtain_dep ⟨κ'',_,κκ''⟩ := map.1.1.2.2 κ' aW.cardinal_mem
              have crit := ultra.critical_l Z aW measures aU ag loc pre.1.2.2.2.2.1 mW mV κκ''
              exact fun x hx => crit.fixed x (hx.elim (crit.ordinal.transitive ξ below x) (fun eq => eq.symm ▸ below))
          have ξV := map.1.1.output_mem_of_pairMember (edge ξ (.inr rfl))
          refine ⟨ξV,fun l f hf x hx => ?_⟩
          by_cases eq : l = j
          · exact refl aj ξV (eq ▸ hf) x hx
          · have lk := ((pred.2 l).mp (diag.map_bound_l Z hf)).resolve_left eq
            obtain_dep ⟨h, lh⟩ := diag.map_l Z lk
            exact diag.comp l k j h g f lh hg hf x x x (kfix.2 l h lh x hx) (edge x hx)
        · have jo := Z.1.eq_of_same_members j o (fun x =>
            ⟨fun h => (nonempty ⟨x,h⟩).elim,fun h => (empty x h).elim⟩)
          subst j
          have ξV : M.mem ξ V := (root.unique_l kp hist.function aj).2.2.2.2.1 ▸ ξW₀
          refine ⟨ξV,fun l f hf x hx => ?_⟩
          have eq := (diag.order.forward l o (diag.map_bound_l Z hf)).resolve_right (empty l)
          exact refl aj ξV (eq ▸ hf) x hx
  intro j X A π z W α hj aj
  obtain_dep ⟨s, hs, hsω⟩ := tree.omega.1.2 j hj
  exact all s hsω j hs.predecessor_mem hj X A π z W α aj

end YesMetaZFC.SetTheory.LargeCardinal
