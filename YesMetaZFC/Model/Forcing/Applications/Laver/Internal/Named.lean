import YesMetaZFC.Model.Forcing.Applications.Laver.Internal.Levels
import YesMetaZFC.Model.SetTheory.Multiverse.IndexedTests

/-! # 可定义预测器对逐点后继封闭

在同一组参数下定义常零表以及已有表的逐点后继。被量化的旧表可能来自
整个模型，因此还要从图关系中恢复它的定义域和值域。
-/
namespace YesMetaZFC.Model.Forcing.Internal.Laver
open SetTheory SetTheory.Definitional.Project Multiverse FirstOrderSemantics
universe u
local_alias "s" => SetSort.set
attribute [local implicit_reducible] SetTheory.signature
variable {M : Structure.{u}} {Δ : Logic.FirstOrder.SortContext ℒ}
variable (I : kpair_convention_l.Interpretation M)

set_predicate Lp_inc_d / lp_inc_m (h g) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(g) ∧
    (∀ t y, Formula.satisfies_orderedPairMem_iff(t,y,g) →
      ∃ z, Formula.satisfies_orderedPairMem_iff(t,z,h) ∧ Formula.satisfies_isSuccessor_iff(z,y)) ∧
    (∀ t z, Formula.satisfies_orderedPairMem_iff(t,z,h) →
      ∃ y, Formula.satisfies_orderedPairMem_iff(t,y,g) ∧ Formula.satisfies_isSuccessor_iff(z,y))⟫

set_predicate Lp_zero_d / lp_zero_m (g) in M using I :=
  ⟪∀ t y, Formula.satisfies_orderedPairMem_iff(t,y,g) → ∀ u, u ∉ y⟫

variable {I} {ω F X g h : M.Domain}

private noncomputable def zero_m : {f : Formula 1 3 // f.FreeClosed} :=
  ⟨lp_zero_m .newest,by closedₛ⟩

private noncomputable def inc_m : {f : Formula 1 3 // f.FreeClosed} :=
  ⟨lp_inc_m .newest (.bound 1),by closedₛ⟩

private theorem fn_ext_l (Z : M.Models ZF) (a : M.IsSetFunctionFromTo I g F ω)
    (b : M.IsSetFunctionFromTo I h F ω)
    (same : ∀ t y z, M.PairMember I t y g → M.PairMember I t z h → y = z) : g = h := by
  apply Structure.IsSetRelation.eq_of_pairMember_iff Z.1 a.1.1 b.1.1
  intro t y
  constructor
  · intro p
    obtain ⟨z,_,q⟩ := b.2.2 t (a.input_mem_of_pairMember p)
    exact (same _ _ _ p q).symm ▸ q
  · intro q
    obtain ⟨z,_,p⟩ := a.2.2 t (b.input_mem_of_pairMember q)
    exact same _ _ _ p q ▸ p

private theorem inc_source_l (Z : M.Models ZF) (hw : M.IsOmega ω)
    (fn : M.IsSetFunctionFromTo I h F ω) (inc : Lp_inc_d I h g) :
    M.IsSetFunctionFromTo I g F ω := by
  have total t (ft : M.mem t F) : ∃ y, M.mem y ω ∧ M.PairMember I t y g := by
    obtain ⟨z,hz,e⟩ := fn.2.2 t ft
    obtain ⟨y,d,p⟩ := inc.2.2 t z e
    exact ⟨y,hw.transitive (ZF.modelsKP Z) z hz _ (succ_mem_l p),d⟩
  refine ⟨inc.1,?_,total⟩
  intro t
  constructor
  · intro ft
    obtain ⟨y,_,d⟩ := total t ft
    exact ⟨y,d⟩
  · rintro ⟨y,d⟩
    obtain ⟨_,e,_⟩ := inc.2.1 t y d
    exact fn.input_mem_of_pairMember e

private theorem inc_exists_l (Z : M.Models ZFC) (hw : M.IsOmega ω)
    (fn : M.IsSetFunctionFromTo I g F ω) :
    ∃ h, M.IsSetFunctionFromTo I h F ω ∧ Lp_inc_d I h g := by
  have z := ZFC.models_zf_l Z
  letₛ A := ⟪t, y ∈ (F ∪ ω as W) | ∀ x, ⟨t,x⟩[_] ∈ g → Formula.satisfies_isSuccessor_iff(y,x)⟫ using I with hA, rel
  obtain ⟨h,f,d⟩ := pick_l Z hW rel (by
    intro t ft
    obtain ⟨x,u,e⟩ := fn.2.2 _ ft
    obtain ⟨y,b,w⟩ := hw.1.2 x u
    exact ⟨y,w,fun i a => fn.1.2 _ _ _ e a ▸ b⟩)
  refine ⟨h,f,fn.1,?_,?_⟩
  · intro t x e
    obtain ⟨y,_,c⟩ := f.2.2 t (fn.input_mem_of_pairMember e)
    exact ⟨y,c,d _ _ c _ e⟩
  · intro t y c
    obtain ⟨x,_,e⟩ := fn.2.2 t (f.input_mem_of_pairMember c)
    exact ⟨x,e,d _ _ c _ e⟩

private theorem inc_step_l (d : Lp_inc_d I h g)
    (fn : M.IsSetFunctionFromTo I h F ω) {t y z} (p : M.PairMember I t y g)
    (q : M.PairMember I t z h) : M.SuccessorOf z y := by
  obtain ⟨u,b,v⟩ := d.2.1 _ _ p
  exact fn.1.2 _ _ _ b q ▸ v

theoremₛ named_zero_l (Z : M.Models ZFC) (hw : M.IsOmega ω)
    (η : Logic.FirstOrder.Env (model_l M) [] Δ) (space : M.IsFunctionSpace I X F ω) :
    ∃ g, Named_l η X g ∧ Lp_zero_d I g := by
  have z := ZFC.models_zf_l Z
  obtain ⟨o,zero,ho⟩ := hw.1.1
  letₛ A := ⟪t,y ∈ (F ∪ ω as W) | ∀ u, u ∉ y⟫ using I with hA, rel
  obtain ⟨g,fn,d⟩ := pick_l Z hW rel (fun _ _ => ⟨o,ho,zero⟩)
  let φ : Logic.FirstOrder.Formula ℒ [s] Δ :=
    Tests.bind_m zero_m (.bvar .here) (.bvar .here) (.bvar .here)
  have read (h : M.Domain) : φ.satisfies (η.pushBound h) ↔ Lp_zero_d I h := by
    unfold φ
    rw [Tests.bind_l z.1]
    exact lp_zero_sat_l I _ .newest
  refine ⟨g,?_,d⟩
  exact ⟨(space _).mpr fn,φ,(read g).mpr d,fun h p test =>
    fn_ext_l z ((space _).mp p) fn (fun t i j u v => z.1.eq_of_same_members i j
      (fun a => iff_of_false ((read h).mp test t i u a) (d t j v a)))⟩

theoremₛ Named_l.successor_l (Z : M.Models ZFC) (hw : M.IsOmega ω)
    {η : Logic.FirstOrder.Env (model_l M) [] Δ}
    (space : M.IsFunctionSpace I X F ω) (a : Named_l η X g) :
    ∃ h, Named_l η X h ∧ Lp_inc_d I h g := by
  have z := ZFC.models_zf_l Z
  obtain ⟨gx,φ,val,uniq⟩ := a
  obtain ⟨h,fn,step⟩ := inc_exists_l Z hw ((space _).mp gx)
  let ρ : Logic.FirstOrder.VariableRenaming [s] [s,s] :=
    fun i => match i with | .here => .here
  let ψ : Logic.FirstOrder.Formula ℒ [s] Δ := .existsE s
    (.conj (φ.rename (.bound ρ)) (Tests.bind_m inc_m (.bvar (.there .here)) (.bvar .here) (.bvar .here)))
  have read (u : M.Domain) : ψ.satisfies (η.pushBound u) ↔
      ∃ p, φ.satisfies (η.pushBound p) ∧ Lp_inc_d I u p := by
    apply exists_congr
    intro p
    apply and_congr
    · let ξ := (η.pushBound (sort := s) u).pushBound (sort := s) p
      have e : ξ.pullbackRenaming (.bound ρ) = η.pushBound p := by
        apply Logic.FirstOrder.Env.ext
        · intro _ i
          match i with
          | .here => rfl
        · intro _ i
          rfl
      have same := Logic.FirstOrder.Formula.satisfies_rename ξ (.bound ρ) φ
      rw [e] at same
      exact same
    · rw [Tests.bind_l z.1]
      exact lp_inc_sat_l I z.1 _ .newest (.bound 1)
  refine ⟨h,⟨(space _).mpr fn,ψ,(read h).mpr ⟨g,val,step⟩,?_⟩,step⟩
  intro u ux test
  have fu := (space u).mp ux
  obtain ⟨p,q,r⟩ := (read u).mp test
  have pg := uniq p ((space p).mpr (inc_source_l z hw fu r)) q
  subst p
  refine fn_ext_l z fu fn (fun t i j ti tj => ?_)
  obtain ⟨y,ty,_⟩ := r.2.2 _ _ ti
  exact (inc_step_l r fu ty ti).eq z.1 (inc_step_l step fn ty tj)

end YesMetaZFC.Model.Forcing.Internal.Laver
