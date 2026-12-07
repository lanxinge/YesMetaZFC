import YesMetaZFC.Model.SetTheory.LevyReflection.Step
import YesMetaZFC.SetTheory.Card.FiniteParameters
import YesMetaZFC.SetTheory.Choice

/-! # 依赖整个前缀的超限选择

原语义下的前缀是集合图。在第 i 步，把先前各见证层的并记作 B；所有此前的候选序列
都在 P(α×B) 中。对这个实际集合统一关闭见证后，才在所得层列的并上应用对象选择。
-/
namespace YesMetaZFC.SetTheory
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Tc_prefix_bound_d / tc_prefix_bound_m (α P s X) in M using I :=
  ⟪∃ R B C E,
    (∀ x, x ∈ R ↔ ∃ j, Formula.satisfies_orderedPairMem_iff(j,x,s)) ∧
    (∀ x, x ∈ B ↔ ∃ a ∈ R, x ∈ a) ∧
    Formula.satisfies_isCartesianProduct_iff(C,α,B) ∧ Formula.satisfies_isPowerSet_iff(E,C) ∧
    (∀ x, x ∈ X ↔ x ∈ E ∨ x ∈ P)⟫

variable (Z : M.Models ZF)

include Z in
private theorem tc_prefix_bound_exists_l {α P s : M.Domain} (hs : M.IsTransfiniteSequence I s) :
    ∃ X, Tc_prefix_bound_d I α P s X := by
  obtain_dep ⟨i,hi⟩ := hs
  obtain_dep ⟨R,hR⟩ := ZF.exists_range_of_setFunction Z I hi.2.1 hi.2.2
  obtain_dep ⟨B,hB⟩ := KP.exists_union (ZF.modelsKP Z) R
  obtain_dep ⟨C,hC⟩ := ZF.exists_cartesianProduct Z I α B
  obtain_dep ⟨E,hE⟩ := ZF.exists_powerSet Z C
  obtain_dep ⟨X,hX⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) E P
  exact_pack ⟨X,R,B,C,E,hR,hB,hC,hE,hX⟩

include Z in
private theorem tc_prefix_bound_unique_l {α P s X Y : M.Domain}
    (h : Tc_prefix_bound_d I α P s X) (g : Tc_prefix_bound_d I α P s Y) : X = Y := by
  obtain_dep ⟨R,B,C,E,hr,hb,hc,he,hx⟩ := h
  obtain_dep ⟨R',B',C',E',gr,gb,gc,ge,gy⟩ := g
  have r := Z.1.eq_of_same_members R R' fun x => (hr x).trans (gr x).symm
  subst R'
  have b := Z.1.eq_of_same_members B B' fun x => (hb x).trans (gb x).symm
  subst B'
  have c := Z.1.eq_of_same_members C C' fun x => (hc x).trans (gc x).symm
  subst C'
  have e := Z.1.eq_of_same_members E E' fun x => (he x).trans (ge x).symm
  subst E'
  exact Z.1.eq_of_same_members X Y fun x => (hx x).trans (gy x).symm

private noncomputable def tc_layer_s (Φ : Lr_family) : BinarySchema 2 := {
  code := closedₛ .existsE (.conj (tc_prefix_bound_m (𝒞 := 𝒞) (.bound 3) (.bound 4) (.bound 2) .newest)
    (lr_next_m (𝒞 := 𝒞) Φ .newest (.bound 1))) }

private theorem tc_layer_denote_l (hE : Extensional M) (Φ : Lr_family) (ρ : Env M 2) (s Y : M.Domain) :
    (tc_layer_s (𝒞 := 𝒞) Φ).denote ρ s Y ↔ ∃ X, Tc_prefix_bound_d I (ρ.bound 0) (ρ.bound 1) s X ∧ Lr_next_d I Φ X Y := by
  simp only [tc_layer_s,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
    tc_prefix_bound_sat_l I,lr_next_sat_l I hE]
  rfl

include Z in
/-- 在 ZF 中预先构造实际的逐阶段见证层。对任意此前从这些层取值的序列，
    在对应层内寻找后继只需验证原公式确有见证。 -/
theorem ZF.transfinite_choice_layers_l {n} {ω α a : M.Domain} (hw : M.IsOmega ω) (ha : M.IsOrdinal α)
    (φ : BinarySchema n) (ρ : Env M n) :
    ∃ Q, M.IsSequenceOfLength I Q α ∧ ∀ i Y, M.PairMember I i Y Q → M.mem a Y ∧
      ∀ f, M.IsSequenceOfLength I f i →
        (∀ j x, M.PairMember I j x f → ∃ V, M.PairMember I j V Q ∧ M.mem x V) →
        (∃ y, φ.denote ρ f y) → ∃ y, M.mem y Y ∧ φ.denote ρ f y := by
  let u : Fin (n+1) → M.Domain := Fin.cases a ρ.bound
  obtain_dep ⟨P,_,p⟩ := ZF.finite_params_l I Z hw u
  have aP : M.mem a P := (p a).mpr ⟨0,rfl⟩
  have parP i : M.mem (ρ.bound i) P := (p _).mpr ⟨i.succ,rfl⟩
  let ψ : UnarySchema (n+1) := ⟨φ.code⟩
  let Φ : Lr_family := [⟨n+1,ψ⟩]
  let η : Env M 2 := ⟨Fin.cases α (fun _ => P),fun _ => P⟩
  have read s Y : (tc_layer_s (𝒞 := 𝒞) Φ).denote η s Y ↔
      ∃ X, Tc_prefix_bound_d I α P s X ∧ Lr_next_d I Φ X Y := tc_layer_denote_l I Z.1 Φ η s Y
  have op : M.IsClassFunctionOnTransfiniteSequences I ((tc_layer_s (𝒞 := 𝒞) Φ).denote η) := by
    intro s hs
    obtain_dep ⟨X,hX⟩ := tc_prefix_bound_exists_l I Z hs
    obtain_dep ⟨Y,hY⟩ := ZF.lr_next_exists_l I Z hw Φ X
    refine ⟨Y,(read s Y).mpr ⟨X,hX,hY⟩,fun V hV => ?_⟩
    obtain_dep ⟨X',hX',hv⟩ := (read s V).mp hV
    have ex := tc_prefix_bound_unique_l I Z hX' hX
    exact Lr_next_d.unique_l I Z (ex ▸ hv) hY
  obtain_dep ⟨Q,hQ⟩ := ZF.recursiveSequence_exists Z I η (tc_layer_s Φ) op ha
  refine ⟨Q,hQ.1,fun i Y iY => ?_⟩
  have hi := (hQ.1.2.2 i).mpr ⟨Y,iY⟩
  obtain_dep ⟨s,hs,step⟩ := hQ.2 i hi Y iY
  obtain_dep ⟨X,hX,hY⟩ := (read s Y).mp step
  obtain_dep ⟨R,B,C,E,hr,hb,hc,he,hx⟩ := hX
  obtain_dep ⟨⟨β,rank⟩,xY,closed⟩ := hY.cover_l I Z
  have aX : M.mem a X := (hx a).mpr (.inr aP)
  refine ⟨v_transitive_l I rank X xY a aX,fun f fi owned total => ?_⟩
  have fC : M.MemberSubset f C := by
    intro r rf
    obtain_dep ⟨j,x,jx⟩ := fi.2.1.1 r rf
    have jf : M.PairMember I j x f := ⟨r,jx,rf⟩
    have ji := (fi.2.2 j).mpr ⟨x,jf⟩
    obtain_dep ⟨V,jV,xV⟩ := owned j x jf
    have jVs := (hs.2 j V).mpr ⟨ji,jV⟩
    exact (hc r).mpr ⟨j,ha.transitive i hi j ji,x,(hb x).mpr ⟨V,(hr V).mpr ⟨j,jVs⟩,xV⟩,jx⟩
  have fX : M.mem f X := (hx f).mpr (.inl ((he f).mpr fC))
  have params : ∀ j, M.mem ((ρ.push f).bound j) X := Fin.cases fX (fun j => (hx _).mpr (.inr (parP j)))
  exact closed ⟨n+1,ψ⟩ (by simp [Φ]) (ρ.push f) params total

section Selection
variable (I : 𝒞.Interpretation M) (hE : Extensional M) {n : Nat} (φ : BinarySchema n)

set_predicate Tc_candidate_d / tc_candidate_m (e:assign[n] X s A) in M using φ :=
  ⟪∀ y, y ∈ A ↔ y ∈ X ∧ binary_pred_sat_l(e,s,y)⟫

set_predicate Tc_pick_d / tc_pick_m (e:assign[n] α Q K a s y) in M using I, hE, φ :=
  ⟪(∃ i ∈ α, Formula.satisfies_isSequenceOfLength_iff(s,i) ∧ ∃ Y A,
      Formula.satisfies_orderedPairMem_iff(i,Y,Q) ∧ Tc_candidate_d(e,Y,s,A) ∧
      ((y ∈ A ∧ Formula.satisfies_orderedPairMem_iff(A,y,K)) ∨
        ((∀ x, x ∉ A) ∧ Formula.satisfies_extensionalEq_iff_eq(y,a)))) ∨
    (¬ (∃ i ∈ α, Formula.satisfies_isSequenceOfLength_iff(s,i))) ∧ Formula.satisfies_extensionalEq_iff_eq(y,a)⟫

set_predicate Tc_row_ok_d / tc_row_ok_m (e:assign[n] F i) in M using I,φ :=
  ⟪∀ y, Formula.satisfies_orderedPairMem_iff(i,y,F) →
    ∃ s, Formula.satisfies_isRestriction_iff(s,F,i) ∧ binary_pred_sat_l(e,s,y)⟫

end Selection

/-- 允许一步关系依赖整个旧序列，并且有多个可行后继。选择在对象模型中的一个集合上完成。
    只要求对已经服从该关系的初段确有延拓。 -/
theorem ZFC.transfinite_dependent_choice_l (CM : M.Models ZFC) {n} {ω α : M.Domain}
    (hw : M.IsOmega ω) (ha : M.IsOrdinal α) (φ : BinarySchema n) (ρ : Env M n)
    (step : ∀ i s, M.mem i α → M.IsRecursiveSequence I (φ.denote ρ) s i → ∃ y, φ.denote ρ s y) :
    ∃ F, M.IsRecursiveSequence I (φ.denote ρ) F α := by
  classical
  let Z := ZFC.models_zf_l CM
  obtain_dep ⟨a,_ha⟩ := KP.exists_empty (ZF.modelsKP Z)
  obtain_dep ⟨Q,hQ,budget⟩ := ZF.transfinite_choice_layers_l I Z (a := a) hw ha φ ρ
  obtain_dep ⟨R,hR⟩ := ZF.exists_range_of_setFunction Z I hQ.2.1 hQ.2.2
  obtain_dep ⟨U,hU⟩ := KP.exists_union (ZF.modelsKP Z) R
  obtain_dep ⟨K,select⟩ := ZFC.selector_l CM I U
  let η : Env M (n+4) := (((ρ.push a).push K).push Q).push α
  let e : Fin n → Term (n+6) := fun i => .bound ⟨i.val+6,by omega⟩
  let ψ : BinarySchema (n+4) := {
    code := closedₛ[tc_pick_m_freeClosed φ e _ _ _ _ _ _ (fun _ => rfl) rfl rfl rfl rfl rfl rfl] tc_pick_m (𝒞 := 𝒞) φ e (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest }
  have read s y : ψ.denote η s y ↔ Tc_pick_d I φ ρ α Q K a s y := by
    have env : (⟨fun i => (e i).eval ((η.push s).push y),((η.push s).push y).free⟩ : Env M n) = ρ := rfl
    simp only [schema_read, ψ]
    exact (tc_pick_sat_l I Z.1 φ ((η.push s).push y) e (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest).trans
      (by change Tc_pick_d I φ _ α Q K a s y ↔ _; rw [env])
  have chosen s Y : ∃ A, Tc_candidate_d (M := M) φ ρ Y s A := by
    let χ : UnarySchema (n+1) := ⟨φ.code⟩
    obtain_dep ⟨A,hA⟩ := ZF.separation_exists_d Z χ (ρ.push s) Y
    exact ⟨A,hA⟩
  have length_eq {s i j} (si : M.IsSequenceOfLength I s i) (sj : M.IsSequenceOfLength I s j) : i = j :=
    Z.1.eq_of_same_members i j (fun x => (si.2.2 x).trans (sj.2.2 x).symm)
  have candidate_eq {Y s A B} (hA : Tc_candidate_d (M := M) φ ρ Y s A) (hB : Tc_candidate_d (M := M) φ ρ Y s B) : A = B :=
    Z.1.eq_of_same_members A B (fun x => (hA x).trans (hB x).symm)
  have op : M.IsClassFunctionOnTransfiniteSequences I (ψ.denote η) := by
    intro s _
    by_cases hs : ∃ i, M.mem i α ∧ M.IsSequenceOfLength I s i
    · obtain_dep ⟨i,hi,si⟩ := hs
      obtain_dep ⟨Y,iY⟩ := (hQ.2.2 i).mp hi
      obtain_dep ⟨A,hA⟩ := chosen s Y
      have reduce y (hy : ψ.denote η s y) : (M.mem y A ∧ M.PairMember I A y K) ∨ ((∀ x, ¬ M.mem x A) ∧ y = a) := by
        rcases (read s y).mp hy with ⟨j,hj,sj,V,B,jV,hB,pick⟩ | ⟨hn,_⟩
        · have e := length_eq sj si
          subst j
          have e := hQ.2.1.2 i V Y jV iY
          subst V
          exact candidate_eq hB hA ▸ pick
        · exact (hn ⟨i,hi,si⟩).elim
      by_cases nonempty : ∃ x, M.mem x A
      · have sub : M.MemberSubset A U := fun x hx => (hU x).mpr ⟨Y,(hR Y).mpr ⟨i,iY⟩,((hA x).mp hx).1⟩
        obtain_dep ⟨y,hy,pick,unique⟩ := select A sub nonempty
        refine ⟨y,(read s y).mpr (.inl ⟨i,hi,si,Y,A,iY,hA,.inl ⟨hy,pick⟩⟩),fun z hz => ?_⟩
        exact (reduce z hz).elim (fun h => unique z h.1 h.2) (fun h => (h.1 y hy).elim)
      · have empty : ∀ x, ¬ M.mem x A := fun x hx => nonempty ⟨x,hx⟩
        refine ⟨a,(read s a).mpr (.inl ⟨i,hi,si,Y,A,iY,hA,.inr ⟨empty,rfl⟩⟩),fun z hz => ?_⟩
        exact (reduce z hz).elim (fun h => (empty z h.1).elim) And.right
    · refine ⟨a,(read s a).mpr (.inr ⟨hs,rfl⟩),fun y hy => ?_⟩
      exact ((read s y).mp hy).elim (fun ⟨i,hi,si,_⟩ => (hs ⟨i,hi,si⟩).elim) And.right
  obtain_dep ⟨F,hF⟩ := ZF.recursiveSequence_exists Z I η ψ op ha
  have rows i y (iy : M.PairMember I i y F) : ∃ s Y A, M.IsRestrictionOf I s F i ∧
      M.PairMember I i Y Q ∧ Tc_candidate_d (M := M) φ ρ Y s A ∧
      ((M.mem y A ∧ M.PairMember I A y K) ∨ ((∀ x, ¬ M.mem x A) ∧ y = a)) := by
    have hi := (hF.1.2.2 i).mpr ⟨y,iy⟩
    obtain_dep ⟨s,rs,sy⟩ := hF.2 i hi y iy
    have si := hF.1.restriction hi rs
    rcases (read s y).mp sy with ⟨j,hj,sj,Y,A,jY,hA,pick⟩ | ⟨hn,_⟩
    · have e := length_eq sj si
      subst j
      exact_pack ⟨s,Y,A,rs,jY,hA,pick⟩
    · exact (hn ⟨i,hi,si⟩).elim
  have owned i y (iy : M.PairMember I i y F) : ∃ Y, M.PairMember I i Y Q ∧ M.mem y Y := by
    obtain_dep ⟨_,Y,A,_,iY,hA,pick⟩ := rows i y iy
    exact ⟨Y,iY,pick.elim (fun h => ((hA y).mp h.1).1) (fun h => h.2.symm ▸ (budget i Y iY).1)⟩
  refine ⟨F,hF.1,?_⟩
  have good : ∀ i, M.mem i α → Tc_row_ok_d I φ ρ F i := by
    let g : Fin n → Term (n+2) := fun j => .bound ⟨j.val+2,by omega⟩
    let χ : UnarySchema (n+1) := {
      code := closedₛ[tc_row_ok_m_freeClosed φ g _ _ (fun _ => rfl) rfl rfl] .neg (tc_row_ok_m (𝒞 := 𝒞) φ g (.bound 1) .newest) }
    obtain_dep ⟨C,hC⟩ := ZF.separation_exists_d Z χ (ρ.push F) α
    have sat i : χ.denote (ρ.push F) i ↔ ¬ Tc_row_ok_d I φ ρ F i := by
      simp only [schema_read, χ, Formula.satisfies_neg_iff]
      exact not_congr (tc_row_ok_sat_l I φ ((ρ.push F).push i) g (.bound 1) .newest)
    have bad i : M.mem i C ↔ M.mem i α ∧ ¬ Tc_row_ok_d I φ ρ F i := (hC i).trans (and_congr_right fun _ => sat i)
    intro j hj
    apply Classical.byContradiction
    intro bj
    obtain_dep ⟨i,iC,least⟩ := ha.wellOrder.least C (fun i hi => ((bad i).mp hi).1) ⟨j,(bad j).mpr ⟨hj,bj⟩⟩
    obtain_dep ⟨hi,bi⟩ := (bad i).mp iC
    have ih j (ji : M.mem j i) : Tc_row_ok_d I φ ρ F j := by
      apply Classical.byContradiction
      intro b
      rcases least j ((bad j).mpr ⟨ha.transitive i hi j ji,b⟩) with e | ij
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) j ((e j).mp ji)
      · exact KP.mem_irrefl_d (ZF.modelsKP Z) i ((ha.mem hi).transitive j ji i ij)
    apply bi
    intro y iy
    obtain_dep ⟨s,Y,A,rs,iY,hA,pick⟩ := rows i y iy
    have si := hF.1.restriction hi rs
    have previous : M.ObeysRecursion I (φ.denote ρ) s i := by
      intro j ji x jx
      obtain_dep ⟨f,rf,fx⟩ := ih j ji x ((rs.2 j x).mp jx).2
      exact ⟨f,rs.trans rf (si.1.transitive j ji),fx⟩
    obtain_dep ⟨z,zY,zs⟩ := (budget i Y iY).2 s si
      (fun j x jx => owned j x ((rs.2 j x).mp jx).2) (step i s hi ⟨si,previous⟩)
    refine ⟨s,rs,?_⟩
    exact pick.elim (fun h => ((hA y).mp h.1).2) (fun h => (h.1 z ((hA z).mpr ⟨zY,zs⟩)).elim)
  exact good

end YesMetaZFC.SetTheory
