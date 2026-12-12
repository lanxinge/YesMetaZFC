import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistoryCritical

/-! # 单测度迭代的低部子集保持

后继使用超幂代表的测度纤维。极限把任意子集读回共同阶段，利用临界点
以下的恒等性和投影的单射性，读回同一个集合。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

/-- 忘掉测度谓词之后，实际过渡箭头保持并反射背景中的有界公式。 -/
theorem Dj_history_d.delta_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a A N c R b B W d S f : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S)
    {n} {p : Formula 1 n} (dp : p.IsDelta0) (cp : p.FreeClosed) (ρ η : Env M n)
    (image : ∀ t, Rd_entry_d (ρ.bound t) (η.bound t) f) :
    Formula.satisfies ρ p ↔ Formula.satisfies η p := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Kp := ZF.models_kpi_l Z
  obtain_dep ⟨st, P, src⟩ := h.stages i a A N c R si
  obtain_dep ⟨en, T, dst⟩ := h.stages j b B W d S sj
  obtain_dep ⟨_, _, hA⟩ := st.level
  obtain_dep ⟨_, _, hB⟩ := en.level
  have move := (h.elementary_l Z).arrows i j f c A P R d B T S ij si.2.2.1 sj.2.2.1 src.2 dst.2
  exact spred_s1_delta_l I k src.2 dst.2 move (ja_value_trans_l Kp hA) (ja_value_trans_l Kp hB) dp cp ρ η image

/-- 过渡箭头逐点固定源层中有严格临界点以下界的序数子集。 -/
theorem Dj_history_d.fixed_subset_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a A N c R b B W d S f r C : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (ij : It_map_d G i j f)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S)
    (ra : M.mem r a) (hC : M.mem C A) (sub : M.MemberSubset C r) : Rd_entry_d C C f := by
  let k := ZF.modelsKP Z
  have st := (h.stages i a A N c R si).1
  have fn := h.arrow_function_l ij si sj
  obtain_dep ⟨C', _, cc⟩ := fn.2.2 C hC
  let ρ : Env M 2 := ⟨Fin.cases C (fun _ => r), fun _ => r⟩
  let η : Env M 2 := ⟨Fin.cases C' (fun _ => r), fun _ => r⟩
  let p : Formula 1 2 := Formula.subset (.bound 0) (.bound 1)
  have d : p.IsDelta0 := .atom ..
  have cp : p.FreeClosed := by simp -implicitDefEqProofs [p]
  have read := h.delta_l Z ij si sj d cp ρ η
    (Fin.cases cc (fun _ => h.fixed_l Z ij si.1 ra))
  have sub' : M.MemberSubset C' r := (Formula.satisfies_subset_iff ..).mp (read.mp ((Formula.satisfies_subset_iff ..).mpr sub))
  have same x (xr : M.mem x r) : M.mem x C ↔ M.mem x C' :=
    h.mem_iff_l ij (h.fixed_l Z ij si.1 (st.ordinal.transitive r ra x xr)) cc
  have eq := k.1.eq_of_same_members C C' fun x =>
    ⟨fun hx => (same x (sub x hx)).mp hx, fun hx => (same x (sub' x hx)).mpr hx⟩
  exact eq.symm ▸ cc

private theorem Dj_history_d.critical_subset_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a b : M.Domain} (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V)
    (le : i = j ∨ M.mem i j) (ia : Rd_entry_d i a K) (jb : Rd_entry_d j b K) : M.MemberSubset a b := by
  rcases le with rfl | ij
  · exact (h.index_function.2 i a b ia jb) ▸ fun _ h => h
  · obtain_dep ⟨Y, W, d, S, sj⟩ := h.at_index_l jb
    exact (h.stages j b Y W d S sj).1.ordinal.transitive a (h.index_lt_l Z ij ia jb)

variable (e : Extensional M) in
private set_predicate Dj_subset_row_d / dj_subset_row_m (Q K V j) in M using e :=
  ⟪∀ i a X U c R b Y W d S, (esp_eq(i, j) ∨ i ∈ j) → Dj_at_d(Q, K, V, i, a, X, U, c, R) →
    Dj_at_d(Q, K, V, j, b, Y, W, d, S) → ∀ A, A ⊆ a → (A ∈ X ↔ A ∈ Y)⟫

/-- 任意较长规范前缀与原阶段拥有完全相同的源临界点子集。 -/
theorem Dj_history_d.subsets_l (Z : M.Models ZF)
    {D X U α L Q G K V i j a A N c R b B W d S C : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D X U α L Q G K V) (le : i = j ∨ M.mem i j)
    (si : Dj_at_d Q K V i a A N c R) (sj : Dj_at_d Q K V j b B W d S)
    (sub : M.MemberSubset C a) : M.mem C A ↔ M.mem C B := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let Kp := ZF.models_kpi_l Z
  let φ : UnarySchema 4 := {
    code := closedₛ (.imp (.mem .newest (.bound 4)) (dj_subset_row_m (.bound 1) (.bound 2) (.bound 3) .newest)) }
  let ρ : Env M 4 := ⟨fun t => [Q, K, V, α].get t, fun _ => α⟩
  have read j : φ.denote ρ j ↔ (M.mem j α → Dj_subset_row_d Q K V j) := by
    simp only [φ, schema_eval, Formula.satisfies_imp_iff, Formula.satisfies_mem_iff,
      dj_subset_row_sat_l Z.1]; rfl
  have oα := h.diagram.order.ordinal
  have step j (ih : ∀ t, M.mem t j → φ.denote ρ t) : φ.denote ρ j := by
    apply (read j).mpr
    intro hj i a A N c R b B W d S le si sj C sub
    rcases le with rfl | ij
    · have eq := h.diagram.model_function.2 i c d si.2.2.1 sj.2.2.1
      subst d
      have carrier := (smdl_unique_l I ((smdl0_iff_l k).mp si.2.2.2) ((smdl0_iff_l k).mp sj.2.2.2)).1
      exact carrier ▸ Iff.rfl
    · have old t (ht : M.mem t j) := (read t).mp (ih t ht) (oα.transitive j hj t ht)
      have hi := oα.transitive j hj i ij
      rcases (oα.mem hj).classify Z.1 with zero | ⟨l, _, jl⟩ | lim
      · exact (zero i ij).elim
      · obtain_dep ⟨g, T, E, l₀, F, sl⟩ := h.at_l (oα.transitive j hj l jl.predecessor_mem)
        obtain_dep ⟨e, _, next⟩ := h.successor l j g T E l₀ F b B W d S jl sl sj
        have il := ((jl i).mp ij).elim Or.inr (fun eq => .inl (Z.1.eq_of_same_members i l eq))
        have inc := h.critical_subset_l Z il si.1 sl.1
        exact (old l jl.predecessor_mem i a A N c R g T E l₀ F il si sl C sub).trans
          (next.subsets_l Z (h.stages l g T E l₀ F sl).1 (fun x hx => inc x (sub x hx)))
      · constructor
        · intro hC
          obtain_dep ⟨t, ht, it⟩ := lim.2.2 i ij
          obtain_dep ⟨g, T, E, t₀, F, st⟩ := h.at_l (oα.transitive j hj t ht)
          obtain_dep ⟨f, tj⟩ := h.map_l (oα.transitive j hj t ht) hj (.inr ht)
          have hCt := (old t ht i a A N c R g T E t₀ F (.inr it) si st C sub).mp hC
          exact (h.arrow_function_l tj st sj).output_mem_of_pairMember
            (h.fixed_subset_l Z tj st sj (h.index_lt_l Z it si.1 st.1) hCt sub)
        · intro hC
          obtain_dep ⟨l, q, g, a', u, P, pref, access, _, legs⟩ := h.limit_access_l Z hj lim sj
          obtain_dep ⟨f, fi⟩ := h.map_l hi hj (.inr ij)
          obtain_dep ⟨_, T, src⟩ := h.stages i a A N c R si
          let s : Dj_lim_node_m I q P := ⟨i, c, A, T, R, f,
            (pref.2.2.1.2 i c).mpr ⟨ij, si.2.2.1⟩, (legs i f).mpr ⟨ij, fi⟩, src.2⟩
          obtain_dep ⟨t, e, C', ie, _, _, cc⟩ := access.lift s C hC
          have ⟨ht, tj⟩ := (legs t.index t.map).mp t.map_in
          have ie' := ((pref.map_l k h.diagram.map_domain).mp ie).2.2
          have it := h.diagram.order.forward i t.index (h.diagram.map_bound_l ie')
          obtain_dep ⟨g', E, _, st, stage, _⟩ := h.measured_l ((pref.2.2.1.2 _ _).mp t.code_in).2 t.stage.1
          have inc := h.critical_subset_l Z it si.1 st.1
          have fn := (access.inject t).1
          have hC' := fn.input_mem_of_pairMember cc
          obtain_dep ⟨_, _, hT⟩ := stage.level
          have tr := ja_value_trans_l Kp hT
          have eq : C' = C := k.1.eq_of_same_members C' C fun x => by
            constructor
            · intro hx
              obtain_dep ⟨y, _, xy⟩ := fn.2.2 x (tr C' hC' x hx)
              have hy := ((access.atoms t x C' y C xy cc).1).mp hx
              have yy := h.fixed_l Z tj st.1 (inc y (sub y hy))
              exact (access.inject t).2 x y y xy yy ▸ hy
            · intro hx
              exact ((access.atoms t x C' x C (h.fixed_l Z tj st.1 (inc x (sub x hx))) cc).1).mpr hx
          exact (old t.index ht i a A N c R g' t.carrier E t.code t.rel it si st C sub).mpr (eq ▸ hC')
  exact (read j).mp (ZF.mem_ind_l M Z I φ ρ step j) ((h.index_domain j).mpr ⟨b, sj.1⟩)
    i a A N c R b B W d S le si sj C sub

end YesMetaZFC.SetTheory.InnerModel
