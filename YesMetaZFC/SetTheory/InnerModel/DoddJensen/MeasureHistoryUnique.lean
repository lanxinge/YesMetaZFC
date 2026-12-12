import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasureHistory

/-! # 迭代历史的逐阶段唯一性

以实际可分离的不同条目集合取最早差异。起点由源层确定，后继由规范超幂
和复合律确定，极限由已经相同的严格前缀确定。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

set_predicate Dj_row_eq_d / dj_row_eq_m (i Q G K U Q' G' K' U') in M :=
  ⟪(∀ c, rd_entry0_sat_l(i, c, Q) ↔ rd_entry0_sat_l(i, c, Q')) ∧
    (∀ a, rd_entry0_sat_l(i, a, K) ↔ rd_entry0_sat_l(i, a, K')) ∧
    (∀ V, rd_entry0_sat_l(i, V, U) ↔ rd_entry0_sat_l(i, V, U')) ∧
    (∀ j f, It_map_d(G, j, i, f) ↔ It_map_d(G', j, i, f))⟫

private theorem dj_value_agree_l (k : M.Models KP) {Q Q' i c : M.Domain}
    (q : M.IsSetFunction (kp_pair_l k) Q) (q' : M.IsSetFunction (kp_pair_l k) Q')
    (ic : Rd_entry_d i c Q) (ic' : Rd_entry_d i c Q') :
    ∀ d, Rd_entry_d i d Q ↔ Rd_entry_d i d Q' := by
  intro d
  exact ⟨fun id => (q.2 i c d ic id) ▸ ic', fun id => (q'.2 i c d ic' id) ▸ ic⟩

private theorem dj_map_agree_l (k : M.Models KP) {G G' i j f : M.Domain}
    (g : M.IsSetFunction (kp_pair_l k) G) (g' : M.IsSetFunction (kp_pair_l k) G')
    (ij : It_map_d G i j f) (ij' : It_map_d G' i j f) :
    ∀ u, It_map_d G i j u ↔ It_map_d G' i j u := by
  obtain_dep ⟨p, pp, pf⟩ := ij
  obtain_dep ⟨p', pp', pf'⟩ := ij'
  have agree := dj_value_agree_l k g g' pf (kpair_unique_l M k.1 pp' pp ▸ pf')
  intro u
  exact ⟨fun ⟨q, qp, qu⟩ => ⟨p, pp, (agree u).mp (kpair_unique_l M k.1 qp pp ▸ qu)⟩,
    fun ⟨q, qp, qu⟩ => ⟨p, pp, (agree u).mpr (kpair_unique_l M k.1 qp pp ▸ qu)⟩⟩

private theorem dj_arrows_eq_l (k : M.Models KP) {L L' G G' : M.Domain}
    (l : M.IsSetRelation (kp_pair_l k) L) (l' : M.IsSetRelation (kp_pair_l k) L')
    (g : M.IsSetFunction (kp_pair_l k) G) (g' : M.IsSetFunction (kp_pair_l k) G')
    (d : M.IsDomainOf (kp_pair_l k) L G) (d' : M.IsDomainOf (kp_pair_l k) L' G')
    (same : ∀ i j f, It_map_d G i j f ↔ It_map_d G' i j f) : G = G' := by
  apply g.1.eq_of_pairMember_iff k.1 g'.1
  intro p f
  constructor
  · intro pf
    obtain_dep ⟨i, j, ij⟩ := l p ((d p).mpr ⟨f, pf⟩)
    obtain_dep ⟨q, iq, qf⟩ := (same i j f).mp ⟨p, ij, pf⟩
    exact kpair_unique_l M k.1 iq ij ▸ qf
  · intro pf
    obtain_dep ⟨i, j, ij⟩ := l' p ((d' p).mpr ⟨f, pf⟩)
    obtain_dep ⟨q, iq, qf⟩ := (same i j f).mpr ⟨p, ij, pf⟩
    exact kpair_unique_l M k.1 iq ij ▸ qf

private theorem dj_prefix_rows_l (k : M.Models KP)
    {β L Q G K U l q g a u L' Q' G' K' U' l' q' g' a' u' : M.Domain}
    (p : Dj_prefix_d β L Q G K U l q g a u) (p' : Dj_prefix_d β L' Q' G' K' U' l' q' g' a' u')
    (D : It_rel_diagram_d (kp_pair_l k) β l q g) (D' : It_rel_diagram_d (kp_pair_l k) β l' q' g')
    (dom : M.IsDomainOf (kp_pair_l k) L G) (dom' : M.IsDomainOf (kp_pair_l k) L' G')
    (sameL : ∀ i j, M.mem i β → M.mem j β → (Rd_entry_d i j L ↔ Rd_entry_d i j L'))
    (row : ∀ i, M.mem i β → Dj_row_eq_d i Q G K U Q' G' K' U') : l = l' ∧ q = q' ∧ g = g' ∧ a = a' ∧ u = u' := by
  let I := kp_pair_l k
  have eq (i j) : Rd_entry_d i j l ↔ Rd_entry_d i j l' :=
    (p.2.1 i j).trans ((and_congr_right fun hi => and_congr_right fun hj => sameL i j hi hj).trans (p'.2.1 i j).symm)
  have arrows i j f : It_map_d g i j f ↔ It_map_d g' i j f :=
    (p.map_l k dom).trans ((and_congr_right fun _ => and_congr_right fun hj => (row j hj).2.2.2 i f).trans (p'.map_l k dom').symm)
  have entry {T T' S S'} (h : Dj_restr_d T β S) (h' : Dj_restr_d T' β S')
      (eq : ∀ i, M.mem i β → ∀ x, Rd_entry_d i x T ↔ Rd_entry_d i x T') : S = S' :=
    Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) k.1 h.1 h'.1 fun i x =>
      (h.2 i x).trans ((and_congr_right fun hi => eq i hi x).trans (h'.2 i x).symm)
  exact ⟨Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) k.1 D.order.relation D'.order.relation eq,
    entry p.2.2.1 p'.2.2.1 fun i hi => (row i hi).1,
    dj_arrows_eq_l k D.order.relation D'.order.relation D.map_function D'.map_function D.map_domain D'.map_domain arrows,
    entry p.2.2.2.2.1 p'.2.2.2.2.1 fun i hi => (row i hi).2.1,
    entry p.2.2.2.2.2 p'.2.2.2.2.2 fun i hi => (row i hi).2.2.1⟩

end YesMetaZFC.SetTheory.InnerModel

namespace YesMetaZFC.SetTheory.LargeCardinal.It_rel_diagram_d
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}}

theorem map_bound_l {k : M.Models KP} {α L Q G i j f : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l k) α L Q G) (hf : It_map_d G i j f) : Rd_entry_d i j L := by
  obtain_dep ⟨r, tag, rf⟩ := hf
  exact ⟨r, tag, (h.map_domain r).mpr ⟨f, rf⟩⟩

theorem map_l {k : M.Models KP} {α L Q G i j : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l k) α L Q G) (ij : Rd_entry_d i j L) : ∃ f, It_map_d G i j f := by
  obtain_dep ⟨r, tag, hr⟩ := ij
  obtain_dep ⟨f, rf⟩ := (h.map_domain r).mp hr
  exact ⟨f, r, tag, rf⟩

theorem model_l {k : M.Models KP} {α L Q G i : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l k) α L Q G) (hi : M.mem i α) :
    ∃ c X R, Rd_entry_d i c Q ∧ Smdl_d (kp_pair_l k) c X R := by
  obtain_dep ⟨c, hc⟩ := (h.model_domain i).mp hi
  obtain_dep ⟨X, R, sm⟩ := h.models i c hc
  exact ⟨c, X, R, hc, sm⟩

theorem comp_graph_l {k : M.Models KP} {α L Q G i j l f g r : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l k) α L Q G) (ij : It_map_d G i j f) (jl : It_map_d G j l g) (il : It_map_d G i l r) :
    It_comp_d f g r := by
  have ⟨hi, hj⟩ := h.order.bound i j (h.map_bound_l ij)
  have hl := (h.order.bound j l (h.map_bound_l jl)).2
  obtain_dep ⟨c, X, R, ic, sx⟩ := h.model_l hi
  obtain_dep ⟨d, Y, S, jd, sy⟩ := h.model_l hj
  obtain_dep ⟨e, Z, T, le, sz⟩ := h.model_l hl
  have hf := (h.relation i j f c X R d Y S ij ic jd sx sy).1.1
  have hg := (h.relation j l g d Y S e Z T jl jd le sy sz).1.1
  have hr := (h.relation i l r c X R e Z T il ic le sx sz).1.1
  refine ⟨hr.1.1, fun x z => ⟨?_, fun ⟨y, xy, yz⟩ => h.comp i j l f g r ij jl il x y z xy yz⟩⟩
  intro xz
  obtain_dep ⟨y, hy, xy⟩ := hf.2.2 x (hr.input_mem_of_pairMember xz)
  obtain_dep ⟨z', _, yz⟩ := hg.2.2 y hy
  exact ⟨y, xy, (hr.1.2 x z' z (h.comp i j l f g r ij jl il x y z' xy yz) xz) ▸ yz⟩

end YesMetaZFC.SetTheory.LargeCardinal.It_rel_diagram_d

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}}

theorem Dj_history_d.map_l {k : M.Models KP} {D X U α L Q G K V i j : M.Domain}
    (h : Dj_history_d k D X U α L Q G K V) (hi : M.mem i α) (hj : M.mem j α)
    (ij : i = j ∨ M.mem i j) : ∃ f, It_map_d G i j f :=
  h.diagram.map_l ((dj_linear_order_read_l k h.diagram.order (fun i j hi hj => h.linear i hi j hj)).mpr ⟨hi, hj, ij⟩)

private theorem dj_id_graph_l {k : M.Models KP} {α L Q G i f c X R : M.Domain}
    (h : It_rel_diagram_d (kp_pair_l k) α L Q G) (ii : It_map_d G i i f)
    (ic : Rd_entry_d i c Q) (sm : Smdl_d (kp_pair_l k) c X R) :
    ∀ x y, Rd_entry_d x y f ↔ M.mem x X ∧ x = y := by
  have fn := (h.relation i i f c X R c X R ii ic ic sm sm).1.1
  intro x y
  refine ⟨fun xy => ⟨fn.input_mem_of_pairMember xy, h.identity i f ii x y xy⟩, ?_⟩
  rintro ⟨hx, rfl⟩
  obtain_dep ⟨y, _, xy⟩ := fn.2.2 x hx
  exact (h.identity i f ii x y xy).symm ▸ xy

theorem Dj_history_d.rows_l (Z : M.Models ZF) {D₀ X₀ U₀ α L Q G K U L' Q' G' K' U' : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D₀ X₀ U₀ α L Q G K U)
    (g : Dj_history_d (ZF.modelsKP Z) D₀ X₀ U₀ α L' Q' G' K' U') :
    ∀ j, M.mem j α → Dj_row_eq_d j Q G K U Q' G' K' U' := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have hα := h.diagram.order.ordinal
  have sameL i j : Rd_entry_d i j L ↔ Rd_entry_d i j L' :=
    (dj_linear_order_read_l k h.diagram.order (fun i j hi hj => h.linear i hi j hj)).trans
      (dj_linear_order_read_l k g.diagram.order (fun i j hi hj => g.linear i hi j hj)).symm
  have progress j (hj : M.mem j α) (ih : ∀ i, M.mem i j → Dj_row_eq_d i Q G K U Q' G' K' U') :
      Dj_row_eq_d j Q G K U Q' G' K' U' := by
    obtain_dep ⟨b, Y, V, d, S, st⟩ := h.at_l hj
    obtain_dep ⟨b', Y', V', d', S', st'⟩ := g.at_l hj
    obtain_dep ⟨_, B, mod⟩ := h.stages j b Y V d S st
    obtain_dep ⟨_, B', mod'⟩ := g.stages j b' Y' V' d' S' st'
    obtain ⟨eb, eY, eV, old⟩ : b = b' ∧ Y = Y' ∧ V = V' ∧
        (∀ i f, M.mem i j → (It_map_d G i j f ↔ It_map_d G' i j f)) := by
      rcases (hα.mem hj).classify Z.1 with zero | ⟨i, oi, suc⟩ | lim
      · obtain ⟨hb, hY, hV⟩ := h.root j b Y V d S zero st
        obtain ⟨gb, gY, gV⟩ := g.root j b' Y' V' d' S' zero st'
        exact ⟨hb.trans gb.symm, hY.trans gY.symm, hV.trans gV.symm, fun i _ hi => (zero i hi).elim⟩
      · have hi := hα.transitive j hj i suc.predecessor_mem
        obtain_dep ⟨a, X, W, c, R, prev⟩ := h.at_l hi
        have row := ih i suc.predecessor_mem
        have prev' : Dj_at_d Q' K' U' i a X W c R :=
          ⟨(row.2.1 a).mp prev.1, (row.2.2.1 W).mp prev.2.1, (row.1 c).mp prev.2.2.1, prev.2.2.2⟩
        obtain_dep ⟨f, ij, sf⟩ := h.successor i j a X W c R b Y V d S suc prev st
        obtain_dep ⟨f', ij', sf'⟩ := g.successor i j a X W c R b' Y' V' d' S' suc prev' st'
        obtain ⟨eb, eY, eV, ef⟩ := sf.unique_l Z sf'
        subst f'
        refine ⟨eb, eY, eV, fun x v hx => ?_⟩
        have hxα := hα.transitive j hj x hx
        have xi : Rd_entry_d x i L := (dj_linear_order_read_l k h.diagram.order (fun i j hi hj => h.linear i hi j hj)).mpr
          ⟨hxα, hi, ((suc x).mp hx).elim Or.inr (fun e => Or.inl (Z.1.eq_of_same_members x i e))⟩
        obtain_dep ⟨u, xu⟩ := h.diagram.map_l xi
        have xu' := (row.2.2.2 x u).mp xu
        have xj := h.diagram.order.trans x i j xi (h.diagram.map_bound_l ij)
        obtain_dep ⟨t, xt⟩ := h.diagram.map_l xj
        obtain_dep ⟨t', xt'⟩ := g.diagram.map_l ((sameL x j).mp xj)
        have eq := (h.diagram.comp_graph_l xu ij xt).unique_l Z.1 (g.diagram.comp_graph_l xu' ij' xt')
        exact dj_map_agree_l k h.diagram.map_function g.diagram.map_function xt (eq.symm ▸ xt') v
      · obtain_dep ⟨l, q, gr, a, u, P, pref, succ, legs⟩ := h.limit j b Y V d S lim st
        obtain_dep ⟨l', q', gr', a', u', P', pref', succ', legs'⟩ := g.limit j b' Y' V' d' S' lim st'
        have sub : M.MemberSubset j α := fun i hi => hα.transitive j hj i hi
        have ⟨dh, _⟩ := pref.rel_diagram_l k h.diagram (fun i j hi hj => h.linear i hi j hj) lim.1 sub
        have ⟨dg, _⟩ := pref'.rel_diagram_l k g.diagram (fun i j hi hj => g.linear i hi j hj) lim.1 sub
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := dj_prefix_rows_l k pref pref' dh dg h.diagram.map_domain g.diagram.map_domain
          (fun i j _ _ => sameL i j) ih
        obtain ⟨eb, eY, eV, eP⟩ := succ.unique_l Z succ'
        subst P'
        exact ⟨eb, eY, eV, fun i f hi => ((legs i f).trans (and_iff_right hi)).symm.trans
          ((legs' i f).trans (and_iff_right hi))⟩
    subst b' Y' V'
    obtain ⟨ed, _, eS⟩ := mod.unique_l Z.1 mod'
    subst d' S'
    refine ⟨dj_value_agree_l k h.diagram.model_function g.diagram.model_function st.2.2.1 st'.2.2.1,
      dj_value_agree_l k h.index_function g.index_function st.1 st'.1,
      dj_value_agree_l k h.measure_function g.measure_function st.2.1 st'.2.1, ?_⟩
    intro i f
    have stage := (smdl0_iff_l k).mp st.2.2.2
    have stage' := (smdl0_iff_l k).mp st'.2.2.2
    have reflex := h.diagram.order.refl j hj
    obtain_dep ⟨u, uu⟩ := h.diagram.map_l reflex
    obtain_dep ⟨v, vv⟩ := g.diagram.map_l ((sameL j j).mp reflex)
    have idu := dj_id_graph_l h.diagram uu st.2.2.1 stage
    have idv := dj_id_graph_l g.diagram vv st'.2.2.1 stage'
    have ur := (h.diagram.relation j j u d Y S d Y S uu st.2.2.1 st.2.2.1 stage stage).1.1.1.1
    have vr := (g.diagram.relation j j v d Y S d Y S vv st'.2.2.1 st'.2.2.1 stage' stage').1.1.1.1
    have eu := ur.eq_of_pairMember_iff Z.1 vr fun x y => (idu x y).trans (idv x y).symm
    have diagonal := dj_map_agree_l k h.diagram.map_function g.diagram.map_function uu (eu.symm ▸ vv)
    constructor
    · intro hif
      rcases h.diagram.order.forward i j (h.diagram.map_bound_l hif) with rfl | hi
      · exact (diagonal f).mp hif
      · exact (old i f hi).mp hif
    · intro gif
      rcases g.diagram.order.forward i j (g.diagram.map_bound_l gif) with rfl | hi
      · exact (diagonal f).mpr gif
      · exact (old i f hi).mpr gif
  let ρ : Env M 8 := ⟨fun i => [Q,G,K,U,Q',G',K',U'].get i, fun _ => α⟩
  let φ : UnarySchema 8 := {
    code := closedₛ (dj_row_eq_m .newest (.bound 1) (.bound 2) (.bound 3) (.bound 4)
      (.bound 5) (.bound 6) (.bound 7) (.bound 8)) }
  have read j : φ.denote ρ j ↔ Dj_row_eq_d j Q G K U Q' G' K' U' := by
    simp only [φ, schema_eval, dj_row_eq_sat_l Z.1]; rfl
  obtain_dep ⟨Bad, spec⟩ := ZF.separation_exists_d Z φ.neg ρ α
  have bad j : M.mem j Bad ↔ M.mem j α ∧ ¬ Dj_row_eq_d j Q G K U Q' G' K' U' := by
    rw [spec, UnarySchema.denote_neg, read]
  intro j hj
  apply Classical.byContradiction
  intro n
  obtain_dep ⟨i, hi, least⟩ := KP.mem_minimal_exists_d k ⟨j, (bad j).mpr ⟨hj, n⟩⟩
  have ⟨hiα, ni⟩ := (bad i).mp hi
  exact ni (progress i hiα fun l li => Classical.byContradiction fun e =>
    least l ((bad l).mpr ⟨hα.transitive i hiα l li, e⟩) li)

/-- 同长度的规范历史有相同的五张表。 -/
theorem Dj_history_d.unique_l (Z : M.Models ZF) {D₀ X₀ U₀ α L Q G K U L' Q' G' K' U' : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D₀ X₀ U₀ α L Q G K U)
    (g : Dj_history_d (ZF.modelsKP Z) D₀ X₀ U₀ α L' Q' G' K' U') :
    L = L' ∧ Q = Q' ∧ G = G' ∧ K = K' ∧ U = U' := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have row := h.rows_l Z g
  have sameL i j : Rd_entry_d i j L ↔ Rd_entry_d i j L' :=
    (dj_linear_order_read_l k h.diagram.order (fun i j hi hj => h.linear i hi j hj)).trans
      (dj_linear_order_read_l k g.diagram.order (fun i j hi hj => g.linear i hi j hj)).symm
  have table {F F' : M.Domain} (f : M.IsSetFunction I F) (f' : M.IsSetFunction I F')
      (d : M.IsDomainOf I α F) (d' : M.IsDomainOf I α F')
      (e : ∀ i, M.mem i α → ∀ x, Rd_entry_d i x F ↔ Rd_entry_d i x F') : F = F' := by
    apply f.1.eq_of_pairMember_iff Z.1 f'.1
    exact fun i x => ⟨fun ix => (e i ((d i).mpr ⟨x, ix⟩) x).mp ix,
      fun ix => (e i ((d' i).mpr ⟨x, ix⟩) x).mpr ix⟩
  have sameG i j f : It_map_d G i j f ↔ It_map_d G' i j f := by
    constructor
    · intro ij
      exact ((row j (h.diagram.order.bound i j (h.diagram.map_bound_l ij)).2).2.2.2 i f).mp ij
    · intro ij
      exact ((row j (g.diagram.order.bound i j (g.diagram.map_bound_l ij)).2).2.2.2 i f).mpr ij
  exact ⟨Structure.IsSetRelation.eq_of_pairMember_iff (𝕀 := I) Z.1 h.diagram.order.relation g.diagram.order.relation sameL,
    table h.diagram.model_function g.diagram.model_function h.diagram.model_domain g.diagram.model_domain fun i hi => (row i hi).1,
    dj_arrows_eq_l k h.diagram.order.relation g.diagram.order.relation h.diagram.map_function g.diagram.map_function
      h.diagram.map_domain g.diagram.map_domain sameG,
    table h.index_function g.index_function h.index_domain g.index_domain fun i hi => (row i hi).2.1,
    table h.measure_function g.measure_function h.measure_domain g.measure_domain fun i hi => (row i hi).2.2.1⟩

/-- 任意较长历史在较短长度上精确读回规范历史。 -/
theorem Dj_history_d.compare_prefix_l (Z : M.Models ZF)
    {D₀ X₀ U₀ α β L Q G K U l q r a u : M.Domain}
    (h : Dj_history_d (ZF.modelsKP Z) D₀ X₀ U₀ α L Q G K U)
    (g : Dj_history_d (ZF.modelsKP Z) D₀ X₀ U₀ β l q r a u)
    (sub : M.MemberSubset β α) : Dj_prefix_d β L Q G K U l q r a u := by
  obtain_dep ⟨l', q', r', a', u', p⟩ := dj_prefix_exists_l Z β L Q G K U
  have g' := h.prefix_l g.diagram.order.ordinal sub p
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := g'.unique_l Z g
  exact p

end YesMetaZFC.SetTheory.InnerModel
