import YesMetaZFC.SetTheory.LargeCardinal.Iteration.AttemptMember
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.BranchTail
import YesMetaZFC.SetTheory.OrdinalChoice

/-! # 从公共可数载体实际编号整列模型

已有单射编号在各模型上反向延拓；缺失编号统一返回该模型的最小编号元素。
最小序数统一化及唯一图替代完成整列构造，只用 ZF，不选择各模型的枚举。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private set_predicate Ja_pick_d / ja_pick_m (Q ι p n) in M :=
  ⟪∃ i k c X R x, jf_pair(p, i, k) ∧ esp_entry(i, c, Q) ∧
    jf_pair(c, X, R) ∧ x ∈ X ∧ esp_entry(x, n, ι) ∧
    (∀ y ∈ X, esp_entry(y, k, ι) → esp_eq(n, k))⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem ja_enum_bound_l {ω ν α T Q G Z ι : M.Domain} (ord : M.IsOrdinal ν)
    (h : It_diagram_d (kp_pair_l (ZF.modelsKP hZF)) ω α T Q G) (inj : M.IsSetInjectionFromTo I ι Z ν)
    (cover : ∀ i c X R, Rd_entry_d i c Q → KPair_d M c X R → M.MemberSubset X Z) :
    ∃ E, Ja_enum_d I ν α Q E := by
  obtain_dep ⟨D, hd⟩ := ZF.exists_cartesianProduct hZF I α ν
  let φ : BinarySchema 2 := { code := closedₛ ja_pick_m (.bound 2) (.bound 3) (.bound 1) .newest }
  let ρ : Env M 2 := ⟨Fin.cases Q (fun _ => ι), fun _ => ι⟩
  have sat p n : φ.denote ρ p n ↔ Ja_pick_d Q ι p n := readₛ ja_pick_sat_l hZF.1 ..
  obtain_dep ⟨u, fu, us⟩ := ZF.ordinal_uniformize_l hZF φ ρ (D := D) ord (by
    intro p hp
    obtain_dep ⟨i, hi, k, _, hp⟩ := (hd p).mp hp
    obtain_dep ⟨c, X, R, hc, mx⟩ := h.model_l hZF hi
    by_cases present : ∃ x, M.mem x X ∧ Rd_entry_d x k ι
    · obtain_dep ⟨x, hx, hxk⟩ := present
      exact ⟨k, (sat p k).mpr ⟨i, k, c, X, R, x, hp, hc, mx.1, hx, hxk, fun _ _ _ => rfl⟩⟩
    · obtain_dep ⟨x, hx⟩ := mx.2.1
      obtain_dep ⟨n, _, hxn⟩ := inj.1.2.2 x (cover i c X R hc mx.1 x hx)
      exact ⟨n, (sat p n).mpr ⟨i, k, c, X, R, x, hp, hc, mx.1, hx, hxn,
        fun y hy hyk => (present ⟨y, hy, hyk⟩).elim⟩⟩) (by
    intro p n _ hn
    obtain_dep ⟨_, _, _, _, _, x, _, _, _, _, hxn, _⟩ := (sat p n).mp hn
    exact inj.1.output_mem_of_pairMember hxn)
  let ψ : BinarySchema 2 := { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
    (rd_entry0_m (.bound 1) .newest (.bound 4))) }
  let η : Env M 2 := ⟨Fin.cases u (fun _ => ι), fun _ => ι⟩
  have psat p x : ψ.denote η p x ↔ ∃ n, Rd_entry_d p n u ∧ Rd_entry_d x n ι := by
    simp only [ψ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l hZF.1]; rfl
  obtain_dep ⟨r, fr, rs⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I ψ η (source := D) (target := Z) (by
    intro p hp
    obtain_dep ⟨n, _, hpn⟩ := fu.2.1 p hp
    obtain_dep ⟨_, _, _, _, _, x, _, _, _, _, hxn, _⟩ := (sat p n).mp (us p n hpn)
    exact ⟨x, (psat p x).mpr ⟨n, hpn, hxn⟩⟩) (by
    intro p _ x y hx hy
    obtain_dep ⟨n, hpn, hxn⟩ := (psat p x).mp hx
    obtain_dep ⟨m, hpm, hym⟩ := (psat p y).mp hy
    exact inj.2 x y n hxn ((fn0_function_l (ZF.modelsKP hZF) fu).1.2 p m n hpm hpn ▸ hym))
    (fun p x _ hx => ((psat p x).mp hx).elim fun n hn => inj.1.input_mem_of_pairMember hn.2)
  have coordinates p i k (hp : KPair_d M p i k) (hr : ∃ x, Rd_entry_d p x r) : M.mem i α ∧ M.mem k ν := by
    obtain_dep ⟨x, hx⟩ := hr
    obtain_dep ⟨i', hi, k', hk, hp'⟩ := (hd p).mp (fr.input_mem_of_pairMember hx)
    obtain_dep ⟨ei, ek⟩ := kpair_injective_l M hp' hp
    exact ⟨ei ▸ hi, ek ▸ hk⟩
  have typed p i k c X R x (hp : KPair_d M p i k) (hc : Rd_entry_d i c Q) (mx : KPair_d M c X R)
      (hpx : Rd_entry_d p x r) : M.mem x X := by
    obtain_dep ⟨n, hpn, hxn⟩ := (psat p x).mp ((rs p x).mp hpx).2
    obtain_dep ⟨i', k', c', X', R', y, hp', hc', mx', hy, hyn, _⟩ := (sat p n).mp (us p n hpn)
    obtain_dep ⟨ei, ek⟩ := kpair_injective_l M hp' hp
    subst i' k'
    have ec := h.model_function.2 i c' c hc' hc
    subst c'
    obtain_dep ⟨ex, er⟩ := kpair_injective_l M mx' mx
    exact inj.2 y x n hyn hxn ▸ ex ▸ hy
  have onto p i k c X R x (hp : KPair_d M p i k) (hc : Rd_entry_d i c Q) (mx : KPair_d M c X R)
      (hx : M.mem x X) (hxk : Rd_entry_d x k ι) : Rd_entry_d p x r := by
    have hpD := (hd p).mpr ⟨i, (h.model_domain i).mpr ⟨c, hc⟩, k, inj.1.output_mem_of_pairMember hxk, hp⟩
    obtain_dep ⟨n, _, hpn⟩ := fu.2.1 p hpD
    obtain_dep ⟨i', k', c', X', R', y, hp', hc', mx', _, _, pick⟩ := (sat p n).mp (us p n hpn)
    obtain_dep ⟨ei, ek⟩ := kpair_injective_l M hp' hp
    subst i' k'
    have ec := h.model_function.2 i c' c hc' hc
    subst c'
    obtain_dep ⟨ex, er⟩ := kpair_injective_l M mx' mx
    subst X' R'
    exact (rs p x).mpr ⟨hpD, (psat p x).mpr ⟨n, hpn, (pick x hx hxk).symm ▸ hxk⟩⟩
  have row i c X R (hc : Rd_entry_d i c Q) (mx : Smdl_d I c X R) :
      ∃ e, Fn0_d ν X e ∧ It_project_d r i e ∧ ∀ x, M.mem x X → ∃ n, M.mem n ν ∧ Rd_entry_d n x e := by
    let χ : BinarySchema 2 := { code := closedₛ .existsE (.conj (kpair_m .newest (.bound 3) (.bound 2))
      (rd_entry0_m .newest (.bound 1) (.bound 4))) }
    let δ : Env M 2 := ⟨Fin.cases i (fun _ => r), fun _ => r⟩
    have cs n x : χ.denote δ n x ↔ ∃ p, KPair_d M p i n ∧ Rd_entry_d p x r := by
      simp only [χ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
        kpair_sat_l M hZF.1, rd_entry0_sat_l hZF.1]; rfl
    obtain_dep ⟨e, fe, es⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I χ δ (source := ν) (target := X) (by
      intro n hn
      obtain_dep ⟨p, hp⟩ := (I).total i n
      obtain_dep ⟨x, _, hpx⟩ := fr.2.2 p ((hd p).mpr ⟨i, (h.model_domain i).mpr ⟨c, hc⟩, n, hn, hp⟩)
      exact ⟨x, (cs n x).mpr ⟨p, hp, hpx⟩⟩) (by
      intro n _ x y hx hy
      obtain_dep ⟨p, hp, hpx⟩ := (cs n x).mp hx
      obtain_dep ⟨q, hq, hqy⟩ := (cs n y).mp hy
      exact fr.1.2 p x y hpx (kpair_unique_l M hZF.1 hq hp ▸ hqy))
      (fun n x _ hx => ((cs n x).mp hx).elim fun p hp => typed p i n c X R x hp.1 hc mx.1 hp.2)
    have project : It_project_d r i e := ⟨fe.1.1, fun n x => (es n x).trans
      ⟨fun h => (cs n x).mp h.2, fun ⟨p, hp, hpx⟩ => ⟨(coordinates p i n hp ⟨x, hpx⟩).2, (cs n x).mpr ⟨p, hp, hpx⟩⟩⟩⟩
    refine ⟨e, fn0_of_function_l (ZF.modelsKP hZF) fe, project, fun x hx => ?_⟩
    obtain_dep ⟨n, hn, hxn⟩ := inj.1.2.2 x (cover i c X R hc mx.1 x hx)
    obtain_dep ⟨p, hp⟩ := (I).total i n
    exact ⟨n, hn, (project.2 n x).mpr ⟨p, hp, onto p i n c X R x hp hc mx.1 hx hxn⟩⟩
  obtain_dep ⟨E, ef, ed, es⟩ := it_projects_l hZF (B := α) (r := r) (fun i hi => by
    obtain_dep ⟨c, X, R, hc, mx⟩ := h.model_l hZF hi
    obtain_dep ⟨e, _, ep, _⟩ := row i c X R hc mx
    exact ⟨e, ep⟩)
  refine ⟨E, ef, ed, fun i e c X R he hc hp => ?_⟩
  obtain_dep ⟨X', R', mx⟩ := h.models i c hc
  obtain_dep ⟨ex, er⟩ := kpair_injective_l M mx.1 hp
  subst X' R'
  obtain_dep ⟨f, ff, fp, onto⟩ := row i c X R hc mx
  exact fp.unique_l hZF.1 ((es i e).mp he).2 ▸ ⟨ff, onto⟩

theorem ja_enum_l {ω α T Q G Z ι : M.Domain} (hω : M.IsOmega ω)
    (h : It_diagram_d (kp_pair_l (ZF.modelsKP hZF)) ω α T Q G) (inj : M.IsSetInjectionFromTo I ι Z ω)
    (cover : ∀ i c X R, Rd_entry_d i c Q → KPair_d M c X R → M.MemberSubset X Z) :
    ∃ E, Ja_enum_d I ω α Q E := ja_enum_bound_l hZF (hω.isOrdinal (ZF.modelsKP hZF)) h inj cover

/-! 阶段行与锥腿的复合在模型内部给出 `B × ν` 到极限载体的满射。
代码只有阶段和行内编号；目标值由两张实际函数图唯一决定。
这里不要求目标载体可数、传递或外部良基，也不选择外部代表。 -/
theorem It_cone_d.enumeration_l {ω ν α T Q G B d N W P E : M.Domain}
    (h : It_diagram_d (kp_pair_l (ZF.modelsKP hZF)) ω α T Q G) (inside : M.MemberSubset B α)
    (en : Ja_enum_d I ν α Q E) (cone : It_cone_d (kp_pair_l (ZF.modelsKP hZF)) ω B Q G d N W P) :
    ∃ D f, M.IsCartesianProduct I D B ν ∧ M.IsSetFunctionFromTo I f D N ∧
      M.IsSetSurjectiveOnto I f D N ∧
      ∀ p y, Rd_entry_d p y f ↔ ∃ i n e g x,
        M.mem i B ∧ M.mem n ν ∧ KPair_d M p i n ∧
        Rd_entry_d i e E ∧ Rd_entry_d n x e ∧
        Rd_entry_d i g P ∧ Rd_entry_d x y g := by
  obtain_dep ⟨D, product⟩ := ZF.exists_cartesianProduct hZF I B ν
  let φ : BinarySchema 2 := { code := closedₛ set[4] ⟪∃ i n e g x,
    ⌜kpair_m⌝ₚ(⌜(Term.bound 1 : Term 4)⌝ₛ,i,n) ∧
    ⌜rd_entry0_m⌝ₚ(i,e,⌜(Term.bound 2 : Term 4)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(n,x,e) ∧
    ⌜rd_entry0_m⌝ₚ(i,g,⌜(Term.bound 3 : Term 4)⌝ₛ) ∧
    ⌜rd_entry0_m⌝ₚ(x,⌜(Term.newest : Term 4)⌝ₛ,g)⟫ }
  let ρ : Env M 2 := ⟨Fin.cases E (fun _ => P), fun _ => P⟩
  have sat p y : φ.denote ρ p y ↔ ∃ i n e g x,
      KPair_d M p i n ∧ Rd_entry_d i e E ∧ Rd_entry_d n x e ∧
        Rd_entry_d i g P ∧ Rd_entry_d x y g := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff,
      Formula.satisfies_conj_iff, kpair_sat_l M hZF.1, rd_entry0_sat_l hZF.1,
      Definitional.Term.eval_weaken]; rfl
  have coordinates {p i n} (hp : M.mem p D) (pair : KPair_d M p i n) :
      M.mem i B ∧ M.mem n ν := by
    obtain_dep ⟨j, hj, k, hk, pair'⟩ := (product p).mp hp
    obtain ⟨rfl, rfl⟩ := kpair_injective_l M pair' pair
    exact ⟨hj, hk⟩
  have target {p y} (hp : M.mem p D) (hy : φ.denote ρ p y) : M.mem y N := by
    obtain_dep ⟨i, n, e, g, x, pair, _, _, hg, hxy⟩ := (sat p y).mp hy
    obtain_dep ⟨c, X, R, hc, mx⟩ := h.model_l hZF (inside i (coordinates hp pair).1)
    exact (cone.elementary i g c X R hg hc mx).1.1.output_mem_of_pairMember hxy
  obtain_dep ⟨f, fn, graph⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ
    (source := D) (target := N) (by
      intro p hp
      obtain_dep ⟨i, hi, n, hn, pair⟩ := (product p).mp hp
      obtain_dep ⟨e, he⟩ := (en.domain i).mp (inside i hi)
      obtain_dep ⟨g, hg⟩ := (cone.domain i).mp hi
      obtain_dep ⟨c, X, R, hc, mx⟩ := h.model_l hZF (inside i hi)
      have row := fn0_function_l (ZF.modelsKP hZF) (en.rows i e c X R he hc mx.1).1
      obtain_dep ⟨x, hx, hnx⟩ := row.2.2 n hn
      obtain_dep ⟨y, _, hxy⟩ := (cone.elementary i g c X R hg hc mx).1.1.2.2 x hx
      exact ⟨y, (sat p y).mpr ⟨i, n, e, g, x, pair, he, hnx, hg, hxy⟩⟩) (by
      intro p hp y z hy hz
      obtain_dep ⟨i, n, e, g, x, pair, he, hnx, hg, hxy⟩ := (sat p y).mp hy
      obtain_dep ⟨i', n', e', g', x', pair', he', hnx', hg', hxz⟩ := (sat p z).mp hz
      obtain_dep ⟨ei, en'⟩ := kpair_injective_l M pair' pair
      subst i' n'
      have ee := en.function.2 i e' e he' he
      have eg := cone.function.2 i g' g hg' hg
      subst e' g'
      obtain_dep ⟨c, X, R, hc, mx⟩ := h.model_l hZF (inside i (coordinates hp pair).1)
      have row := fn0_function_l (ZF.modelsKP hZF) (en.rows i e c X R he hc mx.1).1
      have ex := row.1.2 n x' x hnx' hnx
      subst x'
      exact (cone.elementary i g c X R hg hc mx).1.1.1.2 x y z hxy hxz)
    (fun _ _ hp hy => target hp hy)
  refine_pack ⟨D, f, product, fn, ?_, ?_⟩
  · intro y hy
    obtain_dep ⟨i, g, x, hg, hxy⟩ := cone.cover y hy
    have hi := (cone.domain i).mpr ⟨g, hg⟩
    obtain_dep ⟨e, he⟩ := (en.domain i).mp (inside i hi)
    obtain_dep ⟨c, X, R, hc, mx⟩ := h.model_l hZF (inside i hi)
    have hx := (cone.elementary i g c X R hg hc mx).1.1.input_mem_of_pairMember hxy
    obtain_dep ⟨n, hn, hnx⟩ := (en.rows i e c X R he hc mx.1).2 x hx
    obtain_dep ⟨p, pair⟩ := (I).total i n
    have hp := (product p).mpr ⟨i, hi, n, hn, pair⟩
    exact ⟨p, hp, (graph p y).mpr ⟨hp, (sat p y).mpr ⟨i, n, e, g, x, pair, he, hnx, hg, hxy⟩⟩⟩
  · intro p y
    change M.PairMember I p y f ↔ _
    rw [graph]
    constructor
    · rintro ⟨hp, hy⟩
      obtain_dep ⟨i, n, e, g, x, pair, he, hnx, hg, hxy⟩ := (sat p y).mp hy
      exact_pack ⟨i, n, e, g, x, (coordinates hp pair).1, (coordinates hp pair).2,
        pair, he, hnx, hg, hxy⟩
    · rintro ⟨i, n, e, g, x, hi, hn, pair, he, hnx, hg, hxy⟩
      exact ⟨(product p).mpr ⟨i, hi, n, hn, pair⟩,
        (sat p y).mpr ⟨i, n, e, g, x, pair, he, hnx, hg, hxy⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
