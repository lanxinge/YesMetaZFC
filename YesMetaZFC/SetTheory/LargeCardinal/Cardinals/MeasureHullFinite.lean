import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullFiniteBase

/-! # 旧初等壳包含全部内部有限参数列

归纳对象是一条实际一阶公式，同时断言 n∈X 及每张 n→X 函数图属于 X。
后继把图实际分成前缀与末项，再用已反射的配对和并集复原，不诉诸宿主有限性。
-/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project Internal InnerModel
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "hZF" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem mh_finite_closure_l {ω χ c d H R X S : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d) :
    ∀ n, M.mem n ω → M.mem n X ∧ ∀ f, Fn0_d n X f → M.mem f X := by
  let ρ : Env M 1 := ⟨fun _ => X, fun _ => X⟩
  let φ : UnarySchema 1 := {
    code := closedₛ .conj (.mem .newest (.bound 1))
      (.forallE (.imp (fn0_m (.bound 1) (.bound 2) .newest) (.mem .newest (.bound 2)))) }
  have read n : φ.denote ρ n ↔ M.mem n X ∧ ∀ f, Fn0_d n X f → M.mem f X := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_imp_iff, Formula.satisfies_mem_iff, fn0_sat_l hZF.1]
    rfl
  have mem_pair {F p a b : M.Domain} (hp : KPair_d M p a b) (edge : Rd_entry_d a b F) : M.mem p F := by
    obtain_dep ⟨q, hq, hqF⟩ := edge
    exact kpair_unique_l M hZF.1 hq hp ▸ hqF
  intro n hn
  apply (read n).mp
  apply hω.induction (fun n => φ.denote ρ n) (ZF.separation_exists_d hZF φ ρ ω) ?_ ?_ n hn
  · intro e he
    have heX := mh_empty_mem_l hZFC hω hχ.isLimitOrdinal hH model sub elem he
    refine (read e).mpr ⟨heX, fun f hf => ?_⟩
    have empty x (hx : M.mem x f) : False := by
      obtain_dep ⟨i, hi, _⟩ := hf.1 x hx
      exact he i hi
    exact (hZF.1.eq_of_same_members e f (fun x => iff_of_false (he x) (empty x))) ▸ heX
  · intro n _ ih m hs
    obtain_dep ⟨hnX, finite⟩ := (read n).mp ih
    have succ x : M.mem x m ↔ M.mem x n ∨ x = n := (hs x).trans
      (or_congr Iff.rfl ⟨fun h => hZF.1.eq_of_same_members x n h, fun h => h ▸ fun _ => Iff.rfl⟩)
    obtain_dep ⟨m', hm'X, hm'⟩ := mh_insert_l hZFC hω hχ hωχ hH model sub elem hnX hnX
    have eqm := hZF.1.eq_of_same_members m' m fun x => (hm' x).trans (succ x).symm
    refine (read m).mpr ⟨eqm ▸ hm'X, fun f hf => ?_⟩
    obtain_dep ⟨t, cut⟩ := ZF.exists_restriction hZF I f n
    have ht := fn0_of_function_l (ZF.modelsKP hZF)
      (cut.isSetFunctionFromTo (fn0_function_l (ZF.modelsKP hZF) hf) (fun i hi => (hs i).mpr (Or.inl hi)))
    obtain_dep ⟨a, haX, hna⟩ := hf.2.1 n hs.predecessor_mem
    obtain_dep ⟨p, hpX, hp⟩ := mh_kpair_l hZFC hω hχ hωχ hH model sub elem hnX haX
    obtain_dep ⟨g, hgX, hg⟩ := mh_insert_l hZFC hω hχ hωχ hH model sub elem (finite t ht) hpX
    have eq : g = f := hZF.1.eq_of_same_members g f fun z => by
      rw [hg z]
      constructor
      · rintro (hz | rfl)
        · obtain_dep ⟨i, _, x, _, pair⟩ := ht.1 z hz
          exact mem_pair pair ((cut.2 i x).mp ⟨z, pair, hz⟩).2
        · exact mem_pair hp hna
      · intro hz
        obtain_dep ⟨i, hi, x, _, pair⟩ := hf.1 z hz
        rcases (succ i).mp hi with hi | eqi
        · exact Or.inl (mem_pair pair ((cut.2 i x).mpr ⟨hi, z, pair, hz⟩))
        · subst i
          have eqx := (fn0_function_l (ZF.modelsKP hZF) hf).1.2 n x a ⟨z, pair, hz⟩ hna
          exact Or.inr (kpair_unique_l M hZF.1 (eqx ▸ pair) hp)
    exact eq ▸ hgX

theorem mh_natural_mem_l {ω χ c d H R X S n : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hn : M.mem n ω) : M.mem n X := (mh_finite_closure_l hZFC hω hχ hωχ hH model sub elem n hn).1

theorem mh_finite_mem_l {ω χ c d H R X S n f : M.Domain}
    (hω : M.IsOmega ω) (hχ : M.IsRegularCardinal I χ) (hωχ : M.mem ω χ) (hH : H_d I χ H)
    (model : Smem_d I c H R) (sub : Ssub_d I c d H R X S) (elem : Selem_d I ω c d)
    (hn : M.mem n ω) (hf : Fn0_d n X f) : M.mem f X :=
  (mh_finite_closure_l hZFC hω hχ hωχ hH model sub elem n hn).2 f hf

end YesMetaZFC.SetTheory.LargeCardinal
