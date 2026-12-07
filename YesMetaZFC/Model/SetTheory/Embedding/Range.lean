import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.Model.SetTheory.Internal.Isomorphism
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

/-! # 实际内部初等映射的复合

复合图与中间赋值都由实际函数图构造，两次读取同一个内部公式码。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private theorem smap_comp_of_graph_l {ω c d e X Y Z j k l : M.Domain}
    (h : Smap_d I ω c d X Y j) (g : Smap_d I ω d e Y Z k) (hl : M.IsSetFunctionFromTo I l X Z)
    (spec : ∀ x z, M.PairMember I x z l ↔ ∃ y, M.PairMember I x y j ∧ M.PairMember I y z k)
    (lift : ∀ f, M.IsSetFunctionFromTo I f ω X →
      ∃ v, M.IsSetFunctionFromTo I v ω Y ∧ Smap_assign_d I ω j f v) : Smap_d I ω c e X Z l := by
  have inj x y z (hx : M.PairMember I x z l) (hy : M.PairMember I y z l) : x = y := by
    obtain_dep ⟨a, hxa, haz⟩ := (spec x z).mp hx
    obtain_dep ⟨b, hyb, hbz⟩ := (spec y z).mp hy
    have eq := g.1.2 a b z haz hbz
    exact h.1.2 x y b (eq ▸ hxa) hyb
  obtain_dep ⟨C, hC, read⟩ := h.2
  obtain_dep ⟨D, hD, next⟩ := g.2
  refine ⟨⟨hl, inj⟩, C, hC, fun a f u ha hf hu hfu => ?_⟩
  obtain_dep ⟨v, hv, assign⟩ := lift f hf
  have compose : Smap_assign_d I ω k v u := by
    intro i hi y z hiy hyz
    obtain_dep ⟨x, hx, hix⟩ := hf.2.2 i hi
    obtain_dep ⟨y', _, hxy⟩ := h.1.1.2.2 x hx
    have eq := hv.1.2 i y' y (assign i hi x y' hix hxy) hiy
    exact hfu i hi x z hix ((spec x z).mpr ⟨y, eq ▸ hxy, hyz⟩)
  exact (read a f v ha hf hv assign).trans (next a v u ((hD a).mpr ((hC a).mp ha)) hv hu compose)

theorem smap_comp_l (hZF : M.Models ZF) {ω c d e X Y Z j k : M.Domain}
    (h : Smap_d I ω c d X Y j) (g : Smap_d I ω d e Y Z k) : ∃ l, Smap_d I ω c e X Z l ∧
      ∀ x z, M.PairMember I x z l ↔ M.mem x X ∧ ∃ y, M.PairMember I x y j ∧ M.PairMember I y z k := by
  obtain_dep ⟨l,hl,spec⟩ := ZF.exists_compositionFunction hZF I h.1.1 g.1.1
  refine ⟨l,smap_comp_of_graph_l I h g hl (fun x z => (spec x z).trans ⟨And.right,?_⟩)
    (fun _ hf => smap_assign_exists_l I hZF h.1.1 hf),spec⟩
  rintro ⟨y,xy,yz⟩
  exact ⟨h.1.1.input_mem_of_pairMember xy,y,xy,yz⟩

/-- KP 的函数复合也给出完整初等复合。中间赋值是原赋值和第一根箭头的实际复合。 -/
theorem smap_comp_kp_l (K : M.Models KP) {ω c d e X Y Z j k : M.Domain}
    (h : Smap_d (kp_pair_l K) ω c d X Y j) (g : Smap_d (kp_pair_l K) ω d e Y Z k) :
    ∃ l, Smap_d (kp_pair_l K) ω c e X Z l ∧
      ∀ x z, Rd_entry_d x z l ↔ ∃ y, Rd_entry_d x y j ∧ Rd_entry_d y z k := by
  have hj := fn0_of_function_l K h.1.1
  have hk := fn0_of_function_l K g.1.1
  obtain_dep ⟨l,hl⟩ := cp0_exists_l K hj hk
  have spec := fun x z => hl.entry_l (x := x) (z := z) hj hk
  refine ⟨l,smap_comp_of_graph_l (kp_pair_l K) h g (fn0_function_l K hl.1) spec ?_,spec⟩
  intro f hf
  have ff := fn0_of_function_l K hf
  obtain_dep ⟨v,hv⟩ := cp0_exists_l K ff hj
  exact ⟨v,fn0_function_l K hv.1,fun i _ x y ix xy => (hv.entry_l ff hj).mpr ⟨x,ix,xy⟩⟩

/-- 交换三角形中，两个到共同目标的初等图决定中间函数的完整初等性。 -/
theorem smap_factor_l (hZF : M.Models ZF) {ω c d e X Y Z f g j : M.Domain}
    (hg : Smap_d I ω c e X Z g) (hj : Smap_d I ω d e Y Z j) (hf : M.IsSetFunctionFromTo I f X Y)
    (comm : ∀ x y z, M.PairMember I x y f → M.PairMember I y z j → M.PairMember I x z g) :
    Smap_d I ω c d X Y f := by
  have inj a b y (ha : M.PairMember I a y f) (hb : M.PairMember I b y f) : a = b := by
    obtain_dep ⟨z, _, hyz⟩ := hj.1.1.2.2 y (hf.output_mem_of_pairMember ha)
    exact hg.1.2 a b z (comm a y z ha hyz) (comm b y z hb hyz)
  obtain_dep ⟨C, hC, read⟩ := hg.2
  obtain_dep ⟨D, hD, next⟩ := hj.2
  refine ⟨⟨hf, inj⟩, C, hC, fun a t s ha ht hs assign => ?_⟩
  obtain_dep ⟨u, hu, su⟩ := smap_assign_exists_l I hZF hj.1.1 hs
  have tu : Smap_assign_d I ω g t u := by
    intro i hi x z hix hxz
    obtain_dep ⟨y, hy, hxy⟩ := hf.2.2 x (ht.output_mem_of_pairMember hix)
    obtain_dep ⟨w, _, hyw⟩ := hj.1.1.2.2 y hy
    exact hg.1.1.1.2 x w z (comm x y w hxy hyw) hxz ▸ su i hi y w (assign i hi x y hix hxy) hyw
  exact (read a t u ha ht hu tu).trans (next a s u ((hD a).mpr ((hC a).mp ha)) hs hu su).symm

end YesMetaZFC.SetTheory.Internal

/-! ## 同一实际像的两个表示之间传递初等性

两张单射有同一像时，唯一值替代构造其比较双射；交换图保证复合后
恰好得到指定的嵌入，而不重新选择一个可能不同的目标或嵌入。
-/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theorem smap_same_range_l {ω X C N Y b c d R S f i g k : M.Domain}
    (hω : M.IsOmega ω) (hf : Smap_d I ω b c X C f) (hi : M.IsSetFunctionFromTo I i X N)
    (hg : M.IsSetInjectionFromTo I g C Y) (hk : M.IsSetInjectionFromTo I k N Y)
    (hc : Smdl_d I c C R) (hd : Smdl_d I d N S)
    (range : ∀ y, (∃ E, Rd_entry_d E y g) ↔ ∃ z, Rd_entry_d z y k)
    (rel : ∀ E H z w y y', Rd_entry_d E y g → Rd_entry_d H y' g → Rd_entry_d z y k → Rd_entry_d w y' k →
      (Rd_entry_d E H R ↔ Rd_entry_d z w S))
    (comm : ∀ x E z y, Rd_entry_d x E f → Rd_entry_d x z i → Rd_entry_d E y g → Rd_entry_d z y k) :
    Smap_d I ω b d X N i := by
  let ρ := (⟨fun _ => g, fun _ => g⟩ : Env M 1).push k
  let φ : BinarySchema 2 := {
    code := closedₛ .existsE (.conj (rd_entry_m (.bound 2) .newest (.bound 4)) (rd_entry_m (.bound 1) .newest (.bound 3))) }
  have sat E z : φ.denote ρ E z ↔ ∃ y, Rd_entry_d E y g ∧ Rd_entry_d z y k := by
    simp only [φ, schema_eval, Formula.satisfies_exists_iff, Formula.satisfies_conj_iff,
      rd_entry_sat_l hZF.1]; rfl
  obtain_dep ⟨e, he, es⟩ := ZF.exists_setFunctionFromTo_of_denote hZF I φ ρ (source := C) (target := N)
    (fun E hE => by
      obtain_dep ⟨y, _, hEy⟩ := hg.1.2.2 E hE
      obtain_dep ⟨z, hzy⟩ := (range y).mp ⟨E, hEy⟩
      exact ⟨z, (sat E z).mpr ⟨y, hEy, hzy⟩⟩)
    (fun E _ z w hz hw => by
      obtain_dep ⟨y, hEy, hzy⟩ := (sat E z).mp hz
      obtain_dep ⟨y', hEy', hwy⟩ := (sat E w).mp hw
      exact hk.2 z w y hzy (hg.1.1.2 E y' y hEy' hEy ▸ hwy))
    (fun E z _ hz => ((sat E z).mp hz).elim fun _ hy => hk.1.input_mem_of_pairMember hy.2)
  have spec E z := (es E z).trans (and_congr_right fun _ => sat E z)
  have bij : M.IsSetBijectionFromTo I e C N := by
    refine ⟨⟨he, fun E H z hE hH => ?_⟩, fun z hz => ?_⟩
    · obtain_dep ⟨_, y, hEy, hzy⟩ := (spec E z).mp hE
      obtain_dep ⟨_, y', hHy, hzy'⟩ := (spec H z).mp hH
      exact hg.2 E H y hEy (hk.1.1.2 z y' y hzy' hzy ▸ hHy)
    · obtain_dep ⟨y, _, hzy⟩ := hk.1.2.2 z hz
      obtain_dep ⟨E, hEy⟩ := (range y).mpr ⟨z, hzy⟩
      exact ⟨E, hg.1.input_mem_of_pairMember hEy,
        (spec E z).mpr ⟨hg.1.input_mem_of_pairMember hEy, y, hEy, hzy⟩⟩
  have elem := smap_of_iso_l I hZF hω hc hd bij (fun E H z w hEz hHw => by
    obtain_dep ⟨_, y, hEy, hzy⟩ := (spec E z).mp hEz
    obtain_dep ⟨_, y', hHy, hwy⟩ := (spec H w).mp hHw
    exact rel E H z w y y' hEy hHy hzy hwy)
  obtain_dep ⟨i', hi', cs⟩ := smap_comp_l I hZF hf elem
  have eq : i' = i := by
    apply (fn0_of_function_l (ZF.modelsKP hZF) hi'.1.1).ext_l hZF.1 (fn0_of_function_l (ZF.modelsKP hZF) hi)
    intro x hx
    obtain_dep ⟨E, hE, hxE⟩ := hf.1.1.2.2 x hx
    obtain_dep ⟨z, _, hxz⟩ := hi.2.2 x hx
    obtain_dep ⟨y, _, hEy⟩ := hg.1.2.2 E hE
    exact ⟨z, (cs x z).mpr ⟨hx, E, hxE, (spec E z).mpr ⟨hE, y, hEy, comm x E z y hxE hxz hEy⟩⟩, hxz⟩
  exact eq ▸ hi'

end YesMetaZFC.SetTheory.Internal
