import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailHeight
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalUltrapowerLow

/-! # 低秩值域的正规测度纤维 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_small_fibers_d / nm_small_fibers_m (D U V) in M :=
  ⟪∀ x ∈ V, ∀ f, (∃ C, fn0_sat_l(D,C,f)) → ∀ B ∈ U,
    (∀ a ∈ B, ∃ y ∈ x, esp_entry(a,y,f)) → ∃ y ∈ x, ∃ A ∈ U, ∀ a ∈ A, esp_entry(a,y,f)⟫

/-- 在真实秩层内，临界点下每个集合中的测度一值域可缩为单个值。
全部纤维见证从同一个原正规测度中取得。 -/
theorem nm_fibers_ground_l (hZFC : M.Models ZFC)
    {ω κ U V Y c R : M.Domain} (hw : M.IsOmega ω) (wκ : M.mem ω κ) (oκ : M.IsOrdinal κ)
    (rank : V_d I κ V) (measure : Nm_measure_d κ U)
    (ty : M.TransitiveSet Y) (src : Smem_d I c Y R)
    {D U₁ V₁ : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (dκ : D.val = κ) (uU : U₁.val = U) (vV : V₁.val = V) :
    Nm_small_fibers_d D U₁ V₁ := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  have ex := smem_ext_l I src.1 src.2 ty Z.1
  have mem := smem_member_l I src.1 src.2
  have rd (a b f : N.Domain) : Rd_entry_d a b f ↔ Rd_entry_d a.val b.val f.val :=
    (rf_val_native_l I src.1.2.1 ex a b f).symm.trans (rf_val_mem_l I Z.1 ty src f.property)
  intro x hx f hf B hB pred
  have ⟨C,fn⟩ := hf
  let ρ : Env N 3 := ⟨Fin.cases D (Fin.cases C (fun _ => f)),fun _ => D⟩
  have df : Fn0_d κ C.val f.val := dκ ▸ ((smem_delta_image_l I src ty (fn0_delta_l .newest (.bound 1) (.bound 2)) ρ).trans
    (fn0_sat_l Z.1 _ _ _ _)).mp ((fn0_sat_l ex ρ _ _ _).mpr fn)
  let g : Nu_rep_m I κ := ⟨f.val,(fn0_function_l (ZF.modelsKP Z) df).1,(fn0_function_l (ZF.modelsKP Z) df).2.1⟩
  obtain ⟨t,ct⟩ := nu_const_exists_l I Z (κ := κ) x.val
  have xp : M.mem x.val V := vV ▸ (mem x V₁).mp hx
  have BU : M.mem B.val U := uU ▸ (mem B U₁).mp hB
  have large : Nu_mem_d I U g t := ⟨B.val,BU,fun a ha => by
    let a₀ : N.Domain := ⟨a,ty B.val B.property a ha⟩
    obtain ⟨y,hy,ay⟩ := pred a₀ ((mem a₀ B).mpr ha)
    exact ⟨y.val,x.val,(rd a₀ y f).mp ay,ct a (measure.ultra.1.1 B.val BU a ha),(mem y x).mp hy⟩⟩
  obtain ⟨y,hy,q,cq,eq⟩ := (nu_rank_pred_l Z hZFC hw wκ oκ measure.ultra measure.nonprincipal measure.complete
    rank xp ⟨t,ct,rfl⟩ _).mp ((nu_class_member_l I measure.ultra.1 g t).mpr large)
  obtain ⟨A,hA,val⟩ := (nu_class_eq_l I measure.ultra.1 g q).mp eq.symm
  let y₀ : N.Domain := ⟨y,ty x.val x.property y hy⟩
  have Aᵤ : M.mem A U₁.val := uU.symm ▸ hA
  let A₀ : N.Domain := ⟨A,ty U₁.val U₁.property A Aᵤ⟩
  refine ⟨y₀,(mem y₀ x).mpr hy,A₀,(mem A₀ U₁).mpr Aᵤ,fun a ha => ?_⟩
  have ha' := (mem a A₀).mp ha
  obtain ⟨v,w,av,aw,eq⟩ := val a.val ha'
  have wy := q.function.2 a.val w y aw (cq a.val (measure.ultra.1.1 A hA a.val ha'))
  have row : Rd_entry_d a.val y f.val := (eq.trans wy) ▸ av
  exact (rd a y₀ f).mpr row

/-- 低秩纤维性质是原成员语言的全称句，沿同一正规序数图的常值映射传递。 -/
theorem nm_fibers_map_l {ω c d X R Y S j : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S)
    (map : Smap_d I ω c d X Y j)
    {D U V : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    {D' U' V' : (smdl_structure_l I (R := S) dst.1.2.1).Domain}
    (dd : Rd_entry_d D.val D'.val j) (uu : Rd_entry_d U.val U'.val j) (vv : Rd_entry_d V.val V'.val j) :
    Nm_small_fibers_d D U V ↔ Nm_small_fibers_d D' U' V' := by
  let ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 3 :=
    ⟨Fin.cases D (Fin.cases U (fun _ => V)),fun _ => V⟩
  let η : Env (smdl_structure_l I (R := S) dst.1.2.1) 3 :=
    ⟨Fin.cases D' (Fin.cases U' (fun _ => V')),fun _ => V'⟩
  let φ : Formula 1 3 := nm_small_fibers_m .newest (.bound 1) (.bound 2)
  exact (nm_small_fibers_sat_l (smem_ext_l I src.1 src.2 tx Z.1) ρ _ _ _).symm.trans
    ((smap_source_l I Z hw src.1 dst.1 map φ (nm_small_fibers_m_freeClosed _ _ _ rfl rfl rfl)
      ρ η (Fin.cases dd (Fin.cases uu (fun _ => vv)))).trans
      (nm_small_fibers_sat_l (smem_ext_l I dst.1 dst.2 ty Z.1) η _ _ _))

/-- 在传递源中直接使用已经搬运的低秩纤维性质。 -/
theorem nm_fibers_use_l {c X R f x B : M.Domain} (tx : M.TransitiveSet X) (src : Smem_d I c X R)
    {D U V : (smdl_structure_l I (R := R) src.1.2.1).Domain}
    (fibers : Nm_small_fibers_d D U V) (hf : Sfun_d X D.val f) (hx : M.mem x V.val) (hB : M.mem B U.val)
    (pred : ∀ a, M.mem a B → ∃ y, M.mem y x ∧ Rd_entry_d a y f) :
    ∃ y A, M.mem y x ∧ M.mem A U.val ∧ ∀ a, M.mem a A → Rd_entry_d a y f := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let t : N.Domain := ⟨x,tx V.val V.property x hx⟩
  let b : N.Domain := ⟨B,tx U.val U.property B hB⟩
  let g : N.Domain := ⟨f,hf.1⟩
  have ex := smem_ext_l I src.1 src.2 tx Z.1
  have mem := smem_member_l I src.1 src.2
  have rd (a b f : N.Domain) : Rd_entry_d a b f ↔ Rd_entry_d a.val b.val f.val :=
    (rf_val_native_l I src.1.2.1 ex a b f).symm.trans (rf_val_mem_l I Z.1 tx src f.property)
  have sg := (rf_fun_native_l I src.1.2.1 ex D g).mp ((rf_fun_mem_l I Z.1 tx src D.property).mpr hf)
  obtain ⟨y,hy,A,hA,eq⟩ := fibers t ((mem t V).mpr hx) g sg b ((mem b U).mpr hB) (fun a ha => by
    obtain ⟨z,hz,az⟩ := pred a.val ((mem a b).mp ha)
    let z₀ : N.Domain := ⟨z,tx t.val t.property z hz⟩
    exact ⟨z₀,(mem z₀ t).mpr hz,(rd a z₀ g).mpr az⟩)
  exact ⟨y.val,A.val,(mem y t).mp hy,(mem A U).mp hA,fun a ha => by
    let a₀ : N.Domain := ⟨a,tx A.val A.property a ha⟩
    exact (rd a₀ y g).mp (eq a₀ ((mem a₀ A).mpr ha))⟩

/-- 若种子的函数值属于某旧集合的像，旧模型中实际存在取值落在该集合的测度一集。 -/
theorem nm_seed_member_set_l {ω c d X R Y S j D D' u a f f' x x' y : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (theory : Sc_theory_d I ω X R) (dd : Rd_entry_d D D' j) (ad : M.mem a D')
    (trace : Ed_filter_d I j a D u) (ff : Rd_entry_d f f' j) (xx : Rd_entry_d x x' j)
    (ay : Rd_entry_d a y f') (yx : M.mem y x') :
    ∃ B, M.mem B u ∧ ∀ v, M.mem v B → ∃ y, M.mem y x ∧ Rd_entry_d v y f := by
  let φ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3))}
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => f),fun _ => x⟩
  have sat a : φ.denote ρ a ↔ ∃ y, M.mem y x ∧ Rd_entry_d a y f := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨B,hB,read⟩ := sc_separate_source_l I Z hw tx src theory φ (by
    simp only [schema_read,φ]
    exact .existsMem _ (rd_entry0_delta_l ..)) ρ
    (Fin.cases (map.1.1.input_mem_of_pairMember xx) (fun _ => map.1.1.input_mem_of_pairMember ff))
    (map.1.1.input_mem_of_pairMember dd)
  obtain ⟨B',_,BB'⟩ := map.1.1.2.2 B hB
  let ψ : Formula 1 4 := Formula.forallMem (.bound 3) (.iff (.mem .newest (.bound 1))
    (Formula.existsMem (.bound 2) (rd_entry0_m (.bound 1) .newest (.bound 4))))
  have tr := smap_delta_l I Z hw tx ty src dst map ψ (by
    simp -implicitDefEqProofs [ψ,Definitional.Formula.FreeClosed])
    (.forallMem _ (.iff (.mem ..) (.existsMem _ (rd_entry0_delta_l ..))))
    ⟨Fin.cases B (Fin.cases x (Fin.cases f (fun _ => D))),fun _ => D⟩
    ⟨Fin.cases B' (Fin.cases x' (Fin.cases f' (fun _ => D'))),fun _ => D'⟩
    (Fin.cases BB' (Fin.cases xx (Fin.cases ff (fun _ => dd))))
  simp only [ψ,Formula.satisfies_forallMem_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
    Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1] at tr
  have field : ∀ v, M.mem v D → (M.mem v B ↔ ∃ y, M.mem y x ∧ Rd_entry_d v y f) :=
    fun v hv => (read v).trans ((and_iff_right hv).trans (sat v))
  exact ⟨B,(trace B).mpr ⟨fun v hv => ((read v).mp hv).1,B',BB',((tr.mp field) a ad).mpr ⟨y,yx,ay⟩⟩,
    fun v hv => (sat v).mp ((read v).mp hv).2⟩

/-- 旧函数在测度一集上的常值等式，经同一个派生种子读取。 -/
theorem nm_seed_fiber_value_l {ω c d X R Y S j D u a f f' x x' C : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (map : Smap_d I ω c d X Y j)
    (trace : Ed_filter_d I j a D u) (ff : Rd_entry_d f f' j) (xx : Rd_entry_d x x' j)
    (hC : M.mem C u) (fiber : ∀ v, M.mem v C → Rd_entry_d v x f) :
    Rd_entry_d a x' f' := by
  obtain ⟨_,C',cc,ac⟩ := (trace C).mp hC
  let φ : Formula 1 3 := Formula.forallMem .newest (rd_entry0_m .newest (.bound 2) (.bound 3))
  have tr := smap_delta_l I Z hw tx ty src dst map φ (by simp -implicitDefEqProofs [φ])
    (.forallMem _ (rd_entry0_delta_l ..)) ⟨Fin.cases C (Fin.cases x (fun _ => f)),fun _ => C⟩
    ⟨Fin.cases C' (Fin.cases x' (fun _ => f')),fun _ => C'⟩ (Fin.cases cc (Fin.cases xx (fun _ => ff)))
  simp only [φ,Formula.satisfies_forallMem_iff,rd_entry0_sat_l Z.1] at tr
  exact tr.mp fiber a ac

end YesMetaZFC.SetTheory.LargeCardinal
