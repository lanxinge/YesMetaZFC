import YesMetaZFC.SetTheory.Pmax.Hull.SmallCollection
import YesMetaZFC.SetTheory.Pmax.Hull.HereditaryPower
import YesMetaZFC.SetTheory.HereditaryPairBound
import YesMetaZFC.SetTheory.Card.ChoiceCardinality
import YesMetaZFC.SetTheory.Card.BoundedComparison
import YesMetaZFC.Model.SetTheory.Source.RankSizeInitial
import YesMetaZFC.Model.SetTheory.Embedding.Theory

/-! # 遗传片段、实际坍塌与迭代行的弱地面理论 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project Internal InnerModel
universe u v
variable {M : Structure.{u}}

section
variable (kp : M.Models KP)

private set_predicate Mh_enum_data_d / mh_enum_data_m (A ν F) in M using kp, kp.1 :=
  ⟪KP.ord0_sat_l(ν) ∧ fn0_sat_l(ν,A,F) ∧ ∀ a ∈ A, ∃ i ∈ ν, rd_entry0_sat_l(i,a,F)⟫

end

private theorem mh_enum_delta_l {n} (A ν F : Term n) : (mh_enum_data_m A ν F).IsDelta0 :=
  .conj (KP.ord0_delta_l _) (.conj (fn0_delta_l ..) (.forallMem _ (.existsMem _ (rd_entry0_delta_l ..))))

/-- 有界下降秩所需的三项地面闭性。 -/
structure Mh_weak_ground_d (kp : M.Models KP) : Prop where
  sep : Sep_schema_d M
  power : ∀ A, ∃ P, M.IsPowerSetOf P A
  enum : ∀ A, ∃ ν F, M.IsOrdinal ν ∧ M.IsSetFunctionFromTo (kp_pair_l kp) F ν A ∧
    M.IsSetSurjectiveOnto (kp_pair_l kp) F ν A

private theorem mh_power_truth_l (ρ : Env M 0) : Formula.satisfies ρ sc_power_m ↔
    ∀ x, ∃ P, M.IsPowerSetOf P x := by
  simp only [sc_power_m,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,Formula.satisfies_isPowerSet_iff]
  rfl

noncomputable abbrev mh_enum_m : Formula 1 0 :=
  .forallE (.existsE (.existsE (mh_enum_data_m (.bound (2 : Fin 3)) (.bound 1) .newest)))

theorem mh_enum_closed_l : mh_enum_m.FreeClosed := mh_enum_data_m_freeClosed _ _ _ rfl rfl rfl

/-- 每个集合的序数枚举在原语言中是一个全称句。 -/
theorem mh_enum_sat_l (kp : M.Models KP) (ρ : Env M 0) :
    Formula.satisfies ρ mh_enum_m ↔ ∀ a : M.Domain, ∃ ν f, M.IsOrdinal ν ∧
      M.IsSetFunctionFromTo (kp_pair_l kp) f ν a ∧ M.IsSetSurjectiveOnto (kp_pair_l kp) f ν a := by
  simp only [mh_enum_m,Formula.satisfies_forall_iff,Formula.satisfies_exists_iff,mh_enum_data_sat_l kp]
  constructor
  · intro h a
    obtain_dep ⟨ν,f,o,fn,onto⟩ := h a
    exact ⟨ν,f,o,fn0_function_l kp fn,onto⟩
  · intro h a
    obtain_dep ⟨ν,f,o,fn,onto⟩ := h a
    exact ⟨ν,f,o,fn0_of_function_l kp fn,onto⟩

/-- 弱地面的三项闭性逐式保持。分离按原模式处理，幂集及枚举各用单个全称句。 -/
theorem Mh_weak_ground_d.transfer_l {A : Structure.{u}} {B : Structure.{v}} {kp : A.Models KP} {kB : B.Models KP}
    (ground : Mh_weak_ground_d kp) (ρ : Env A 0) (σ : Env B 0)
    (move : ∀ φ : Formula 1 0, φ.FreeClosed → (Formula.satisfies ρ φ → Formula.satisfies σ φ)) :
    Mh_weak_ground_d kB := by
  refine ⟨?_,?_,?_⟩
  · intro n φ η D
    let ψ := Axioms.Schema.separation φ
    have hρ : (⟨Fin.elim0,ρ.free⟩ : Env A 0) = ρ := by
      cases ρ
      congr
      funext i
      exact Fin.elim0 i
    have hσ : (⟨Fin.elim0,σ.free⟩ : Env B 0) = σ := by
      cases σ
      congr
      funext i
      exact Fin.elim0 i
    have s : Formula.satisfies ρ ψ.formula := hρ ▸
      ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mpr fun a =>
        (Axioms.Schema.separation_sat_iff_d ⟨a,ρ.free⟩ φ).mpr (ground.sep φ ⟨a,ρ.free⟩))
    have t := (Formula.satisfies_forallClosure_iff σ.free (Axioms.Schema.separationCore φ)).mp
      (hσ.symm ▸ move ψ.formula ψ.freeClosed s) η.bound
    have e : (⟨η.bound,σ.free⟩ : Env B n).bound = η.bound := rfl
    exact (Axioms.Schema.separation_sat_iff_d η φ).mp
      ((Formula.closed_env_l _ (Axioms.Schema.separation_core_closed φ) e).mp t) D
  · have cl : sc_power_m.FreeClosed := by simp -implicitDefEqProofs [sc_power_m, Definitional.Formula.FreeClosed]
    exact (mh_power_truth_l σ).mp (move sc_power_m cl ((mh_power_truth_l ρ).mpr ground.power))
  · exact (mh_enum_sat_l kB σ).mp (move mh_enum_m mh_enum_closed_l ((mh_enum_sat_l kp ρ).mpr ground.enum))

/-- 原初等箭头把三项闭性的全称断言送到整个目标行，覆盖目标新增参数。 -/
theorem mh_weak_ground_image_l (Z₀ : M.Models ZF) {ω c X R d Y S j : M.Domain} (hw : M.IsOmega ω)
    (src : Smdl_d (kp_pair_l (ZF.modelsKP Z₀)) c X R) (dst : Smdl_d (kp_pair_l (ZF.modelsKP Z₀)) d Y S)
    (map : Smap_d (kp_pair_l (ZF.modelsKP Z₀)) ω c d X Y j)
    (kp : (smdl_structure_l (kp_pair_l (ZF.modelsKP Z₀)) (R := R) src.2.1).Models KP)
    (ground : Mh_weak_ground_d kp) : Mh_weak_ground_d (map.native_models_l Z₀ hw src dst kp) := by
  obtain_dep ⟨x,hx⟩ := src.2.1
  obtain_dep ⟨y,hy⟩ := dst.2.1
  exact ground.transfer_l ⟨Fin.elim0,fun _ => ⟨x,hx⟩⟩ ⟨Fin.elim0,fun _ => ⟨y,hy⟩⟩ (fun φ cl =>
    (smap_source_l (kp_pair_l (ZF.modelsKP Z₀)) Z₀ hw src dst map φ cl _ _ (fun i => Fin.elim0 i)).mp)

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

/-- 取背景基数代表并将双射图界在实际的小直积内，得到原片段的序数双射。 -/
theorem mh_h_ordinal_bijection_l {ω θ K c R : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K) (d : Smem_d I c K R)
    (A : (smdl_structure_l I (R := R) d.1.2.1).Domain) :
    let L := smdl_structure_l I (R := R) d.1.2.1
    ∃ ν F : L.Domain, L.IsOrdinal ν ∧ L.IsSetBijectionFromTo
      (kp_pair_l (mh_h_kp_l CM hw lim wθ hK d)) F ν A := by
  let L := smdl_structure_l I (R := R) d.1.2.1
  let kp := ZF.modelsKP Z
  let kL := mh_h_kp_l CM hw lim wθ hK d
  obtain_dep ⟨μ,μθ,g,ig⟩ := ZF.hmem_size_l I Z ((hK A.val).mp A.property)
  obtain_dep ⟨ν,card,f,bf⟩ := ZFC.cardinal_rep_l I CM A.val
  have νθ : M.mem ν θ := by
    have oμ := lim.1.mem μθ
    rcases card.1.trichotomy Z.1 oμ (KP.difference_exists_d kp) (KP.intersection_exists_d kp ν μ) with e | lt | gt
    · exact (Z.1.eq_of_same_members _ _ e).symm ▸ μθ
    · exact lim.1.transitive μ μθ ν lt
    · exact (ZF.cardinal_not_le_member_l I Z card gt (ZF.exists_compositionInjection Z I bf.1 ig)).elim
  have νK := ZF.h_ordinal_l I Z lim hK νθ
  obtain_dep ⟨P,hP⟩ := ZF.exists_cartesianProduct Z I ν A.val
  have pK := ZF.h_product_limit_l Z hw lim wθ hK νK A.property hP
  have fK := ZF.h_subsets_l I Z lim hK pK f (fun p hp => by
    obtain_dep ⟨i,a,ia⟩ := bf.1.1.1.1 p hp
    have e : Rd_entry_d i a f := ⟨p,ia,hp⟩
    exact (hP p).mpr ⟨i,bf.1.1.input_mem_of_pairMember e,a,bf.1.1.output_mem_of_pairMember e,ia⟩)
  let a : L.Domain := ⟨ν,νK⟩
  let g : L.Domain := ⟨f,fK⟩
  let ρ : Env L 3 := ⟨Fin.cases A (Fin.cases a (fun _ => g)),fun _ => A⟩
  let η := image_env_l (M := L) (N := M) Subtype.val ρ
  have tr := ZF.h_transitive_l I Z hK
  exact ⟨a,g,(KP.ord0_sat_l kL ρ (.bound 1)).mp
    ((smem_delta_image_l I d tr (KP.ord0_delta_l _) ρ).mpr ((KP.ord0_sat_l kp η (.bound 1)).mpr card.1)),
    (sh_bijection_sat_l kL ρ (.bound 2) (.bound 1) (.bound 0)).mp
      ((smem_delta_image_l I d tr (sh_bijection_delta_l ..) ρ).mpr
        ((sh_bijection_sat_l kp η (.bound 2) (.bound 1) (.bound 0)).mpr bf))⟩

/-- 整个极限遗传片段的序数枚举句，包括任意迫后对象。 -/
theorem mh_h_enum_l {ω θ K c R : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (hK : H_d I θ K) (src : Smem_d I c K R)
    (ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 0) : Formula.satisfies ρ mh_enum_m := by
  let kp := mh_h_kp_l CM hw lim wθ hK src
  apply (mh_enum_sat_l kp ρ).mpr
  intro a
  obtain_dep ⟨ν,f,o,bij⟩ := mh_h_ordinal_bijection_l CM hw lim wθ hK src a
  exact ⟨ν,f,o,bij.1.1,bij.2⟩

/-- 反射给定对象的实际枚举，原遗传片段只需极限高度。 -/
private theorem mh_collapse_enum_data_l {ω θ K c R N d S j : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
    (hK : H_d I θ K) (dst : Smem_d I c K R) (src : Smem_d I d N S)
    (map : Smap_d I ω d c N K j) (kp : (smdl_structure_l I (R := S) src.1.2.1).Models KP)
    (A : (smdl_structure_l I (R := S) src.1.2.1).Domain) :
    ∃ ν f, Mh_enum_data_d A ν f := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let K₀ := smdl_structure_l I (R := R) dst.1.2.1
  let kK := mh_h_kp_l CM hw lim wθ hK dst
  obtain_dep ⟨A',aK,e⟩ := map.1.1.2.2 A.val A.property
  let a : K₀.Domain := ⟨A',aK⟩
  let ρ : Env L 1 := ⟨fun _ => A,fun _ => A⟩
  let σ : Env K₀ 1 := ⟨fun _ => a,fun _ => a⟩
  let φ := mh_enum_data_m (.bound (2 : Fin 3)) (.bound 1) .newest
  have cl : φ.FreeClosed := mh_enum_data_m_freeClosed _ _ _ rfl rfl rfl
  have move := smap_source_l I Z hw src.1 dst.1 map (.existsE (.existsE φ)) cl ρ σ (fun _ => e)
  obtain_dep ⟨ν,t,o,bij⟩ := mh_h_ordinal_bijection_l CM hw lim wθ hK dst a
  have hs := (mh_enum_data_sat_l kK ((σ.push ν).push t) (.bound 2) (.bound 1) .newest).mpr
    ⟨o,fn0_of_function_l kK bij.1.1,bij.2⟩
  obtain_dep ⟨ν,t,h⟩ := (Formula.satisfies_exists_iff _ _).mp
    (move.mpr ((Formula.satisfies_exists_iff _ _).mpr ⟨ν,(Formula.satisfies_exists_iff _ _).mpr ⟨t,hs⟩⟩))
  exact ⟨ν,t,(mh_enum_data_sat_l kp ((ρ.push ν).push t) (.bound 2) (.bound 1) .newest).mp h⟩

/-- 原坍塌中的任意字母集在背景中都有一个属于该坍塌的序数基数界。 -/
theorem mh_collapse_ordinal_bound_l {ω θ K c R N d S j A : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ)
    (hK : H_d I θ K) (dst : Smem_d I c K R) (src : Smem_d I d N S) (tr : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) (kp : (smdl_structure_l I (R := S) src.1.2.1).Models KP)
    (aN : M.mem A N) : ∃ ν, M.mem ν N ∧ M.IsOrdinal ν ∧ M.CardinalLessOrEqual I A ν := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let a : L.Domain := ⟨A,aN⟩
  obtain_dep ⟨ν,f,h⟩ := mh_collapse_enum_data_l CM hw lim wθ hK dst src map kp a
  let ρ : Env L 3 := ⟨fun i => [a,ν,f].get i,fun _ => a⟩
  let φ := mh_enum_data_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have native := (mh_enum_data_sat_l kp ρ (.bound 0) (.bound 1) (.bound 2)).mpr h
  have data := (mh_enum_data_sat_l (ZF.modelsKP Z) (image_env_l (M := L) (N := M) Subtype.val ρ)
    (.bound 0) (.bound 1) (.bound 2)).mp
    ((smem_delta_image_l I src tr (mh_enum_delta_l ..) ρ (φ := φ)).mp native)
  obtain_dep ⟨ord,fn,onto⟩ := data
  obtain_dep ⟨id,b⟩ := ZF.exists_identityBijection Z I ν.val
  exact ⟨ν.val,ν.property,ord,ZF.ordinal_image_bound_l I Z ord
    ⟨id,b.1⟩ (fn0_function_l (ZF.modelsKP Z) fn) onto⟩

/-- 在遗传片段上取得弱地面理论，沿实际坍塌的逆初等图反射。 -/
theorem mh_collapse_weak_ground_l {ω θ K c R N d S j : M.Domain} (hw : M.IsOmega ω)
    (lim : M.IsLimitOrdinal θ) (wθ : M.mem ω θ) (strong : M.IsStrongLimitCardinal I θ)
    (hK : H_d I θ K) (dst : Smem_d I c K R) (src : Smem_d I d N S) (tr : M.TransitiveSet N)
    (map : Smap_d I ω d c N K j) :
    let kp := mh_collapse_kp_l CM hw lim wθ hK dst src tr map
    Mh_weak_ground_d kp := by
  dsimp only
  let L := smdl_structure_l I (R := S) src.1.2.1
  let K₀ := smdl_structure_l I (R := R) dst.1.2.1
  let kp := mh_collapse_kp_l CM hw lim wθ hK dst src tr map
  have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val := smem_member_l I src.1 src.2 a b
  have power (A : L.Domain) : ∃ P, L.IsPowerSetOf P A := by
    obtain_dep ⟨P,pN,read⟩ := mh_power_collapse_l Z hw lim strong hK dst src tr map A.val A.property
    let p : L.Domain := ⟨P,pN⟩
    refine ⟨p,fun x => (mem x p).trans ((read x.val).trans ⟨?_,?_⟩)⟩
    · exact fun h y hy => (mem y A).mpr (h.2 y.val ((mem y x).mp hy))
    · intro h
      refine ⟨x.property,fun y hy => ?_⟩
      let z : L.Domain := ⟨y,tr x.val x.property y hy⟩
      exact (mem z A).mp (h z ((mem z x).mpr hy))
  have sep : Sep_schema_d L := by
    intro n φ ρ A
    have ground : K₀.SatisfiesSentence (Axioms.Schema.separation φ) := by
      rw [Structure.satisfiesSentence_iff]
      intro f
      apply (Formula.satisfies_forallClosure_iff f (Axioms.Schema.separationCore φ)).mpr
      intro a
      exact (Axioms.Schema.separation_sat_iff_d ⟨a,f⟩ φ).mpr
        (mh_h_separation_l CM lim hK dst φ ⟨a,f⟩)
    have h := mh_collapse_sentence_l CM hw dst src map _ ground
    have s := (Structure.satisfiesSentence_iff _ _).mp h ρ.free
    exact (Axioms.Schema.separation_sat_iff_d ρ φ).mp
      ((Formula.satisfies_forallClosure_iff ρ.free (Axioms.Schema.separationCore φ)).mp s ρ.bound) A
  have enum (A : L.Domain) : ∃ ν t, L.IsOrdinal ν ∧ L.IsSetFunctionFromTo (kp_pair_l kp) t ν A ∧
      L.IsSetSurjectiveOnto (kp_pair_l kp) t ν A := by
    obtain_dep ⟨ν,t,ord,ff,onto⟩ := mh_collapse_enum_data_l CM hw lim wθ hK dst src map kp A
    exact ⟨ν,t,ord,fn0_function_l kp ff,onto⟩
  exact ⟨sep,power,enum⟩

end YesMetaZFC.SetTheory.Pmax
