import YesMetaZFC.SetTheory.LargeCardinal.Extender.ReflectionBound
import YesMetaZFC.SetTheory.Card.CountableUnion

/-! # 共同载体与其高度等势
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y R d f i x a δ A t h H D μ C T ρ θ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 各个遗传大小截面由更高的后继层包住，而整个后继层本身仍是
载体的一个元素。用 δ 个这种小集合覆盖 C。δ 无需是背景基数。 -/
theoremₛ Ek_tower_d.enumeration_l (tower : Ek_tower_d ω δ C) :
    M.Equinumerous I δ C := by
  have od := tower.limit.1
  haveₛ⟨μ,⟨card,eq⟩,_⟩ := ZF.ordinalCardinal_existsUnique Z I od
  haveₛ⟨_,bij⟩ := eq
  haveₛ⟨_,inv⟩ := ZF.exists_inverseBijection Z I bij
  obtainₛ _,inc := ⟪ω ↪ δ⟫ using I via tower.omega.subset_limitOrdinal k tower.limit
  have inf : M.IsInfiniteCardinal I ω μ := ⟨card,ZF.exists_compositionInjection Z I inc inv.1⟩
  let φ : BinarySchema 1 := {code := closedₛ set! (x i C) ⟪⌜ra_hered_m⌝ₚ(i,C,x)⟫}
  let ρ := envₛ[C]
  have sat i x : φ.denote ρ i x ↔ Ra_hered_d i C x := readₛ ra_hered_sat_l Z.1 ..
  have fibers i (id' : M.mem i δ) D (cut : ∀ x, M.mem x D ↔ M.mem x C ∧ φ.denote ρ i x) :
      M.CardinalLessOrEqual I D δ := by
    haveₛ⟨d,_,H,level,lt,_⟩ := tower.above_l k id'
    have sub : M.MemberSubset D H := by
      intro x xd
      haveₛ⟨T,tc,tr,xt,f,fc,inj⟩ := (sat _ _).mp ((cut _).mp xd).2
      have num := (co_inj0_iff_l k).mp inj
      exact (level.hereditary _).mpr ⟨T,tc,tr,xt,f,fc,(co_inj0_iff_l k).mpr
        ⟨num.1.mono_target_l I (level.index.2.1.transitive _ lt),num.2⟩⟩
    haveₛ⟨a,ad,_,ha⟩ := tower.small_l Z level.mem
    obtainₛ _,dh := ⟪D ↪ H⟫ using I via sub
    exact ZF.exists_compositionInjection Z I dh ⟨ha.1.mono_target_l I (od.transitive _ ad),ha.2⟩
  have cover x (xc : M.mem x C) : ∃ i, M.mem i δ ∧ φ.denote ρ i x := by
    haveₛ⟨d,_,_,level,xh⟩ := tower.cover _ xc
    exact ⟨d,(tower.height _).mpr ⟨level.index.1,level.index.2.1⟩,
      (sat _ _).mpr ((level.hereditary _).mp xh)⟩
  obtainₛ D,sq := ⟪δ ×ₖ δ⟫
  have self : M.CardinalLessOrEqual I δ δ := ZF.exists_inclusionInjection Z I (fun _ h => h)
  haveₛ⟨_,cd⟩ := ZFC.cover_bound_l I CM φ ρ self sq fibers cover
  haveₛ⟨_,dm⟩ := ZF.infinite_product_l I Z tower.omega inf ⟨_,inv.1⟩ ⟨_,inv.1⟩ sq
  haveₛ⟨_,cm⟩ := ZF.exists_compositionInjection Z I cd dm
  exact ZF.equinumerous_of_cardinalLessOrEqual Z I
    (ZF.exists_inclusionInjection Z I fun _ h => ((tower.height _).mp h).1)
    (ZF.exists_compositionInjection Z I cm bij.1)

/-- 把共同载体本身用 δ 上的一个关系表示。对这个关系的相对层级，
每个超过 δ 的背景基数都已经足够高。 -/
theoremₛ Ek_tower_d.presentation_l (tower : Ek_tower_d ω δ C) :
    ∃ R f, M.IsSetRelationOn I R δ ∧ Wc_map_d δ R C f ∧
      (Im_woodin_d Z ∨ ∀ θ Y, M.mem δ θ → M.IsCardinal I θ → InnerModel.Ja_value_d R θ Y →
        ∃ A, M.mem A Y ∧ (∀ t, M.mem t A → Eg_tuple_d ω δ t) ∧ ¬ Ek_check_d ω δ C A) := by
  haveₛ⟨f,bij⟩ := tower.enumeration_l CM
  haveₛ⟨R,rel,code⟩ := wc_pullback_l Z tower.transitive bij
  have hc := ja_relation_decode_l Z tower.limit.1 rel code
  refine ⟨R,f,rel,code,?_⟩
  by_cases wd : Im_woodin_d Z
  · exact .inl wd
  exact .inr fun _ _ dt card ly => (tower.bounded_failure_l Z hc dt card dt rel ly).resolve_left wd

end YesMetaZFC.SetTheory.LargeCardinal
