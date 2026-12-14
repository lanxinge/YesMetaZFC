import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageHigh

/-! # E 的内部编号与相对首缺口的遗传片段

直接在 K 的 Hτ 内为其成员选传递容器和有界单射，两者都是同一 Hτ 的元素。
只反射一个有界公式。这里不预设 τ 正则，也不用 E 是模型。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ δ τ κ η B j A Q U S P E F X V T R : M.Domain}
  {Φ : List Lr_formula}
variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
variable (inf : M.IsInfiniteCardinal I ω μ) (hd : M.IsHartogsNumber I δ μ)
  (bad : Dj_failure_d k ω μ τ T)
  (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U S P E F Φ)
include hw inf hd bad g


local_alias "t" => (⟨τ,dj_core_ordinal_l Z τ bad.ordinal⟩ : D.Domain)
local_alias "d" => (⟨δ,dj_core_ordinal_l Z δ hd.1⟩ : D.Domain)

private set_predicate Dj_sized_in_d / dj_sized_in_m (z X η) in M using (Extensional M) :=
  ⟪∃ T ∈ X, z ∈ T ∧ Formula.satisfies_isTransitive_iff(T) ∧
    ∃ b ∈ η, ∃ f ∈ X, co_inj0_sat_l(T,b,f)⟫

theoremₛ Dj_reduction_d.part_inside_l {x} (xe : M.mem x E) :
    ∃ T f b, M.mem T E ∧ M.mem f E ∧ M.mem b η ∧ M.TransitiveSet T ∧
      M.mem x T ∧ M.IsSetInjectionFromTo I f T b := by
  have im := dj_core_inner_l Z ω
  have m := g.toLr_map_d
  have ct := bad.cardinal_l Z hw inf.1.1
  obtain_dep ⟨_,_,_,_,lim,dt,_⟩ := g.slice
  have lt := (KP.kp_limit_image_l l k Subtype.val im.inj im.full (a := t)).mpr lim
  obtainₛ w,wo := ⟪ωₛ[D]⟫ via W
  have eq := KP.kp_omega_image_eq_l l k Subtype.val im.inj im.full wo hw
  have wd := (hd.2 ω (hw.isOrdinal k)).mpr inf.2
  have ow : D.mem w d := Eq.mpr (congrArg (fun u => M.mem u δ) eq) wd
  obtain_dep ⟨H,hh⟩ := ZF.h_exists_l J W ct
  have same : F = H.val := Z.1.eq_of_same_members _ _ fun x =>
    (g.targetPart x).trans (dj_region_l Z hw hh x).symm
  obtain_dep ⟨y,xy⟩ := m.value_l (m.trans E (m.src_l g.part) x xe)
  have yh : M.mem y H.val := same ▸ (m.mem_l Z hw xy g.part).mp xe
  let v : D.Domain := ⟨y,H.property.transitive_l Z yh⟩
  obtain_dep ⟨L,b,tc,bt,f,num⟩ := (hh v).mp yh
  have lh := (hh L).mpr (ZF.hmem_of_subset_l J W lt tc.1 (D := L) (fun _ h => h) bt ⟨f,num⟩)
  obtainₛ Q',sq := ⟪L ×ₖ b⟫ via l
  have ph := ZF.h_product_limit_l W wo lt (ct.1.transitive d dt w ow) hh lh
    (ZF.h_ordinal_l J W lt hh bt) sq
  have fh := ZF.h_subsets_l J W lt hh ph f (fun p hp => (sq p).mpr ((fn0_of_function_l l num.1).1 p hp))
  have target : Dj_sized_in_d y H.val τ := ⟨L.val,lh,tc.2.1,
    image_transitive_l (M := D) (N := M) Subtype.val im.full tc.1,b.val,bt,f.val,fh,
    (co_inj0_iff_l k).mpr (KP.kp_injection_image_l l k Subtype.val im.inj im.full num)⟩
  let φ := dj_sized_in_m (.newest : Term 3) (.bound 1) (.bound 2)
  let ρ (x L i : M.Domain) : Env M 3 := ⟨Fin.cases x (Fin.cases L (fun _ => i)),fun _ => x⟩
  have sat x L i : Formula.satisfies (ρ x L i) φ ↔ Dj_sized_in_d x L i := dj_sized_in_sat_l Z.1 ..
  have refl := m.delta_l Z hw φ (by simp -implicitDefEqProofs [φ])
    (.existsMem _ (.conj (.mem ..) (.conj (Formula.isTransitive_delta0 _)
      (.existsMem _ (.existsMem _ (co_inj0_delta_l ..))))))
    (ρ x E η) (ρ y F τ) (Fin.cases xy (Fin.cases g.part (fun _ => g.image)))
  obtain_dep ⟨T',te,xt,tr,u,ue,h,he,inj⟩ := (sat x E η).mp
    (refl.mpr ((sat y F τ).mpr (same.symm ▸ target)))
  exact ⟨T',h,u,te,he,ue,tr,xt,(co_inj0_iff_l k).mp inj⟩

theoremₛ Dj_reduction_d.floor_region_l {a H Y}
    (gap : Ra_first_gap_d R η E a H Y) (sub : M.MemberSubset E H) (x : M.Domain) :
    M.mem x E ↔ ∃ T f b, M.mem T H ∧ M.mem f H ∧ M.mem b η ∧ M.TransitiveSet T ∧
      M.mem x T ∧ M.IsSetInjectionFromTo I f T b := by
  constructor
  · intro xe
    obtain_dep ⟨L,f,b,le,fe,be,tr,xl,inj⟩ := g.part_inside_l C hw inf hd bad xe
    exact ⟨L,f,b,sub L le,sub f fe,be,tr,xl,inj⟩
  · rintro ⟨L,f,b,lh,fh,be,tr,xl,inj⟩
    exact g.sourceTrans L (g.floor_small_l C hw inf hd bad gap be tr lh fh inj) x xl

end YesMetaZFC.SetTheory.InnerModel
