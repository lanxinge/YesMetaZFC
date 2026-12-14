import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverSkolemBound
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPartHit

/-! # 生成壳的像不能恢复全部首次失去覆盖的图

使用真实 Σ₁ 图的逆像闭性。只把外部小的种子像包进 K 中的集合，
不假设 m 本身属于 K，不假设它满射，也不要求两个测度相同。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {ω μ κ δ τ η B j A a X U R c L b Y V d N m s p : M.Domain}
  {Φ : List Lr_formula} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
  (oa : M.IsOrdinal a) (lx : Ja_value_d R a X)
  (ob : M.IsOrdinal b) (ly : Ja_value_d V b Y) (cv : Dj_core_d k ω V)
  (src : Spred_d I c X R L) (dst : Spred_d I d Y V N)
  (f : Spred_s1map_d I c L d N m src.1 dst.1)
  (cut : Ra_cut_d U X R) (gen : Ra_generated_d k ω U X s p)
include hw inf oa lx ob ly cv src dst f cut gen

theoremₛ Ra_generated_d.image_bound_l {T} (ct : Dj_core_d k ω T)
    (small : M.CardinalLessOrEqual I T μ)
    (seed : ∀ x, M.mem x s → ∀ y, Rd_entry_d x y m → M.mem y T) :
    ∃ H, Dj_core_d k ω H ∧ M.CardinalLessOrEqual I H μ ∧ M.MemberSubset H Y ∧
      ∀ x y, Rd_entry_d x y m → M.mem y H := by
  obtain_dep ⟨R',γ,P,G,cut',og,order,add,hull⟩ := gen
  obtain rfl := ra_cut_unique_l Z.1 cut' cut
  have fn := f.inject.1
  obtain_dep ⟨q,qy,pq⟩ := fn.2.2 p (hull.1 p ((add p).mpr (.inr rfl)))
  obtain_dep ⟨β,S,H,ord,order',ch,sz,close,qh,all⟩ :=
    dj_skolem_cover_l C hw inf cv ob ly ct small qy
  obtainₛ W,sep := ⟪x ∈ X | ∃ y ∈ H, rd_entry0_sat_l(x,y,m)⟫
  have pre x : M.mem x W ↔ ∃ y, M.mem y H ∧ Rd_entry_d x y m :=
    (sep x).trans ⟨And.right,fun h => h.elim fun y hy =>
      ⟨fn.input_mem_of_pairMember hy.2,y,hy⟩⟩
  have inside : M.MemberSubset G W := by
    intro x xg
    apply (pre x).mpr
    rcases (add x).mp xg with xs | rfl
    · obtain_dep ⟨y,yy,xy⟩ := fn.2.2 x (hull.1 x xg)
      exact ⟨y,all y yy (seed x xs y xy),xy⟩
    exact ⟨q,qh,pq⟩
  have back := close.preimage_l Z hw oa lx ob ly og order ord order' src dst f pre
  refine ⟨H,ch,sz,close.1,fun x y xy => ?_⟩
  obtain_dep ⟨z,zh,xz⟩ := (pre x).mp (hull.2.2 W inside back x (fn.input_mem_of_pairMember xy))
  exact fn.1.2 x z y xz xy ▸ zh

theoremₛ Dj_lift_d.no_generated_hit_l
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (bound : Dj_hit_d k ω μ j s)
    (early : ∀ x, M.mem x s → ∀ y, Rd_entry_d x y m → Rd_entry_d x y j)
    (recover : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j → ∃ z, Rd_entry_d z y m) :
    False := by
  obtain_dep ⟨T,ct,small,all⟩ := bound
  obtain_dep ⟨H,ch,sz,_,hit⟩ := gen.image_bound_l C hw inf oa lx ob ly cv src dst f cut ct small
    (fun x xs y xy => all x xs y (early x xs y xy))
  refine g.large ⟨H,ch,sz,fun x xe y xy => ?_⟩
  obtain_dep ⟨z,zy⟩ := recover x xe y xy
  exact hit z y zy

theoremₛ Dj_lift_d.no_generated_l
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ)
    (se : M.mem s η)
    (early : ∀ x, M.mem x s → ∀ y, Rd_entry_d x y m → Rd_entry_d x y j)
    (recover : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j → ∃ z, Rd_entry_d z y m) :
    False := g.no_generated_hit_l C hw inf oa lx ob ly cv src dst f cut gen (g.small s se) early recover

theoremₛ Dj_lift_d.no_generated_trace_l
    (g : Dj_lift_d k ω μ δ κ τ η B j A Φ) (se : M.mem s η)
    (same : ∀ x, M.mem x η → ∀ y, Rd_entry_d x y j → Rd_entry_d x y m) : False := by
  refine g.no_generated_l C hw inf oa lx ob ly cv src dst f cut gen se ?_
    (fun x xe y xy => ⟨x,same x xe y xy⟩)
  intro x xs y xy
  have xe := g.height.transitive s se x xs
  obtain_dep ⟨z,xz⟩ := g.toLr_map_d.value_l (g.subLevel x (g.transLevel η g.index x xe))
  exact f.inject.1.1.2 x z y (same x xe z xz) xy ▸ xz

theoremₛ Dj_reduction_d.no_generated_part_l {Q U' S P E F T}
    (hd : M.IsHartogsNumber I δ μ) (bad : Dj_failure_d k ω μ τ T)
    (g : Dj_reduction_d Z hw hd.1 bad.ordinal μ κ η B j A Q U' S P E F Φ)
    (se : M.mem s E)
    (same : ∀ x, M.mem x E → ∀ y, Rd_entry_d x y j → Rd_entry_d x y m) : False := by
  refine g.toDj_lift_d.no_generated_hit_l C hw inf oa lx ob ly cv src dst f cut gen
    (g.part_hit_l C hw inf hd bad se) ?_
    (fun x xe y xy => ⟨x,same x (((g.part_height_l C hw inf hd bad x).mp xe).1) y xy⟩)
  intro x xs y xy
  have xe := g.sourceTrans s se x xs
  obtain_dep ⟨z,xz⟩ := g.toLr_map_d.value_l (g.subLevel _ (g.subPart _ xe))
  exact f.inject.1.1.2 x z y (same x xe z xz) xy ▸ xz

end YesMetaZFC.SetTheory.InnerModel
