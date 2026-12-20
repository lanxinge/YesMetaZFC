import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveRead
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.MeasurePullback

/-! # 沿任意极限初段取程序壳的传递坍塌

β 是坍塌层中的测度序数，若不属于该层则恰为其高度。
c 按原来的指标记录各个临界点的坍塌像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n i l x y z A : M.Domain}

structure Dj_reduced_m {k : M.Models KP} (h : Dj_marked_m k ω η B d X U θ T V W Y P n)
    (l : M.Domain) where
  A : M.Domain
  R : M.Domain
  D : M.Domain
  b : M.Domain
  e : M.Domain
  β : M.Domain
  c : M.Domain
  limit : M.IsLimitOrdinal l
  length : M.MemberSubset l θ
  span : Ra_mspan_d W P n h.s h.q h.r.N l A
  index : M.IsOrdinal b
  layer : Ja_value_d D b R
  bound : M.MemberSubset b h.t.a
  embedding : Spred_s1_emb_d (kp_pair_l k) R D W h.t.V e
  onto : M.IsSetBijectionFromTo (kp_pair_l k) e R A
  fixed : ∀ x, M.mem x h.s → Rd_entry_d x x e
  ordinal : M.IsOrdinal β
  tall : M.MemberSubset β R
  cut : ∀ ⦃x y⦄, Rd_entry_d x y e → (M.mem x β ↔ M.mem y θ)
  column : Fn0_d l β c
  point : ∀ ⦃i x z⦄, Rd_entry_d i x c → Rd_entry_d i z h.r.N → Rd_entry_d x z e

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (h : Dj_marked_m k ω η B d X U θ T V W Y P n)
include h

theoremₛ Dj_marked_m.cutoff_l (a : Ra_mspan_d W P n h.s h.q h.r.N i A)
    (iz : Rd_entry_d i z h.r.N) (xa : M.mem x A) (xt : M.mem x θ) : M.mem x z := by
  obtain_dep ⟨D,dv,tail⟩ := (h.r.stage_l Z).tails x xt
  obtain_dep ⟨u,_,ud,zu,m,fix,_⟩ := h.fresh_l Z a iz dv
  obtain_dep ⟨_,_,_,_,src,dst,f⟩ := m.graph
  exact (f.mem_l k src dst (fix x xa) zu).mpr (tail u ud)

theoremₛ Dj_marked_m.reduce_l (lim : M.IsLimitOrdinal l) (lt : M.MemberSubset l θ) :
    Nonempty (Dj_reduced_m h l) := by
  obtain_dep ⟨A,a⟩ := h.span_l Z l
  let t := h.t
  have sw := a.2.1.skolem_l Z t h.degree (fun x xw => a.1.1 _ (h.naturals_l Z x xw))
  obtain_dep ⟨_,_,sub⟩ := smdl_substructure_l I Z t.model.1 sw.1 ⟨h.q,a.1.2.1⟩
  have elem := sw.elementary_l Z t.omega t.old t.layer t.rank t.order t.model (fun _ _ => Iff.rfl)
    a.1.2.1 sub
  obtain_dep ⟨R,D,F,e,b,ob,lr,ba,iso,emb,bij,inv,_⟩ := ra_sigma1_hull_collapse_l Z t.omega
    t.old t.layer t.model sub elem
  have tr := ja_value_trans_l K lr
  have fixed x (xs : M.mem x h.s) : Rd_entry_d x x e := by
    obtain_dep ⟨y,_,xy⟩ := iso.function.2.1 x (a.1.1 _ xs)
    have eq := mc_fixed_transitive_l K h.mark.ordinal.transitive a.1.1 xs (iso.toMc_map_d.canonical_l K tr xy)
    exact (inv x x).mpr (eq.symm ▸ xy)
  obtainₛ β,read := ⟪x ∈ R | ∃ y ∈ θ, rd_entry0_sat_l(x,y,e)⟫
  have tall : M.MemberSubset β R := fun x xb => ((read x).mp xb).1
  have cut {x y} (xy : Rd_entry_d x y e) : M.mem x β ↔ M.mem y θ := by
    refine ⟨fun xb => ?_,fun yt => (read x).mpr ⟨bij.1.1.input_mem_of_pairMember xy,y,yt,xy⟩⟩
    obtain_dep ⟨_,u,ut,xu⟩ := (read x).mp xb
    exact bij.1.1.1.2 _ _ _ xu xy ▸ ut
  have ord : M.IsOrdinal β := by
    obtain_dep ⟨_,_,_,_,src,dst,f⟩ := emb
    have m := f.s0_l I
    apply KP.ordinal_of_transitive_l k
    · intro x xb z zx
      obtain_dep ⟨y,_,xy⟩ := m.inject.1.2.2 x (tall x xb)
      obtain_dep ⟨u,_,zu⟩ := m.inject.1.2.2 z (tr x (tall x xb) z zx)
      exact (cut zu).mpr (t.ordinal.transitive _ ((cut xy).mp xb) _ ((m.mem_l k src dst zu xy).mp zx))
    · intro x xb
      obtain_dep ⟨y,_,xy⟩ := m.inject.1.2.2 x (tall x xb)
      exact (m.ordinal_l k src dst tr (t.base_l Z).trans xy).mpr (t.ordinal.mem ((cut xy).mp xb))
  let N := h.r.N
  obtainₛ (point) c,fn,get := ⟪i ∈ l ↦ x ∈ β | ∃ z, rd_entry0_sat_l(i,z,N) ∧ rd_entry0_sat_l(x,z,e)⟫ using I
  case value =>
    intro i il
    obtain_dep ⟨z,zt,iz⟩ := h.r.column.2.1 i (lt i il)
    obtain_dep ⟨x,_,xz⟩ := bij.2 z (a.1.2.2 i il z iz)
    refine ⟨x,(cut xz).mpr zt,⟨z,iz,xz⟩,?_⟩
    rintro y ⟨u,iu,yu⟩
    exact bij.1.2 x y z xz ((fn0_function_l k h.r.column).1.2 _ _ _ iu iz ▸ yu)
  refine ⟨A,R,D,b,e,β,c,lim,lt,a,ob,lr,ba,emb,bij,fixed,ord,tall,@cut,fn0_of_function_l k fn,?_⟩
  intro i x z ix iz
  obtain_dep ⟨_,u,iu,xu⟩ := (get i x).mp ix
  exact (fn0_function_l k h.r.column).1.2 _ _ _ iu iz ▸ xu

end YesMetaZFC.SetTheory.InnerModel
