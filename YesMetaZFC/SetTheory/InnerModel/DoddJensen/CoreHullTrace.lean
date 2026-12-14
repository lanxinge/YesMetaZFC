import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullUnion

/-! # 沿逆坍塌图回拉可数列

每个迹在并中有唯一原像。把这些原像排成递增序列，而不要求整列属于 K。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B j c R : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)
include hw

variable (p : M.Models KP) in
set_predicate Dj_exhaust_d / dj_exhaust_m (ω κ a) in M using p, p.1, (kp_pair_l p) :=
  ⟪∃ G L, Fn0_d(ω,L,G) ∧ cc_increasing_sat_l(G) ∧ cc_union_sat_l(G,a) ∧
    ∀ i t, rd_entry0_sat_l(i,t,G) → Dj_small_d(ω,κ,t)⟫

private set_predicate Dj_hull_part_d / dj_hull_part_m (A H j i t) in M :=
  ⟪∃ U T, rd_entry0_sat_l(i,U,H) ∧ rd_entry0_sat_l(t,T,j) ∧ (∀ z, z ∈ T ↔ z ∈ A ∧ z ∈ U)⟫


variable {v A V d S : D.Domain} {a Y H P : M.Domain}
  (tv : D.TransitiveSet V) (src : Smem_d I c B R) (dst : Smem_d J d V S)
  (map : Smap_d I ω c d.val B V.val j) (refl : Dj_hull_reflect_d V)
  (h : Lr_map_d k ω B j [])
  (bij : M.IsSetBijectionFromTo I j B Y)
  (fix : Rd_entry_d v.val v.val j) (aa : Rd_entry_d a A.val j)
  (fn : M.IsSetFunctionFromTo I H ω P) (inc : Cc_increasing_d I H) (un : Cc_union_d I H Y)
  (traces : ∀ i U, Rd_entry_d i U H → ∃ T, M.mem T Y ∧ Dj_small_d k ω v.val T ∧
    ∀ z, M.mem z T ↔ M.mem z A.val ∧ M.mem z U)
include tv src dst map refl h bij fix aa fn inc un traces

theoremₛ dj_hull_trace_l : Dj_exhaust_d k ω v.val a := by
  have eq {i U T L} (iu : Rd_entry_d i U H)
      (cl : ∀ z, M.mem z L ↔ M.mem z A.val ∧ M.mem z U)
      {t} (part : Dj_hull_part_d A.val H j i t) (tt : Rd_entry_d t T j) : L = T := by
    obtain_dep ⟨Q,K,iq,tk,cut⟩ := part
    obtain rfl := fn.1.2 _ _ _ iu iq
    obtain rfl := h.unique_l tt tk
    exact Z.1.eq_of_same_members _ _ fun z => (cl z).trans (cut z).symm
  obtainₛ G,gn,read := ⟪i ∈ ω ↦ t ∈ B | Dj_hull_part_d(⌜A.val⌝ₛ,H,j,i,t)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨U,_,iu⟩ := fn.2.2 i iw
    obtain_dep ⟨T,ty,_,cut⟩ := traces i U iu
    obtain_dep ⟨t,_,tt⟩ := bij.2 T ty
    exact ⟨t,U,T,iu,tt,cut⟩
  case unique =>
    rintro i _ t s ⟨U,T,iu,tt,cut⟩ ps
    obtain_dep ⟨L,sl⟩ := h.value_l (ps.elim fun _ p => p.elim fun _ q => h.src_l q.2.1)
    exact h.inj_l (eq iu cut ps sl ▸ tt) sl
  case bound =>
    rintro _ _ _ ⟨_,_,_,tt,_⟩
    exact h.src_l tt
  have atPart {i t U} (iu : Rd_entry_d i U H) (it : Rd_entry_d i t G)
      {x X} (xx : Rd_entry_d x X j) : M.mem x t ↔ M.mem x a ∧ M.mem X U := by
    obtain_dep ⟨_,Q,T,iq,tt,cut⟩ := (read i t).mp it
    obtain rfl := fn.1.2 i _ _ iu iq
    exact (h.mem_l Z hw xx tt).trans ((cut X).trans (and_congr_left fun _ => (h.mem_l Z hw xx aa).symm))
  refine ⟨G,B,fn0_of_function_l k gn,?_,?_,?_⟩
  · intro i l t s il it ls x xt
    obtain_dep ⟨U,_,iu⟩ := fn.2.2 i (gn.input_mem_of_pairMember it)
    obtain_dep ⟨Q,_,lq⟩ := fn.2.2 l (gn.input_mem_of_pairMember ls)
    obtain_dep ⟨X,xx⟩ := h.value_l (h.trans t (gn.output_mem_of_pairMember it) x xt)
    obtain ⟨xa,xu⟩ := (atPart iu it xx).mp xt
    exact (atPart lq ls xx).mpr ⟨xa,inc i l U Q il iu lq X xu⟩
  · intro x
    constructor
    · intro xa
      obtain_dep ⟨X,xy,xx⟩ := bij.1.1.2.2 x (h.trans a (h.src_l aa) x xa)
      obtain_dep ⟨i,U,iu,xu⟩ := (un X).mp xy
      obtain_dep ⟨t,_,it⟩ := gn.2.2 i (fn.input_mem_of_pairMember iu)
      exact ⟨i,t,it,(atPart iu it xx).mpr ⟨xa,xu⟩⟩
    · rintro ⟨i,t,it,xt⟩
      obtain_dep ⟨U,_,iu⟩ := fn.2.2 i (gn.input_mem_of_pairMember it)
      obtain_dep ⟨X,xx⟩ := h.value_l (h.trans t (gn.output_mem_of_pairMember it) x xt)
      exact ((atPart iu it xx).mp xt).1
  intro i t it
  obtain_dep ⟨U,_,iu⟩ := fn.2.2 i (gn.input_mem_of_pairMember it)
  obtain_dep ⟨T,_,sm,cut⟩ := traces i U iu
  obtain_dep ⟨L,tl⟩ := h.value_l (gn.output_mem_of_pairMember it)
  obtain rfl := eq iu cut ((read i t).mp it).2 tl
  let u : D.Domain := ⟨T,sm.1⟩
  exact dj_hull_size_l C hw tv src dst map refl h (y := u) (b := v) tl fix
    (dj_small_core_l Z hw (a := u) (d := v) sm)

end YesMetaZFC.SetTheory.InnerModel
