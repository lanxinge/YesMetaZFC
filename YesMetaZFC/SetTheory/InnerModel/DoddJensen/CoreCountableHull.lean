import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullTrace

/-! # 外部可数参数的 K 凝聚定理

固定 κ 及以下的一切序数，容纳给定的集合 A 和整列 K 参数。坍塌后的每个元素
都在 K 中，且 A 的原像是可数个 K 中 κ 小集合的递增并。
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
variable {v A P : D.Domain} {F : M.Domain}

/-- 参数列可以不属于 K，只有各项必须落在 K 的同一个集合中。 -/
theoremₛ dj_countable_hull_l (inf : D.IsInfiniteCardinal J o v) (A : D.Domain) (fn : Fn0_d ω P.val F) :
    ∃ B j a, Lr_map_d k ω B j [] ∧ (∀ x, M.mem x B → Dj_core_d k ω x) ∧
      (∀ i, M.mem i v.val → Rd_entry_d i i j) ∧ Rd_entry_d v.val v.val j ∧
      Rd_entry_d a A.val j ∧ Dj_exhaust_d k ω v.val a ∧
      ∀ i f, Rd_entry_d i f F → ∃ g, Rd_entry_d g f j := by
  have ho := dj_core_omega_l Z hw
  have im := dj_core_inner_l Z ω
  obtainₛ r,rv := ⟪v ∪ {v}⟫ via W
  obtainₛ a,ar := ⟪r ∪ {A}⟫ via W
  obtainₛ L,pair := ⟪{a,P}⟫ via W
  have vr := (rv v).mpr (.inr rfl)
  have wr : D.mem o r := by
    rcases KP.ordinal_trichotomy_l l (ho.isOrdinal l) inf.1.1 with eq | ov | vo
    · exact (rv o).mpr (.inr eq)
    · exact (rv o).mpr (.inl ov)
    · exact (ZF.omega_not_le_finite_l J W ho v vo inf.2).elim
  have rt : D.TransitiveSet r := by
    intro x xr y yx
    apply (rv y).mpr
    exact .inl (((rv x).mp xr).elim (fun xv => inf.1.1.transitive x xv y yx) (fun eq => eq ▸ yx))
  have size := ZF.infinite_insert_l J W ho inf (ZF.infinite_insert_l J W ho inf
    (ZF.exists_inclusionInjection W J (fun _ h => h)) rv) ar
  obtain_dep ⟨V,d,S,m,lv,tv,closed,mdl,refl,_⟩ := dj_hull_layer_l C hw L []
  have trV : M.TransitiveSet V.val := image_transitive_l e im.full tv
  have trR : M.TransitiveSet r.val := image_transitive_l e im.full rt
  have av := tv L lv a ((pair a).mpr (.inl rfl))
  have pv := tv L lv P ((pair P).mpr (.inr rfl))
  have aa := (ar A).mpr (.inr rfl)
  obtain_dep ⟨X,xh,ax⟩ := dj_inner_hull_l C hw inf m (tv a av) size
  obtain_dep ⟨Y,H,Q,⟨b,T,sy,elem⟩,xy,hit,gn,inc,un,trace⟩ :=
    dj_inner_union_l C hw inf m (closed A (tv a av A aa)) xh (fn.mono_target_l (trV P.val pv))
  have dst := image_smem_l e im.inj im.full l k m
  obtain_dep ⟨B,U,j,c,R,tr,iso,bij,inv,src,map⟩ :=
    selem_collapse_l Z hw trV dst sy elem
  have rel x y u t (xu : Rd_entry_d x u j) (yt : Rd_entry_d y t j) : M.mem x y ↔ M.mem u t :=
    (iso.member u t x y ((inv u x).mp xu) ((inv t y).mp yt)).symm
  have ry : M.MemberSubset r.val Y := fun x hx =>
    xy x (ax x ((ar ⟨x,r.property.transitive_l Z hx⟩).mpr (.inl hx)))
  obtain_dep ⟨sub,fix⟩ := mem_embedding_fixed_l Z tr bij.1 rel trR
    (fun x hx => (bij.2 x (ry x hx)).imp fun _ h => h.2)
  have h := map.inner_map_l e im.inj im.full W Z (o := o) hw tv src m tr (sub ω wr) mdl
  obtain_dep ⟨u,_,ua⟩ := bij.2 A.val (xy A.val (ax A.val aa))
  exact ⟨B,j,u,h,dj_hull_recovery_l C hw tv src m map refl h,
    fun i iv => fix i (trR v.val vr i iv),fix v.val vr,ua,
    dj_hull_trace_l C hw tv src m map refl h bij (fix v.val vr) ua gn inc un trace,
    fun i f edge => (bij.2 f (hit i f edge)).imp fun _ h => h.2⟩

end YesMetaZFC.SetTheory.InnerModel
