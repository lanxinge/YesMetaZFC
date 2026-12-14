import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreHullCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.MeasureHullChainUnion
import YesMetaZFC.SetTheory.CountableDirected

/-! # 在 K 中逐次扩张初等壳

给定窗口 A，下一壳同时纳入一个新参数和上一壳在 A 上的迹。
每个壳都在 K 中选取，整个选择序列则允许来自背景。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Model.Forcing.Internal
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
set_predicate Dj_inner_hull_d / dj_inner_hull_m (ω κ d V S Y) in M using p, p.1, (kp_pair_l p) :=
  ⟪Dj_small_d(ω,κ,Y) ∧ ∃ b R, ssub_sat_l(d,b,V,S,Y,R) ∧ selem_sat_l(ω,d,b)⟫

variable (a : Extensional M) in
private set_predicate Dj_inner_step_d / dj_inner_step_m (A F i X Y) in M using a :=
  ⟪X ⊆ Y ∧ (∀ f, rd_entry0_sat_l(i,f,F) → f ∈ Y) ∧
    ∃ T ∈ Y, ∀ z, z ∈ T ↔ z ∈ A ∧ z ∈ X⟫

variable {v A V d S : D.Domain} (inf : D.IsInfiniteCardinal J o v)
  (m : Smem_d J d V S)
include inf m

theoremₛ dj_inner_hull_l {a : D.Domain} (av : D.MemberSubset a V)
    (small : D.CardinalLessOrEqual J a v) :
    ∃ Y, Dj_inner_hull_d k ω v.val d.val V.val S.val Y ∧ M.MemberSubset a.val Y := by
  have im := dj_core_inner_l Z ω
  have ho := dj_core_omega_l Z hw
  obtain_dep ⟨Y,b,T,sub,ay,sm,elem⟩ :=
    selem_hull_bound_l J (dj_core_zfc_l C hw) ho inf m.1 av small
  exact ⟨Y.val,⟨dj_core_small_l Z hw sm,b.val,T.val,image_ssub_l e im.inj im.full l k sub,
    (image_selem_iff_l e im.inj im.full W Z ho hw sub).mp elem⟩,
    (image_subset_iff_l e im.inj im.full).mpr ay⟩

variable (closed : ∀ y, D.MemberSubset y A → D.mem y V)
include closed

private theoremₛ dj_inner_step_l {X : M.Domain} {f : D.Domain}
    (h : Dj_inner_hull_d k ω v.val d.val V.val S.val X) (fv : D.mem f V) :
    ∃ Y, Dj_inner_hull_d k ω v.val d.val V.val S.val Y ∧ M.MemberSubset X Y ∧ M.mem f.val Y ∧
      ∃ T, M.mem T Y ∧ ∀ z, M.mem z T ↔ M.mem z A.val ∧ M.mem z X := by
  have ho := dj_core_omega_l Z hw
  obtain_dep ⟨small,b,R,sub,_⟩ := h
  let x : D.Domain := ⟨X,small.1⟩
  obtainₛ T, cut := ⟪z ∈ A | z ∈ x⟫ via W
  have tv := closed T (fun z hz => ((cut z).mp hz).1)
  obtainₛ P, xp := ⟪x ∪ {f}⟫ via W
  obtainₛ Q, pq := ⟪P ∪ {T}⟫ via W
  have pv : D.MemberSubset P V := fun z h => ((xp z).mp h).elim (sub.subset z.val) (fun eq => eq.symm ▸ fv)
  have qv : D.MemberSubset Q V := fun z h => ((pq z).mp h).elim (pv z) (fun eq => eq.symm ▸ tv)
  have sm := ZF.infinite_insert_l J W ho inf (ZF.infinite_insert_l J W ho inf
    (dj_small_core_l Z hw (a := x) (d := v) small) xp) pq
  obtain_dep ⟨Y,hy,qy⟩ := dj_inner_hull_l C hw inf m qv sm
  have into (z : D.Domain) (zp : D.mem z P) := qy z.val ((pq z).mpr (.inl zp))
  refine ⟨Y,hy,fun z zx => into ⟨z,small.1.transitive_l Z zx⟩ ((xp _).mpr (.inl zx)),
    into f ((xp f).mpr (.inr rfl)),T.val,qy T.val ((pq T).mpr (.inr rfl)),fun z => ⟨?_,?_⟩⟩
  · intro zt
    exact (cut ⟨z,T.property.transitive_l Z zt⟩).mp zt
  · intro hz
    exact (cut ⟨z,A.property.transitive_l Z hz.1⟩).mpr hz

/-- 壳链容纳外部给定的整列参数。每一个迹都是后一壳的元素。 -/
theoremₛ dj_inner_chain_l {X F : M.Domain} (h : Dj_inner_hull_d k ω v.val d.val V.val S.val X)
    (fn : Fn0_d ω V.val F) :
    ∃ H P, M.IsSetFunctionFromTo I H ω P ∧ Cc_increasing_d I H ∧
      (∀ Y, M.mem Y P → Dj_inner_hull_d k ω v.val d.val V.val S.val Y) ∧
      (∃ n, (∀ x, ¬ M.mem x n) ∧ Rd_entry_d n X H) ∧
      ∀ i j Y U, M.SuccessorOf j i → Rd_entry_d i Y H → Rd_entry_d j U H →
        (∀ f, Rd_entry_d i f F → M.mem f U) ∧ ∃ T, M.mem T U ∧ ∀ z, M.mem z T ↔ M.mem z A.val ∧ M.mem z Y := by
  let V₀ := V.val
  obtainₛ L, power := ⟪𝒫(V₀)⟫
  obtainₛ P, choose := ⟪Y ∈ L | Dj_inner_hull_d(ω,⌜v.val⌝ₛ,⌜d.val⌝ₛ,⌜V.val⌝ₛ,⌜S.val⌝ₛ,Y)⟫
  have read Y : M.mem Y P ↔ Dj_inner_hull_d k ω v.val d.val V.val S.val Y := by
    refine (choose Y).trans ⟨And.right,fun q => ⟨(power Y).mpr ?_,q⟩⟩
    obtain_dep ⟨_,_,_,sub,_⟩ := q
    exact sub.subset
  let φ : UnarySchema 4 := ⟨closedₛ dj_inner_step_m (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨Fin.cases F (fun _ => A.val),fun _ => F⟩
  have sat i Y U : φ.denote ((ρ.push i).push Y) U ↔ Dj_inner_step_d A.val F i Y U :=
    readₛ dj_inner_step_sat_l Z.1 ..
  obtain_dep ⟨H,gn,first,next⟩ := ZFC.indexed_choice_l I C φ ρ hw ((read X).mpr h) (by
    intro i Y iw yp
    obtain_dep ⟨f,fv,if'⟩ := fn.2.1 i iw
    let u : D.Domain := ⟨f,V.property.transitive_l Z fv⟩
    obtain_dep ⟨U,hu,yu,fu,cut⟩ := dj_inner_step_l C hw inf m closed (f := u) ((read Y).mp yp) fv
    exact ⟨U,(read U).mpr hu,(sat i Y U).mpr
      ⟨yu,fun g ig => (fn0_function_l k fn).1.2 i _ _ if' ig ▸ fu,cut⟩⟩)
  have step i j Y U s iy ju := (sat i Y U).mp (next i j Y U s iy ju)
  obtain_dep ⟨n,zero,_⟩ := hw.1.1
  exact ⟨H,P,gn,ZF.cc_increasing_of_successor_l I Z hw gn
    (fun i j Y U s iy ju => (step i j Y U s iy ju).1),fun Y => (read Y).mp,⟨n,zero,first n zero⟩,
    fun i j Y U s iy ju => (step i j Y U s iy ju).2⟩

end YesMetaZFC.SetTheory.InnerModel
