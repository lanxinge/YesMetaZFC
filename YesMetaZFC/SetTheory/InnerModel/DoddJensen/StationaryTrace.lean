import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreStationary
import YesMetaZFC.SetTheory.Ideal.EarlySegments

/-! # 从列的平稳定值恢复整个 K 小族的测度迹

按一个 K 内单射排列行。若没有一行能分裂 S，在对角闭无界集上，
每个早于当前点的行都读出最终答案。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω δ S U P e : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
local_alias "D" => dj_core_model_l Z ω
variable (hw : M.IsOmega ω)
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
open Ideal
variable (wd : M.mem ω δ) (reg : M.IsRegularCardinal I δ) (stat : Oc_stationary_d δ S)
  (u : Oc_slice_d δ S U)
include hw wd reg stat u

variable (a : Extensional M) in
private set_predicate Dj_consistent_d / dj_consistent_m (δ S U T f i D) in M using a :=
  ⟪Oc_club_d(δ,D) ∧ ∀ X ∈ T, X ⊆ δ → rd_entry0_sat_l(X,i,f) →
    ∀ α ∈ S, α ∈ D → (X ∈ U ↔ α ∈ X)⟫

variable {T f : M.Domain} (ct : Dj_core_d k ω T) (inj : M.IsSetInjectionFromTo I f T δ)
  (no : ∀ A, Dj_core_d k ω A → ¬ Oc_splits_d δ S A)
include ct inj no

omit stat in
theoremₛ dj_consistent_l :
    ∃ H, Oc_club_d δ H ∧ ∀ α, M.mem α S → M.mem α H →
      ∀ X i, M.mem i α → M.MemberSubset X δ → Rd_entry_d X i f → (M.mem X U ↔ M.mem α X) := by
  obtainₛ L, pow := ⟪𝒫(δ)⟫
  let φ : BinarySchema 5 := ⟨closedₛ dj_consistent_m (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let ρ : Env M 5 := ⟨fun i => [δ,S,U,T,f].get i,fun _ => T⟩
  have read i A : φ.denote ρ i A ↔ Dj_consistent_d δ S U T f i A :=
    readₛ dj_consistent_sat_l Z.1 ..
  obtain_dep ⟨g,fg,pick⟩ := ZFC.uniformize_formula_l I C φ ρ (X := δ) (Y := L) (by
    intro i _
    by_cases found : ∃ X, M.MemberSubset X δ ∧ Rd_entry_d X i f
    · obtain_dep ⟨X,xd,xi⟩ := found
      have cx := ct.transitive_l Z (inj.1.input_mem_of_pairMember xi)
      by_cases xu : M.mem X U
      · obtain_dep ⟨_,D,cd,hit⟩ := (u X).mp xu
        exact ⟨D,(pow D).mpr cd.1.1,(read i D).mpr ⟨cd,fun Y _ _ yi a ha ad =>
          inj.2 X Y i xi yi ▸ iff_of_true xu (hit a ha ad)⟩⟩
      · obtain_dep ⟨D,cd,avoid⟩ := (u.decide_l xd (no X cx)).resolve_left xu
        exact ⟨D,(pow D).mpr cd.1.1,(read i D).mpr ⟨cd,fun Y _ _ yi a ha ad =>
          inj.2 X Y i xi yi ▸ iff_of_false xu (avoid a ha ad)⟩⟩
    · exact ⟨δ,(pow δ).mpr (fun _ h => h),(read i δ).mpr ⟨oc_self_club_l reg.isLimitOrdinal,
        fun X _ xd xi => (found ⟨X,xd,xi⟩).elim⟩⟩)
  obtain_dep ⟨H,ch,diag⟩ := oc_diagonal_club_l I Z hw wd reg (fn0_of_function_l k fg)
    (fun i A ia => ((read i A).mp (pick i A ia)).1)
  refine ⟨H,ch,fun α ha ah X i ia xd xi => ?_⟩
  obtain_dep ⟨A,_,ii⟩ := fg.2.2 i (inj.1.output_mem_of_pairMember xi)
  exact ((read i A).mp (pick i A ii)).2 X (inj.1.input_mem_of_pairMember xi) xd xi α ha
    (((diag α).mp ah).2 i A ia ii)

variable (p : M.Models KP) in
/-- 在 α 以下出现的编号恰好足以列全 K 的 α 子集，允许在 α 以上任意延长。 -/
set_predicate Dj_early_d / dj_early_m (ω P e α) in M using p, p.1 :=
  ⟪∀ X, X ⊆ α → Dj_core_d(ω,X) → Oc_early_d(P,e,α,X)⟫

variable (a : Extensional M) in
private set_predicate Dj_col_d / dj_col_m (δ T f α i) in M using a :=
  ⟪∃ X ∈ T, X ⊆ δ ∧ rd_entry0_sat_l(X,i,f) ∧ α ∈ X⟫

variable (a : Extensional M) in
private set_predicate Dj_take_d / dj_take_m (δ f W X) in M using a :=
  ⟪X ⊆ δ ∧ ∃ i ∈ W, rd_entry0_sat_l(X,i,f)⟫

variable (pow : Dj_power_d k ω δ P) (num : M.IsSetInjectionFromTo I e P δ)
  (early : ∀ α, M.mem α S → Dj_early_d k ω P e α)
include pow num early
omit ct inj in
theoremₛ dj_stationary_amen_l : Dj_amen_d k ω δ U := by
  rintro T ⟨ct,f,cf,inj⟩
  obtain_dep ⟨H,ch,same⟩ := dj_consistent_l C hw wd reg u ct inj no
  obtainₛ A, part := ⟪α ∈ S | α ∈ H⟫
  have au := (u A).mpr ⟨fun α h => stat.1 α ((part α).mp h).1,H,ch,fun α h ah => (part α).mpr ⟨h,ah⟩⟩
  obtainₛ W, read := ⟪i ∈ δ | ∃ X ∈ T, X ⊆ δ ∧ rd_entry0_sat_l(X,i,f) ∧ X ∈ U⟫
  have cd := dj_core_ordinal_l Z (ω := ω) δ reg.isCardinal.1
  have wp : M.mem W P := by
    apply u.early_l C hw wd reg stat num (fun y yp => ((pow y).mp yp).1)
      (fun i iw => ((read i).mp iw).1) au
    intro α aa
    obtain ⟨ha,ah⟩ := (part α).mp aa
    have ca := cd.transitive_l Z (stat.1 α ha)
    let φ : Delta0UnarySchema 4 := {
      code := closedₛ dj_col_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
      delta0 := deltaₛ .existsMem _ (.conj (.atom ..) (.conj (rd_entry0_delta_l ..) (.mem ..))) }
    let ρ : Env M 4 := ⟨fun i => [δ,T,f,α].get i,fun _ => α⟩
    have sat i : φ.toUnarySchema.denote ρ i ↔ Dj_col_d δ T f α i := readₛ dj_col_sat_l Z.1 ..
    obtain_dep ⟨B,cb,sep⟩ := ca.sep_l Z hw φ ρ
      (Fin.cases cd (Fin.cases ct (Fin.cases cf (Fin.cases ca (fun i => i.elim0)))))
    obtain_dep ⟨y,yp,b,ba,yb,eq⟩ := early α ha B (fun i ib => ((sep i).mp ib).1) cb
    refine ⟨y,yp,b,ba,yb,fun i ia => Iff.trans ?_ (eq i ia)⟩
    constructor
    · intro iw
      obtain_dep ⟨_,X,xt,xd,xi,xu⟩ := (read i).mp iw
      exact (sep i).mpr ⟨ia,(sat i).mpr ⟨X,xt,xd,xi,(same α ha ah X i ia xd xi).mp xu⟩⟩
    · intro ib
      obtain_dep ⟨X,xt,xd,xi,ax⟩ := (sat i).mp ((sep i).mp ib).2
      exact (read i).mpr ⟨inj.1.output_mem_of_pairMember xi,X,xt,xd,xi,
        (same α ha ah X i ia xd xi).mpr ax⟩
  let φ : Delta0UnarySchema 3 := {
    code := closedₛ dj_take_m (.bound 1) (.bound 2) (.bound 3) .newest
    delta0 := deltaₛ .conj (.atom ..) (.existsMem _ (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases δ (Fin.cases f (fun _ => W)),fun _ => T⟩
  have sat X : φ.toUnarySchema.denote ρ X ↔ Dj_take_d δ f W X := readₛ dj_take_sat_l Z.1 ..
  obtain_dep ⟨V,cv,sep⟩ := ct.sep_l Z hw φ ρ (Fin.cases cd (Fin.cases cf (fun _ => ((pow W).mp wp).2)))
  refine ⟨V,cv,ra_cut_iff_l.mpr (fun X => (sep X).trans (and_congr_right fun xt => (sat X).trans ?_))⟩
  constructor
  · rintro ⟨_,i,iw,xi⟩
    obtain_dep ⟨_,Y,_,_,yi,yu⟩ := (read i).mp iw
    exact inj.2 Y X i yi xi ▸ yu
  · intro xu
    obtain_dep ⟨i,id,xi⟩ := inj.1.2.2 X xt
    have xd := ((u X).mp xu).1
    exact ⟨xd,i,(read i).mpr ⟨id,X,xt,xd,xi,xu⟩,xi⟩

omit ct inj no u in
/-- 只要 K 的全部初段可按早期编号读出，S 就有一个来自 K 的平稳分裂。 -/
theoremₛ dj_early_split_l (none : ¬ Im_measurable_d Z) :
    ∃ A, Dj_core_d k ω A ∧ Oc_splits_d δ S A := by
  obtain_dep ⟨V,hv⟩ := oc_slice_exists_l Z δ S
  apply Classical.byContradiction
  intro fail
  exact fail (dj_slice_split_l C hw wd reg stat hv none
    (dj_stationary_amen_l C hw wd reg stat hv (fun X cx sp => fail ⟨X,cx,sp⟩) pow num early))

end YesMetaZFC.SetTheory.InnerModel
