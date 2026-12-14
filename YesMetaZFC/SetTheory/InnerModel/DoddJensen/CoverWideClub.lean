import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverStageClub

/-! # 临界点上的 club 交

这里 κ 只是序数，未必是背景里的基数。用取壳给出的宽性先逐点
压住内部可数列选出的下一批界，再压住这些界的 ω 次迭代。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal Ideal
universe u
variable {M : Structure.{u}} {ω κ S F U : M.Domain}

variable (e : Extensional M) in
private set_predicate Dj_club_step_d / dj_club_step_m (F x y) in M using e :=
  ⟪x ∈ y ∧ ∀ i H, rd_entry0_sat_l(i,H,F) → ∃ z ∈ y, x ∈ z ∧ z ∈ H⟫

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (ok : M.IsOrdinal κ) (wide : Lr_wide_d ω κ)
include C hw ok wide

private theoremₛ dj_club_step_l (fn : Fn0_d ω S F)
    (club : ∀ i H, Rd_entry_d i H F → Oc_club_d κ H) {x} (xk : M.mem x κ) :
    ∃ y, M.mem y κ ∧ Dj_club_step_d F x y := by
  let ρ : Env M 2 := ⟨Fin.cases x (fun _ => F),fun _ => x⟩
  let φ : BinarySchema 2 := ⟨closedₛ .conj (.mem (.bound 2) .newest)
    (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (.mem (.bound 1) .newest)))⟩
  have read i z : φ.denote ρ i z ↔ M.mem x z ∧ ∃ H, Rd_entry_d i H F ∧ M.mem z H := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      Formula.satisfies_mem_iff, rd_entry0_sat_l k.1]
    rfl
  obtain_dep ⟨G,fg,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := κ) (by
    intro i iw
    obtain_dep ⟨H,_,ih⟩ := fn.2.1 i iw
    obtain_dep ⟨z,zh,xz⟩ := (club i H ih).2 x xk
    exact ⟨z,(club i H ih).1.1 z zh,(read i z).mpr ⟨xz,H,ih,zh⟩⟩)
  obtain_dep ⟨y,yk,bound⟩ := wide G (fn0_of_function_l k fg)
  refine ⟨y,yk,?_,?_⟩
  · obtain_dep ⟨i,_,iw⟩ := hw.1.1
    obtain_dep ⟨z,_,iz⟩ := fg.2.2 i iw
    exact (ok.mem yk).transitive z (bound i z iz) x ((read i z).mp (sel i z iz)).1
  · intro i H ih
    obtain_dep ⟨z,_,iz⟩ := fg.2.2 i (fn.bound_l ih).1
    obtain_dep ⟨xz,L,il,zl⟩ := (read i z).mp (sel i z iz)
    exact ⟨z,bound i z iz,xz,(fn0_function_l k fn).1.2 i L H il ih ▸ zl⟩

theoremₛ dj_wide_common_l (wk : M.mem ω κ) (fn : Fn0_d ω S F)
    (club : ∀ i H, Rd_entry_d i H F → Oc_club_d κ H) :
    ∃ a, M.mem a κ ∧ ∀ i H, Rd_entry_d i H F → M.mem a H := by
  let ρ : Env M 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : BinarySchema 1 := ⟨closedₛ dj_club_step_m (.bound 2) (.bound 1) .newest⟩
  have read x y : φ.denote ρ x y ↔ Dj_club_step_d F x y := by
    simp only [φ,schema_eval,dj_club_step_sat_l k.1]
    rfl
  obtain_dep ⟨G,fg,sel⟩ := ZFC.uniformize_formula_l I C φ ρ (X := κ) (Y := κ) fun x xk =>
    (dj_club_step_l C hw ok wide fn club xk).imp fun y h => ⟨h.1,(read x y).mpr h.2⟩
  obtain_dep ⟨g,hg,init,step⟩ := ZFC.iterate_l I Z hw fg wk
  obtainₛ ran, hr := ⟪ranₛ(g)⟫
  obtainₛ a, ha := ⟪⋃ran⟫
  obtain_dep ⟨b,bk,bound⟩ := wide g (fn0_of_function_l k hg)
  have ab : M.MemberSubset a b := by
    intro x xa
    obtain_dep ⟨y,yr,xy⟩ := (ha x).mp xa
    obtain_dep ⟨i,iy⟩ := (hr y).mp yr
    exact (ok.mem bk).transitive y (bound i y iy) x xy
  have ta : M.TransitiveSet a := by
    intro x xa z zx
    obtain_dep ⟨y,yr,xy⟩ := (ha x).mp xa
    obtain_dep ⟨i,iy⟩ := (hr y).mp yr
    exact (ha z).mpr ⟨y,yr,(ok.mem (hg.output_mem_of_pairMember iy)).transitive x xy z zx⟩
  have oa := Structure.IsOrdinal.of_transitive_subset (ok.mem bk) ab ta
  have ak := ordinal_down_l k oa ok ab bk
  have hit {x} (xr : M.mem x ran) (i H) (ih : Rd_entry_d i H F) :
      ∃ z, M.mem z a ∧ M.mem x z ∧ M.mem z H := by
    obtain_dep ⟨n,nx⟩ := (hr x).mp xr
    obtain_dep ⟨m,nm,mw⟩ := hw.1.2 n (hg.input_mem_of_pairMember nx)
    obtain_dep ⟨y,_,my⟩ := hg.2.2 m mw
    obtain_dep ⟨z,zy,xz,zh⟩ := ((read x y).mp (sel x y (step n m x y nm nx my))).2 i H ih
    exact ⟨z,(ha z).mpr ⟨y,(hr y).mpr ⟨m,my⟩,zy⟩,xz,zh⟩
  refine ⟨a,ak,fun i H ih => (club i H ih).1.2 a ak ⟨?_,?_⟩⟩
  · obtain_dep ⟨o,ho,_⟩ := hw.1.1
    obtain_dep ⟨z,za,_,zh⟩ := hit ((hr ω).mpr ⟨o,init o ho⟩) i H ih
    exact ⟨z,za,zh⟩
  · intro ξ ξa
    obtain_dep ⟨x,xr,ξx⟩ := (ha ξ).mp ξa
    obtain_dep ⟨z,za,xz,zh⟩ := hit xr i H ih
    exact ⟨z,za,(oa.mem za).transitive x xz ξ ξx,zh⟩

theoremₛ Dj_club_positive_d.cc_l (wk : M.mem ω κ) (pos : Dj_club_positive_d κ U) :
    Dj_cc_d ω κ U := by
  intro P fn
  obtainₛ S, hS := ⟪𝒫(κ)⟫
  let ρ : Env M 2 := ⟨Fin.cases κ (fun _ => P), fun _ => κ⟩
  let φ : BinarySchema 2 := ⟨closedₛ .conj (oc_club_m (.bound 2) .newest)
    (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 4)) (Formula.subset (.bound 1) .newest)))⟩
  have sat i H : φ.denote ρ i H ↔ Oc_club_d κ H ∧ ∃ A, Rd_entry_d i A P ∧ M.MemberSubset H A := by
    simp only [φ, schema_eval, Formula.satisfies_conj_iff, Formula.satisfies_exists_iff,
      oc_club_sat_l, rd_entry0_sat_l k.1, Formula.satisfies_subset_iff]
    rfl
  obtain_dep ⟨G,fG,cols⟩ := ZFC.uniformize_formula_l I C φ ρ (X := ω) (Y := S) (by
    intro i hi
    obtain_dep ⟨A,au,ia⟩ := fn.2.1 i hi
    obtain_dep ⟨H,hc,ha⟩ := pos A au
    exact ⟨H,(hS H).mpr hc.1.1,(sat i H).mpr ⟨hc,A,ia,ha⟩⟩)
  obtain_dep ⟨x,xk,common⟩ := dj_wide_common_l C hw ok wide wk (fn0_of_function_l k fG)
    fun i H ih => ((sat i H).mp (cols i H ih)).1
  refine ⟨x,xk,fun i A ia => ?_⟩
  obtain_dep ⟨H,_,ih⟩ := fG.2.2 i (fn.bound_l ia).1
  obtain_dep ⟨_,A',ia',ha⟩ := (sat i H).mp (cols i H ih)
  exact (fn0_function_l k fn).1.2 i A' A ia' ia ▸ ha x (common i H ih)

end YesMetaZFC.SetTheory.InnerModel
