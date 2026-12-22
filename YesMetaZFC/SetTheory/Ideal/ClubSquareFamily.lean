import YesMetaZFC.SetTheory.Ideal.ClubSquareInduction

/-! # Shelah 引理 4.4 的相容短列族

固定一个 κ 以下的不可数正则共尾度作为选取指标的共尾度。
一次选定 κ 个候选函数，就能覆盖 κ⁺ 以下所有共尾度小于 κ 的极限点。
-/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)
    {ω δ κ ν μ α T G i F H B D z : M.Domain}

set_predicate Oc_shelah_family_d / oc_shelah_family_m (κ ν F) in M using I :=
  ⟪Formula.satisfies_isSequenceOfLength_iff(F,κ) ∧
    (∀ i H, Formula.satisfies_orderedPairMem_iff(i,H,F) → Formula.satisfies_isFunction_iff(H)) ∧
    ∀ α ∈ ν, ∀ μ ∈ κ, Formula.satisfies_isCofinality_iff(μ,α) →
      ∃ i H B, Formula.satisfies_orderedPairMem_iff(i,H,F) ∧ Formula.satisfies_orderedPairMem_iff(α,B,H) ∧
        Oc_shelah_good_d(H,α,B) ∧ ∃ τ ∈ κ, ∃ r, Or_subset_rank_d(B,τ,r)⟫

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
include Z

/-- 直接构造补入的积点都在过滤列的下一站，故序型严格小于 κ。 -/
theoremₛ Oc_shelah_series_d.short_l (ck : M.IsCardinal I κ) (lim : M.IsLimitOrdinal κ)
    (oa : M.IsOrdinal α) (s : Oc_shelah_series_d I κ z α F) (id' : M.PairMember I i D F)
    (direct : Oc_shelah_direct_d (M := M) α T D B) :
    ∃ τ, M.mem τ κ ∧ ∃ r, Or_subset_rank_d I B τ r := by
  have ik := (s.1.2.1 i).mpr ⟨D,id'⟩
  obtain_dep ⟨j,oj,step⟩ := KP.ordinal_successor_l k (lim.1.mem ik)
  obtain_dep ⟨a,ak,ia⟩ := lim.2.2 i ik
  have jk := ordinal_down_l k oj lim.1 (fun x h => ((step x).mp h).elim
    ((lim.1.mem ak).transitive i ia x) (fun e => (Z.1.eq_of_same_members x i e).symm ▸ ia)) ak
  obtain_dep ⟨E,je⟩ := (s.1.2.1 j).mp jk
  have de := s.1.2.2.2.1 i j D E step.predecessor_mem id' je
  have be : M.MemberSubset B E := by
    intro x xb
    obtain ⟨xa,hit⟩ := (direct x).mp xb
    exact hit.elim (fun h => de x h.1) (s.2.2 i j D E step id' je x xa)
  obtain_dep ⟨_,b,bk,g,small⟩ := s.1.2.2.1 j E je
  obtain_dep ⟨τ,r,rank⟩ := or_subset_rank_l I Z oa (fun x h => ((direct x).mp h).1)
  obtainₛ u,inv := ⟪invₛ(r)⟫ via rank.2.1
  obtainₛ _,inc := ⟪B ↪ E⟫ using I via be
  obtain_dep ⟨_,inj⟩ := ZF.exists_compositionInjection Z I inc small
  have no (sub : M.MemberSubset κ τ) : False := by
    obtainₛ _,a := ⟪κ ↪ τ⟫ using I via sub
    obtain_dep ⟨_,p⟩ := ZF.exists_compositionInjection Z I a inv.1
    exact ZF.cardinal_not_le_member_l I Z ck bk (ZF.exists_compositionInjection Z I p inj)
  refine ⟨τ,?_,r,rank⟩
  rcases KP.ordinal_trichotomy_l k rank.1 ck.1 with eq | lt | gt
  · exact (no (eq ▸ fun _ h => h)).elim
  · exact lt
  · exact (no (rank.1.transitive κ gt)).elim

end

theoremₛ oc_shelah_family_l (C : M.Models ZFC) (hw : M.IsOmega ω)
    (wd : M.mem ω δ) (rd : M.IsRegularCardinal I δ) (dk : M.mem δ κ)
    (reg : M.IsRegularCardinal I κ) (next : M.IsHartogsNumber I ν κ) :
    ∃ F, Oc_shelah_family_d I κ ν F := by
  let Z := ZFC.models_zf_l C
  have wk := reg.isCardinal.1.transitive δ dk ω wd
  obtain_dep ⟨T,small⟩ := oc_small_ordinals_l I Z κ ν
  obtain_dep ⟨z,_,_⟩ := hw.1.1
  obtain_dep ⟨R,G,gf,gd⟩ := oc_shelah_filtration_table_l I C (z := z) hw wk reg next
  let φ : BinarySchema 5 := ⟨closedₛ (oc_shelah_candidate_m (𝒞 := 𝒞)) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest⟩
  let e : Env M 5 := ⟨fun i => [ω,δ,ν,T,G].get i,fun _ => z⟩
  have sat i H : φ.denote e i H ↔ Oc_shelah_candidate_d I ω δ ν T G i H :=
    readₛ oc_shelah_candidate_sat_l I Z.1 ..
  obtain_dep ⟨_,F,fn,read⟩ := ZFC.collect_choice_l I C φ e κ fun i ik =>
    (oc_shelah_candidates_l I Z (χ := δ) hw next.1 ik small gf gd).imp fun H h => (sat i H).mpr h
  have get i H (ih : M.PairMember I i H F) := (sat i H).mp (read i H ih)
  refine ⟨F,⟨reg.isCardinal.1,fn.1,fn.2.1⟩,fun _ _ p => (get _ _ p).1,?_⟩
  intro α an μ mk cf
  have at' := (small α).mpr ⟨an,(oc_short_limit_cf_l I C reg.isCardinal.1 cf).mpr mk⟩
  obtain_dep ⟨_,cof⟩ := cf.hasCofinalSequence
  obtain_dep ⟨E,ce,ready⟩ := oc_shelah_ready_l I C hw wk reg next small gf gd α at' cof.isLimitOrdinal
  obtain_dep ⟨i,ie,ci⟩ := oc_club_cf_member_l I C reg rd dk ce
  have ik := ce.1.1 i ie
  obtain_dep ⟨H,_,ih⟩ := fn.2.2 i ik
  have hc := get i H ih
  obtain_dep ⟨B,ab⟩ := (hc.2.1 α).mp an
  obtain ⟨good,direct⟩ := ready i ie δ wd ci H hc B ab
  obtain_dep ⟨S,_,as'⟩ := gf.2.2 α an
  have series := gd α S as'
  obtain_dep ⟨D,id'⟩ := (series.1.2.1 i).mp ik
  exact ⟨i,H,B,ih,ab,good,series.short_l I Z reg.isCardinal reg.isLimitOrdinal (next.1.mem an)
    id' (direct S D as' id')⟩

end YesMetaZFC.SetTheory.Ideal
