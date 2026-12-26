import YesMetaZFC.SetTheory.Descriptive.Borel.OrdinalOperations
open scoped YesMetaZFC.Tactic.Slim

/-! # 不能有 ρ 个严格增加并集的分支

第 i 项必须贡献至少一个此前未见的点。不同时选择这些点；
取首次违反秩界的位置后才取一个较低的反例。
-/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (J : kpair_convention_l.Interpretation M)

set_predicate Ib_new_d / ib_new_m (ω A S G i x) in M using J :=
  ⟪Ib_seen_d(ω,A,S,G,i,x) ∧ (∀ j ∈ i, ¬ Ib_seen_d(ω,A,S,G,j,x))⟫

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

theoremₛ Ib_seen_d.mono_l {ω A S G i j x} (oj : M.IsOrdinal j)
    (ij : M.mem i j) (seen : Ib_seen_d I ω A S G i x) : Ib_seen_d I ω A S G j x := by
  obtain ⟨k,c,hk,kc,cx⟩ := seen
  exact ⟨k,c,Or.inl (hk.elim (oj.transitive i ij k) (fun e => e.symm ▸ ij)),kc,cx⟩

theoremₛ ib_compare_wf_l {ω ρ A S G B Q} (ord : M.IsOrdinal ρ)
    (eq : ∀ x y, Rd_entry_d x y Q ↔ M.mem x B ∧ M.mem y B ∧ Ib_compare_d I ω ρ A S G x y) :
    Wf_rel_d B Q := by
  rintro D sub ⟨x,hx⟩
  letₛ U := ⟪i ∈ ρ | ∃ y ∈ D, Ib_seen_d(ω,A,S,G,i,y)⟫ using I
  by_cases h : ∃ i, M.mem i U
  · obtain ⟨i,hi,first⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) h
    obtain ⟨hi,y,hy,seen⟩ := (hU i).mp hi
    refine ⟨y,hy,?_⟩
    intro z hz zy
    obtain ⟨_,_,j,hj,zj,no⟩ := (eq z y).mp zy
    rcases ord.compare_eq_l hZF.1 hi hj with e | ij | ji
    · exact no (e ▸ seen)
    · exact no (seen.mono_l hZF (ord.mem hj) ij)
    · exact first j ((hU j).mpr ⟨hj,z,hz,zj⟩) ji
  · refine ⟨x,hx,?_⟩
    intro y hy yx
    obtain ⟨_,_,i,hi,seen,_⟩ := (eq y x).mp yx
    exact h ⟨i,(hU i).mpr ⟨hi,y,hy,seen⟩⟩

theoremₛ Wg_short_d.gap_l {ω B F E V L R K X ρ A G} (ad : AD_d I)
    (h : Wg_short_d I ω B F E V L R K X ρ) (sub : M.MemberSubset X B)
    (addresses : Fseq_space_d I ω ρ A) (family : Bfam_d I ω ρ A F G)
    (fresh : ∀ i, M.mem i ρ → ∃ x, M.mem x B ∧ Ib_new_d I ω A F G i x) :
    Borel_d I ω A F B X := by
  have ord := h.ordinal
  have s : Ib_space_d I ω ρ A F := ⟨h.frame.baire.1,h.infinite,addresses,h.frame.space⟩
  obtain ⟨D,code,read⟩ := s.compare_l hZF h.frame.baire h.pair family
  obtainₛ Q, rel, graph := ⟪x, y ∈ B | Ib_compare_d(ω,ρ,A,F,G,x,y)⟫ using I
  refine h.compare_l hZF ad sub addresses rel.1 (fun x y xy =>
    ⟨((graph x y).mp xy).1,((graph x y).mp xy).2.1⟩) (ib_compare_wf_l hZF ord graph) ?_ code
    (fun x y t hx hy rp => (read x y t hx hy rp).trans
      ⟨fun v => (graph x y).mpr ⟨hx,hy,v⟩,fun v => ((graph x y).mp v).2.2⟩)
  intro α U ha fn less
  letₛ C := ⟪i ∈ ρ | ∃ x ∈ B, Ib_new_d(ω,A,F,G,i,x) ∧ ∃ j ∈ i, Rd_entry_d(x,j,U)⟫ using I
  obtain ⟨x,hx,atx⟩ := fresh α ha
  obtain ⟨j,hj,xj⟩ := fn.2.2 x hx
  obtain ⟨i,hi,min⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF)
    ⟨α,(hC α).mpr ⟨ha,x,hx,atx,j,hj,xj⟩⟩
  obtain ⟨hi,y,hy,aty,k,hk,yk⟩ := (hC i).mp hi
  have kr := ord.transitive i hi k hk
  obtain ⟨z,hz,atz⟩ := fresh k kr
  obtain ⟨d,_,zd⟩ := fn.2.2 z hz
  have zy := (graph z y).mpr ⟨hz,hy,k,kr,atz.1,aty.2 k hk⟩
  exact min k ((hC k).mpr ⟨kr,z,hz,atz,d,less z y d k zy zd yk,zd⟩) hk

end YesMetaZFC.SetTheory.Descriptive
