import YesMetaZFC.SetTheory.Ideal.ClubSquareBlend

/-! # Shelah 引理 4.4 的闭集候选图 -/

namespace YesMetaZFC.SetTheory.Ideal
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

set_predicate Oc_shelah_value_d / oc_shelah_value_m (ω χ T G i F α C) in M using I :=
  ⟪(α ∉ T ∧ Formula.satisfies_isEmpty_iff(C)) ∨
    (α ∈ T ∧ ((∃ b, Oc_omega_floor_d(ω,α,b) ∧ Formula.satisfies_isCofinality_iff(χ,b) ∧
      Oc_shelah_blend_d(ω,χ,α,b,T,F,C)) ∨
      (¬ Oc_shelah_exception_d(ω,χ,α) ∧ ∃ H D, Formula.satisfies_orderedPairMem_iff(α,H,G) ∧
        Formula.satisfies_orderedPairMem_iff(i,D,H) ∧ Oc_shelah_direct_d(α,T,D,C))))⟫

private set_predicate Oc_shelah_next_d / oc_shelah_next_m (ω χ T G i F C) in M using I :=
  ⟪∃ α, Formula.satisfies_isDomain_iff(α,F) ∧ Oc_shelah_value_d(ω,χ,T,G,i,F,α,C)⟫

set_predicate Oc_shelah_candidate_d / oc_shelah_candidate_m (ω χ ν T G i H) in M using I :=
  ⟪Formula.satisfies_isFunction_iff(H) ∧ Formula.satisfies_isDomain_iff(ν,H) ∧
    ∀ α C, Formula.satisfies_orderedPairMem_iff(α,C,H) → Oc_shelah_value_d(ω,χ,T,G,i,H,α,C)⟫

/-- 固定层 i，沿 α 递归执行原文的两种候选闭集定义。 -/
theorem oc_shelah_candidates_l (Z : M.Models ZF) {ω χ κ ν T G R z i}
    (hw : M.IsOmega ω) (no : M.IsOrdinal ν) (ik : M.mem i κ)
    (Tt : Oc_small_ordinals_d I κ ν T)
    (gf : M.IsSetFunctionFromTo I G ν R) (gd : ∀ α F, M.PairMember I α F G → Oc_shelah_series_d I κ z α F) :
    ∃ H, Oc_shelah_candidate_d I ω χ ν T G i H := by
  classical
  let kp := ZF.modelsKP Z
  let φ : BinarySchema 5 := {code := closedₛ (oc_shelah_next_m (𝒞 := 𝒞)
    (.bound 6) (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push χ |>.push T |>.push G |>.push i
  have sat F C : φ.denote ρ F C ↔ Oc_shelah_next_d I ω χ T G i F C := readₛ oc_shelah_next_sat_l I Z.1 ..
  obtain ⟨P,pp⟩ := ZF.exists_powerSet Z ν
  have small {F α C} (data : Oc_shelah_value_d I ω χ T G i F α C) : M.MemberSubset C α := by
    rcases data with ⟨_,empty⟩ | ⟨at',⟨b,_,_,bl⟩ | ⟨_,H,D,ah,id,di⟩⟩
    · exact fun x xc => (empty x xc).elim
    · exact fun x xc => ((bl x).mp xc).1
    · exact fun x xc => ((di x).mp xc).1
  have exists' F (fb : M.IsSequenceInBelow I F ν P) :
      ∃ C, φ.denote ρ F C ∧ M.mem C P ∧ ∀ D, φ.denote ρ F D → D = C := by
    obtain ⟨_,α,αν,ao,ff⟩ := fb
    obtain ⟨b,bf,bα,_,floors⟩ := oc_omega_floor_l I Z hw ao
    have unpack {C} (c : φ.denote ρ F C) : Oc_shelah_value_d I ω χ T G i F α C := by
      obtain ⟨β,df,v⟩ := (sat F C).mp c
      exact df.eq Z.1 ff.2.1 ▸ v
    have finish {C} (data : Oc_shelah_value_d I ω χ T G i F α C)
        (uniq : ∀ D, Oc_shelah_value_d I ω χ T G i F α D → D = C) :
        ∃ C, φ.denote ρ F C ∧ M.mem C P ∧ ∀ D, φ.denote ρ F D → D = C :=
      ⟨C,(sat F C).mpr ⟨α,ff.2.1,data⟩,(pp C).mpr fun x xc => no.transitive α αν x (small data x xc),
        fun D h => uniq D (unpack h)⟩
    by_cases at' : M.mem α T
    · by_cases exc : Oc_shelah_exception_d I ω χ α
      · obtain ⟨b',bf',cf⟩ := exc
        have e := floors b' bf'
        subst b'
        obtain ⟨C,cb⟩ := oc_shelah_blend_l I Z ω χ α b T F
        refine finish (Or.inr ⟨at',Or.inl ⟨b,bf,cf,cb⟩⟩) ?_
        intro D h
        rcases h with ⟨nt,_⟩ | ⟨_,⟨b',bf',_,db⟩ | ⟨not',_⟩⟩
        · exact (nt at').elim
        · have e := floors b' bf'
          subst b'
          exact Z.1.eq_of_same_members D C (fun x => (db x).trans (cb x).symm)
        · exact (not' ⟨b,bf,cf⟩).elim
      · obtain ⟨H,_,ah⟩ := gf.2.2 α αν
        have series := (gd α H ah).1
        obtain ⟨D,id⟩ := (series.2.1 i).mp ik
        obtain ⟨_,a,ak,bound⟩ := series.2.2.1 i D id
        obtain ⟨C,cd,_,_⟩ := oc_shelah_direct_l I Z no αν bound ak Tt
        refine finish (Or.inr ⟨at',Or.inr ⟨exc,H,D,ah,id,cd⟩⟩) ?_
        intro C' h
        rcases h with ⟨nt,_⟩ | ⟨_,⟨b',bf',cf',_⟩ | ⟨_,H',D',ah',id',cd'⟩⟩
        · exact (nt at').elim
        · exact (exc ⟨b',bf',cf'⟩).elim
        · have e := gf.1.2 α H H' ah ah'
          subst H'
          have e := series.1.2 i D D' id id'
          subst D'
          exact Z.1.eq_of_same_members C' C (fun x => (cd' x).trans (cd x).symm)
    · obtain ⟨C,empty⟩ := KP.exists_empty kp
      refine finish (Or.inl ⟨at',empty⟩) ?_
      rintro D (⟨_,de⟩ | ⟨yes,_⟩)
      · exact Z.1.eq_of_empty_l de empty
      · exact (at' yes).elim
  obtain ⟨H,run⟩ := ZF.recursiveSequenceIn_exists Z I ρ φ no no (Or.inl rfl)
    (fun F below => (exists' F below).imp fun C h => ⟨h.1,h.2.2⟩)
    (fun F C below h => by obtain ⟨D,_,dp,eq⟩ := exists' F below; exact (eq C h).symm ▸ dp)
  let hf := run.1.2
  refine ⟨H,hf.1,hf.2.1,?_⟩
  intro α C ac
  have αν := hf.input_mem_of_pairMember ac
  obtain ⟨F,res,step⟩ := run.2 α αν C ac
  obtain ⟨β,bd,v⟩ := (sat F C).mp step
  have e := bd.eq Z.1 (res.isDomainOf hf.2.1 (no.transitive α αν))
  subst β
  refine v.imp id (fun h => ⟨h.1,h.2.imp_left ?_⟩)
  rintro ⟨b,bf,cf,bl⟩
  obtain ⟨p,pw,j,jo,bj,ap⟩ := bf
  exact ⟨b,⟨p,pw,j,jo,bj,ap⟩,cf,
    oc_shelah_blend_prefix_l I (no.mem αν) (ZF.ordinalAddition_left_eq_or_mem Z I ((hw.isOrdinal kp).mem pw) ap) res bl⟩

end YesMetaZFC.SetTheory.Ideal
