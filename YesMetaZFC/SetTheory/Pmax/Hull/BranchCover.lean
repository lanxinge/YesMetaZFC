import YesMetaZFC.SetTheory.Pmax.Hull.BranchRecursion

/-! # 由类树分支界定阶段档案的实际传递载体 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}} (K : M.Models KP)
local_alias "I" => kp_pair_l K

private set_predicate Cl_cover_next_d / cl_cover_next_m (a F B) in M using (Extensional M) :=
  ⟪∀ x, x ∈ B ↔ Formula.satisfies_extensionalEq_iff_eq(x,a) ∨
    ∃ t A, rd_entry0_sat_l(t,A,F) ∧ (x ∈ A ∨ ∃ y ∈ A, x ∈ y)⟫

include K in
/-- 每阶段收进旧载体的成员及其成员，分支值域的并因而是实际传递集。
    整份构造只用 KP 的基本集合运算和给定的类树分支模式。 -/
theorem cl_branch_transitive_cover_l {Ω : M.Domain} (lim : M.IsLimitOrdinal Ω)
    (branch : Mb_branch_schema_d M Ω) (a : M.Domain) : ∃ B, M.TransitiveSet B ∧ M.mem a B := by
  let φ : BinarySchema 1 := {code := closedₛ cl_cover_next_m (.bound 2) (.bound 1) .newest}
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  have law F B : φ.denote ρ F B ↔ Cl_cover_next_d a F B := readₛ cl_cover_next_sat_l K.1 ..
  have step i F (_ : M.mem i Ω) (_ : M.IsRecursiveSequence I (φ.denote ρ) F i) :
      ∃ B, φ.denote ρ F B := by
    obtain_dep ⟨R,range⟩ := rd_fun_exists_l K .range F F F
    obtain_dep ⟨X,read⟩ := KP.exists_union K R
    obtain_dep ⟨Y,read'⟩ := KP.exists_union K X
    obtain_dep ⟨S,sa⟩ := KP.exists_singleton K a
    obtain_dep ⟨U,un⟩ := KP.exists_unionOfTwo K X Y
    obtain_dep ⟨B,tip⟩ := KP.exists_unionOfTwo K S U
    have members x : M.mem x X ↔ ∃ t A, Rd_entry_d t A F ∧ M.mem x A := by
      refine (read x).trans ⟨?_,?_⟩
      · rintro ⟨A,AR,xA⟩
        obtain_dep ⟨t,tA⟩ := (range A).mp AR
        exact ⟨t,A,tA,xA⟩
      · rintro ⟨t,A,tA,xA⟩
        exact ⟨A,(range A).mpr ⟨t,tA⟩,xA⟩
    refine ⟨B,(law F B).mpr fun x => ?_⟩
    constructor
    · intro hx
      rcases (tip x).mp hx with xs | xu
      · exact .inl ((sa x).mp xs)
      · rcases (un x).mp xu with xx | xy
        · obtain_dep ⟨t,A,tA,xA⟩ := (members x).mp xx
          exact .inr ⟨t,A,tA,.inl xA⟩
        · obtain_dep ⟨y,yX,xy⟩ := (read' x).mp xy
          obtain_dep ⟨t,A,tA,yA⟩ := (members y).mp yX
          exact .inr ⟨t,A,tA,.inr ⟨y,yA,xy⟩⟩
    · rintro (eq | ⟨t,A,tA,xA | ⟨y,yA,xy⟩⟩)
      · exact (tip x).mpr (.inl ((sa x).mpr eq))
      · exact (tip x).mpr (.inr ((un x).mpr (.inl ((members x).mpr ⟨t,A,tA,xA⟩))))
      · exact (tip x).mpr (.inr ((un x).mpr (.inr ((read' x).mpr ⟨y,(members y).mpr ⟨t,A,tA,yA⟩,xy⟩))))
  obtain_dep ⟨F,run⟩ := cl_branch_recursive_l K lim branch φ ρ step
  obtain_dep ⟨R,range⟩ := rd_fun_exists_l K .range F F F
  obtain_dep ⟨B,un⟩ := KP.exists_union K R
  refine ⟨B,?_,?_⟩
  · intro x xB y yx
    obtain_dep ⟨A,AR,xA⟩ := (un x).mp xB
    obtain_dep ⟨t,tA⟩ := (range A).mp AR
    have tΩ := (run.1.2.2 t).mpr ⟨A,tA⟩
    obtain_dep ⟨s,sΩ,ts⟩ := lim.2.2 t tΩ
    obtain_dep ⟨U,sU⟩ := (run.1.2.2 s).mp sΩ
    obtain_dep ⟨F₀,cut,spec⟩ := run.2 s sΩ U sU
    have tA₀ := (cut.2 t A).mpr ⟨ts,tA⟩
    have yU := ((law F₀ U).mp spec y).mpr (.inr ⟨t,A,tA₀,.inr ⟨x,xA,yx⟩⟩)
    exact (un y).mpr ⟨U,(range U).mpr ⟨s,sU⟩,yU⟩
  · obtain ⟨t,tΩ⟩ := lim.2.1
    obtain_dep ⟨U,tU⟩ := (run.1.2.2 t).mp tΩ
    obtain_dep ⟨F₀,_,spec⟩ := run.2 t tΩ U tU
    exact (un a).mpr ⟨U,(range U).mpr ⟨t,tU⟩,((law F₀ U).mp spec a).mpr (.inl rfl)⟩

end YesMetaZFC.SetTheory.Pmax
