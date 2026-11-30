import YesMetaZFC.SetTheory.Descriptive.Analytic.NumericWitness
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 数字档案外延性的逐点见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

set_predicate Il_diff_d / il_diff_m (R x y i) in M :=
  ⟪(rd_entry0_sat_l(i,x,R) ∧ ¬ rd_entry0_sat_l(i,y,R)) ∨
    (rd_entry0_sat_l(i,y,R) ∧ ¬ rd_entry0_sat_l(i,x,R))⟫

theorem il_diff_delta_l {n} (R x y i : Term n) : (il_diff_m R x y i).IsDelta0 :=
  .disj (.conj (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..)))
    (.conj (rd_entry0_delta_l ..) (.neg (rd_entry0_delta_l ..)))

private set_predicate Il_diff_pair_d / il_diff_pair_m (D P R q) in M :=
  ⟪∃ p ∈ P, ∃ i ∈ D, kpair0_sat_l(q,p,i) ∧ ∃ x ∈ D, ∃ y ∈ D,
    kpair0_sat_l(p,x,y) ∧ Il_diff_d(R,x,y,i)⟫

/-- 外延性等价于一张实际数字见证表。固定两个编号后，只查表中的一个见证
    及它到两个编号的边。见证表在旧乘积上分离。 -/
theorem il_ext_witness_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z D R P Q : M.Domain} (ord : M.IsOrdinal ω) (zw : M.mem z ω) (dw : M.MemberSubset D ω)
    (square : ∀ p, M.mem p P ↔ ∃ x, M.mem x ω ∧ ∃ y, M.mem y ω ∧ KPair_d M p x y)
    (cube : ∀ q, M.mem q Q ↔ ∃ p, M.mem p P ∧ ∃ i, M.mem i ω ∧ KPair_d M q p i) :
    Wc_ext_d D R ↔ ∃ G, Fn0_d P ω G ∧
      ∀ x y p i, M.mem x D → M.mem y D → x ≠ y → KPair_d M p x y →
        Rd_entry_d p i G → M.mem i D ∧ Il_diff_d R x y i := by
  classical
  constructor
  · intro he
    let ρ : Env M 3 := ⟨fun j => [D,P,R].get j,fun _ => R⟩
    let φ : Delta0UnarySchema 3 := {
      code := closedₛ il_diff_pair_m (.bound 1) (.bound 2) (.bound 3) .newest
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
        (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (il_diff_delta_l ..)))))) }
    obtain ⟨T,hT⟩ := sep φ ρ Q
    have row q : M.mem q T ↔ Il_diff_pair_d D P R q := by
      refine (hT q).trans ((and_congr_right fun _ =>
        il_diff_pair_sat_l ext (ρ.push q) (.bound 1) (.bound 2) (.bound 3) .newest).trans ?_)
      exact ⟨And.right,fun h => ⟨(cube q).mpr
        (h.elim fun p ⟨pP,i,iD,h,_⟩ => ⟨p,pP,i,dw i iD,h⟩),h⟩⟩
    obtain ⟨G,fg,select⟩ := an_witness_l ext sep pair ord zw cube (R := T)
    refine ⟨G,fg,fun x y p i xD yD ne c pi => ?_⟩
    have pP := (square p).mpr ⟨x,dw x xD,y,dw y yD,c⟩
    have h : ∃ j, M.mem j D ∧ Il_diff_d R x y j := by
      apply Classical.byContradiction
      intro no
      apply ne (he x xD y yD fun j jD => ⟨fun jx => ?_,fun jy => ?_⟩)
      · exact Classical.byContradiction fun jy => no ⟨j,jD,.inl ⟨jx,jy⟩⟩
      · exact Classical.byContradiction fun jx => no ⟨j,jD,.inr ⟨jy,jx⟩⟩
    obtain ⟨j,jD,diff⟩ := h
    obtain ⟨q,cq⟩ := pair p j
    have pj : Rd_entry_d p j T := ⟨q,cq,(row q).mpr ⟨p,pP,j,jD,cq,x,xD,y,yD,c,diff⟩⟩
    obtain ⟨r,cr,rt⟩ := select p i pi ⟨j,dw j jD,pj⟩
    obtain ⟨p',_,i',iD,pr,a,_,b,_,pab,di⟩ := (row r).mp rt
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M cr pr
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c pab
    exact ⟨iD,di⟩
  · rintro ⟨G,fg,check⟩ x xD y yD same
    apply Classical.byContradiction
    intro ne
    obtain ⟨p,c⟩ := pair x y
    obtain ⟨i,_,pi⟩ := fg.2.1 p ((square p).mpr ⟨x,dw x xD,y,dw y yD,c⟩)
    obtain ⟨iD,h⟩ := check x y p i xD yD ne c pi
    exact h.elim (fun ⟨ix,iy⟩ => iy ((same i iD).mp ix)) (fun ⟨iy,ix⟩ => ix ((same i iD).mpr iy))

end YesMetaZFC.SetTheory.Pmax
