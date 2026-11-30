import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryAnchor
import YesMetaZFC.SetTheory.Descriptive.Analytic.NumericWitness
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 固定参数匹配的前驱证人表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

private set_predicate Il_anchor_pair_d / il_anchor_pair_m (E S D F P q) in M :=
  ⟪∃ p ∈ P, ∃ j ∈ E, kpair0_sat_l(q,p,j) ∧ ∃ i ∈ E, ∃ y ∈ D,
    kpair0_sat_l(p,i,y) ∧ rd_entry0_sat_l(j,i,S) ∧ rd_entry0_sat_l(j,y,F)⟫

/-- 将固定参数匹配的前驱覆盖改写为逐点读一张实际见证表。
    另一方向的边保持仍只核对原匹配表给出的两个坐标。 -/
theorem il_anchor_witness_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ x y, ∃ p, KPair_d M p x y)
    {ω z E S D R F P Q : M.Domain} (ord : M.IsOrdinal ω) (zw : M.mem z ω)
    (ew : M.MemberSubset E ω) (dw : M.MemberSubset D ω)
    (square : ∀ p, M.mem p P ↔ ∃ x, M.mem x ω ∧ ∃ y, M.mem y ω ∧ KPair_d M p x y)
    (cube : ∀ q, M.mem q Q ↔ ∃ p, M.mem p P ∧ ∃ i, M.mem i ω ∧ KPair_d M q p i) :
    Il_anchor0_d E S D R F ↔ Fn0_d E D F ∧
      (∀ i j x y, Rd_entry_d i x F → Rd_entry_d j y F → Rd_entry_d j i S → Rd_entry_d y x R) ∧
      ∃ G, Fn0_d P ω G ∧ ∀ i x y p j, Rd_entry_d i x F → M.mem y D → Rd_entry_d y x R →
        KPair_d M p i y → Rd_entry_d p j G → M.mem j E ∧ Rd_entry_d j i S ∧ Rd_entry_d j y F := by
  constructor
  · intro h
    let ρ : Env M 5 := ⟨fun i => [E,S,D,F,P].get i,fun _ => E⟩
    let φ : Delta0UnarySchema 5 := {
      code := closedₛ il_anchor_pair_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
      delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
        (.conj (kpair0_delta_l ..) (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))))) }
    obtain ⟨T,hT⟩ := sep φ ρ Q
    have row q : M.mem q T ↔ Il_anchor_pair_d E S D F P q := by
      refine (hT q).trans ((and_congr_right fun _ =>
        il_anchor_pair_sat_l ext (ρ.push q) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest).trans ?_)
      exact ⟨And.right,fun h => ⟨(cube q).mpr
        (h.elim fun p ⟨pP,j,jE,c,_⟩ => ⟨p,pP,j,ew j jE,c⟩),h⟩⟩
    obtain ⟨G,g,select⟩ := an_witness_l ext sep pair ord zw cube (R := T)
    refine ⟨h.1,?_,G,g,?_⟩
    · intro i j x y ix jy ji
      have ⟨iE,xD⟩ := h.1.bound_l ix
      have ⟨jE,yD⟩ := h.1.bound_l jy
      exact (h.2 i iE x xD ix y yD).mpr ⟨j,jE,ji,jy⟩
    · intro i x y p j ix yD yx c pj
      have ⟨iE,xD⟩ := h.1.bound_l ix
      obtain ⟨l,lE,li,ly⟩ := (h.2 i iE x xD ix y yD).mp yx
      have pP := (square p).mpr ⟨i,ew i iE,y,dw y yD,c⟩
      obtain ⟨q,d⟩ := pair p l
      have pl : Rd_entry_d p l T := ⟨q,d,(row q).mpr ⟨p,pP,l,lE,d,i,iE,y,yD,c,li,ly⟩⟩
      obtain ⟨r,cr,rt⟩ := select p j pj ⟨l,ew l lE,pl⟩
      obtain ⟨p',_,l',lE,pr,a,_,b,_,pab,la,lb⟩ := (row r).mp rt
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M cr pr
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M c pab
      exact ⟨lE,la,lb⟩
  · rintro ⟨fn,preserve,G,g,check⟩
    refine ⟨fn,fun i iE x _ ix y yD => ⟨?_,?_⟩⟩
    · intro yx
      obtain ⟨p,c⟩ := pair i y
      obtain ⟨j,_,pj⟩ := g.2.1 p ((square p).mpr ⟨i,ew i iE,y,dw y yD,c⟩)
      exact ⟨j,check i x y p j ix yD yx c pj⟩
    · rintro ⟨j,_,ji,jy⟩
      exact preserve i j x y ix jy ji

end YesMetaZFC.SetTheory.Pmax
