import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph
import YesMetaZFC.SetTheory.Ord.Basic
import YesMetaZFC.SetTheory.Notation.Predicate

/-! # 在旧乘积上分离最小数字见证 -/
namespace YesMetaZFC.SetTheory.Descriptive
open Definitional.Project InnerModel
universe u
variable {M : Structure.{u}}

private set_predicate An_pick_d / an_pick_m (ω R z a i) in M :=
  ⟪(rd_entry0_sat_l(a,i,R) ∧ ∀ j ∈ i, ¬ rd_entry0_sat_l(a,j,R)) ∨
    (Formula.satisfies_extensionalEq_iff_eq(i,z) ∧ ∀ j ∈ ω, ¬ rd_entry0_sat_l(a,j,R))⟫

private theorem an_pick_delta_l {n} (ω R z a i : Term n) : (an_pick_m ω R z a i).IsDelta0 :=
  .disj (.conj (rd_entry0_delta_l ..) (.forallMem _ (.neg (rd_entry0_delta_l ..))))
    (.conj (.atom _ _ _) (.forallMem _ (.neg (rd_entry0_delta_l ..))))

private set_predicate An_row_d / an_row_m (ω R z X p) in M :=
  ⟪∃ a ∈ X, ∃ i ∈ ω, kpair0_sat_l(p,a,i) ∧ An_pick_d(ω,R,z,a,i)⟫

/-- 对原证据关系逐行选最小数字见证。没有合法见证的行取给定缺省值，
    整图在旧乘积上分离，不需替换或选择公理。 -/
theorem an_witness_l (ext : Extensional M) (sep : Sep0_schema_d M)
    (pair : ∀ a i, ∃ p, KPair_d M p a i)
    {ω z X P R : M.Domain} (ord : M.IsOrdinal ω) (zw : M.mem z ω)
    (product : ∀ p, M.mem p P ↔ ∃ a, M.mem a X ∧ ∃ i, M.mem i ω ∧ KPair_d M p a i) :
    ∃ G, Fn0_d X ω G ∧
      ∀ a i, Rd_entry_d a i G → (∃ j, M.mem j ω ∧ Rd_entry_d a j R) → Rd_entry_d a i R := by
  classical
  have total a : ∃ i, M.mem i ω ∧ An_pick_d ω R z a i := by
    by_cases h : ∃ j, M.mem j ω ∧ Rd_entry_d a j R
    · let ρ : Env M 2 := ⟨Fin.cases a (fun _ => R),fun _ => R⟩
      let φ : Delta0UnarySchema 2 := {code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
      obtain ⟨D,hD⟩ := sep φ ρ ω
      have r i : M.mem i D ↔ M.mem i ω ∧ Rd_entry_d a i R :=
        (hD i).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l ext (ρ.push i) (.bound 1) .newest (.bound 2))
      obtain_dep ⟨i,hi,min⟩ := ord.wellOrder.least D (fun j hj => ((r j).mp hj).1) (h.imp fun j h => (r j).mpr h)
      obtain ⟨iw,ai⟩ := (r i).mp hi
      refine ⟨i,iw,.inl ⟨ai,fun j ji aj => ?_⟩⟩
      have jw := ord.transitive i iw j ji
      rcases min j ((r j).mpr ⟨jw,aj⟩) with eq | ij
      · exact ord.wellOrder.linear.irrefl i iw ((ext.eq_of_same_members i j eq).symm ▸ ji)
      · exact ord.wellOrder.linear.irrefl i iw (ord.wellOrder.linear.trans i iw j jw i iw ij ji)
    · exact ⟨z,zw,.inr ⟨rfl,fun j jw aj => h ⟨j,jw,aj⟩⟩⟩
  let ρ : Env M 4 := ⟨fun j => [ω,R,z,X].get j,fun _ => z⟩
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ an_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (an_pick_delta_l ..))) }
  obtain ⟨G,hG⟩ := sep φ ρ P
  have row p : M.mem p G ↔ An_row_d ω R z X p := by
    refine (hG p).trans ((and_congr_right fun _ =>
      an_row_sat_l ext (ρ.push p) (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest).trans ?_)
    exact ⟨And.right,fun h => ⟨(product p).mpr
      (h.elim fun a ⟨aX,i,iw,c,_⟩ => ⟨a,aX,i,iw,c⟩),h⟩⟩
  have read a i (h : Rd_entry_d a i G) : An_pick_d ω R z a i := by
    obtain_dep ⟨p,c,hp⟩ := h
    obtain_dep ⟨b,_,j,_,d,pick⟩ := (row p).mp hp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M c d
    exact pick
  refine ⟨G,⟨fun p hp => (product p).mp ((hG p).mp hp).1,?_,?_⟩,?_⟩
  · intro a aX
    obtain_dep ⟨i,iw,h⟩ := total a
    obtain ⟨p,c⟩ := pair a i
    exact ⟨i,iw,p,c,(row p).mpr ⟨a,aX,i,iw,c,h⟩⟩
  · intro a _ i iw j jw ai aj
    rcases read a i ai with ⟨hi,mi⟩ | ⟨iz,ni⟩ <;> rcases read a j aj with ⟨hj,mj⟩ | ⟨jz,nj⟩
    · rcases ord.wellOrder.linear.compare i iw j jw with eq | ij | ji
      · exact ext.eq_of_same_members i j eq
      · exact (mj i ij hi).elim
      · exact (mi j ji hj).elim
    · exact (nj i iw hi).elim
    · exact (ni j jw hj).elim
    · exact iz.trans jz.symm
  · intro a i ai h
    exact (read a i ai).elim And.left (fun ⟨_,hnone⟩ => (h.elim fun j hj => hnone j hj.1 hj.2).elim)

end YesMetaZFC.SetTheory.Descriptive
