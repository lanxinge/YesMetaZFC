import YesMetaZFC.SetTheory.Pmax.Parameter.TemplateNumberDomain

/-! # 实数列在固定数字载体上的实际成员图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

set_predicate Kq_old_link_d / kq_old_link_m (V H a b) in M :=
  ⟪∃ x ∈ V, ∃ y ∈ V, rd_entry0_sat_l(a,x,H) ∧ rd_entry0_sat_l(b,y,H) ∧ x ∈ y⟫

set_predicate Kq_slot_link_d / kq_slot_link_m (V H r a) in M :=
  ⟪∃ x ∈ V, rd_entry0_sat_l(a,x,H) ∧ x ∈ r⟫

set_predicate Kq_address_d / kq_address_m (V H a k b) in M :=
  ⟪∃ x ∈ V, rd_entry0_sat_l(a,x,H) ∧ kpair0_sat_l(x,k,b)⟫

theorem kq_old_link_delta_l {d} (V H a b : Term d) : (kq_old_link_m V H a b).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (.mem ..))))

theorem kq_address_delta_l {d} (V H a k b : Term d) : (kq_address_m V H a k b).IsDelta0 :=
  .existsMem _ (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..))

/-- 新参数图中每个旧编号到自由槽的边只需要读取源实数的一个字母。 -/
theorem kq_slot_link_read_l {ω V H a f r x : M.Domain}
    (fr : Fn0_d ω ω r) (fx : Fn0_d ω ω x) (slot : Fseq_recode_d I f x r) :
    Kq_slot_link_d V H r a ↔ ∃ k b d, M.mem k ω ∧ M.mem b ω ∧ M.mem d ω ∧
      Kq_address_d V H a k b ∧ Rd_entry_d k d x ∧ Rd_entry_d d b f := by
  constructor
  · rintro ⟨p,pV,ap,pr⟩
    obtain ⟨k,b,kb⟩ := (fn0_function_l K fr).1.1 p pr
    obtain ⟨d,kd,db⟩ := (slot.2 k b).mp ⟨p,kb,pr⟩
    exact ⟨k,b,d,(fr.bound_l ⟨p,kb,pr⟩).1,(fr.bound_l ⟨p,kb,pr⟩).2,(fx.bound_l kd).2,
      ⟨p,pV,ap,kb⟩,kd,db⟩
  · rintro ⟨k,b,d,_,_,_,⟨p,pV,ap,kb⟩,kd,db⟩
    obtain ⟨q,tag,qr⟩ := (slot.2 k b).mpr ⟨d,kd,db⟩
    exact ⟨p,pV,ap,kpair_unique_l M Z.1 tag kb ▸ qr⟩

/-- 旧编号之间读取原固定边，参数槽的入边读取该槽实数图。
    整张新边图由有限次实际分离得到。 -/
theorem kq_number_graph_l {V H D : M.Domain} {n : Nat} (t r : Fin n → M.Domain) :
    ∃ R, M.IsSetRelationOn I R D ∧ ∀ a b, Rd_entry_d a b R ↔
      M.mem a D ∧ M.mem b D ∧ (Kq_old_link_d V H a b ∨ ∃ i, b = t i ∧ Kq_slot_link_d V H (r i) a) := by
  induction n with
  | zero =>
    let ρ : Env M 2 := ⟨fun i => [V,H].get i,fun _ => V⟩
    let φ : BinarySchema 2 := {code := closedₛ kq_old_link_m (.bound 2) (.bound 3) (.bound 1) .newest}
    obtain ⟨R,rel,read⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ D
    have sat a b : φ.denote ρ a b ↔ Kq_old_link_d V H a b := readₛ kq_old_link_sat_l Z.1 ..
    exact ⟨R,rel,fun a b => (read a b).trans (and_congr_right fun _ => and_congr_right fun _ =>
      (sat a b).trans ⟨Or.inl,fun h => h.elim id (fun ⟨i,_⟩ => Fin.elim0 i)⟩)⟩
  | succ n ih =>
    obtain ⟨S,_,old⟩ := ih (fun i => t i.succ) (fun i => r i.succ)
    let ρ : Env M 5 := ⟨fun i => [S,V,H,r 0,t 0].get i,fun _ => V⟩
    let φ : BinarySchema 5 := {code := closedₛ (.disj (rd_entry0_m (.bound 1) .newest (.bound 2))
      (.conj (Formula.extensionalEq .newest (.bound 6))
        (kq_slot_link_m (.bound 3) (.bound 4) (.bound 5) (.bound 1))))}
    have sat a b : φ.denote ρ a b ↔ Rd_entry_d a b S ∨ b = t 0 ∧ Kq_slot_link_d V H (r 0) a := by
      apply (BinarySchema.read_open _ _ ρ a b).trans
      exact (Formula.satisfies_disj_iff ..).trans (or_congr (rd_entry0_sat_l Z.1 ..)
        ((Formula.satisfies_conj_iff ..).trans (and_congr (Formula.satisfies_extensionalEq_iff_eq Z.1 ..)
          (kq_slot_link_sat_l Z.1 ..))))
    obtain ⟨R,rel,read⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ D
    refine ⟨R,rel,fun a b => (read a b).trans (and_congr_right fun aD => and_congr_right fun bD =>
      (sat a b).trans ?_)⟩
    constructor
    · rintro (h | h)
      · exact ((old a b).mp h).2.2.imp id (fun ⟨i,hi⟩ => ⟨i.succ,hi⟩)
      · exact .inr ⟨0,h⟩
    · rintro (h | ⟨i,hi⟩)
      · exact .inl ((old a b).mpr ⟨aD,bD,.inl h⟩)
      · exact Fin.cases (motive := fun i => b = t i ∧ Kq_slot_link_d V H (r i) a → _)
          Or.inr (fun i h => .inl ((old a b).mpr ⟨aD,bD,.inr ⟨i,h⟩⟩)) i hi

end YesMetaZFC.SetTheory.Pmax
