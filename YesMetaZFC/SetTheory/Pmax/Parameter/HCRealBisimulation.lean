import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObject

/-! # 两份实数码的实际双模拟 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}}

/-- 匹配位的前驱在左右双方均可回收，两个载体允许使用完全不同的编号。 -/
def Kc_match_d (ω f g b c s : M.Domain) : Prop :=
  ∀ i, M.mem i ω → ∀ j, M.mem j ω → Kc_bit_d f g s i j →
    (∀ k, M.mem k ω → Kc_edge_d f g b k i →
      ∃ l, M.mem l ω ∧ Kc_edge_d f g c l j ∧ Kc_bit_d f g s k l) ∧
    (∀ l, M.mem l ω → Kc_edge_d f g c l j →
      ∃ k, M.mem k ω ∧ Kc_edge_d f g b k i ∧ Kc_bit_d f g s k l)

variable (Z : M.Models ZF)
local notation "kp" => ZF.modelsKP Z
local notation "I" => kp_pair_l kp

include Z in
/-- 在实际集合上作内部隶属归纳，双模拟匹配的两个节点坍塌为同一个集合。 -/
theorem kc_match_sound_l {ω z f g b c s D T F x E Y G y : M.Domain}
    (left : Kc_iso_d ω z f g b D T F x) (right : Kc_iso_d ω z f g c E Y G y)
    (h : Kc_match_d ω f g b c s) {i j a v : M.Domain}
    (ia : Rd_entry_d i a F) (jv : Rd_entry_d j v G) (ij : Kc_bit_d f g s i j) : a = v := by
  obtain ⟨R,wf,mems⟩ := wf_membership_l Z T
  let ρ : Env M 5 := ⟨fun i => [F,G,f,g,s].get i,fun _ => T⟩
  let φ : UnarySchema 5 := {
    code := closedₛ .forallE (.forallE (.forallE
      (.imp (rd_entry0_m (.bound 2) (.bound 3) (.bound 4))
        (.imp (rd_entry0_m (.bound 1) .newest (.bound 5))
          (.imp (kc_bit_m (.bound 6) (.bound 7) (.bound 8) (.bound 2) (.bound 1))
            (Formula.extensionalEq (.bound 3) .newest)))))) }
  have sat a : φ.denote ρ a ↔ ∀ i j v, Rd_entry_d i a F → Rd_entry_d j v G → Kc_bit_d f g s i j → a = v := by
    simp only [φ,schema_eval,Formula.satisfies_forall_iff,Formula.satisfies_imp_iff,
      rd_entry0_sat_l Z.1,kc_bit_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have step a (aT : M.mem a T)
      (ih : ∀ c, M.mem c T → Rd_entry_d c a R → φ.denote ρ c) : φ.denote ρ a := by
    apply (sat a).mpr
    intro i j v ia jv ij
    have h₁ := left.fn_l.bound_l ia
    have h₂ := right.fn_l.bound_l jv
    obtain ⟨forth,back⟩ := h i (left.1 i h₁.1) j (right.1 j h₂.1) ij
    apply Z.1.eq_of_same_members a v
    intro c
    constructor
    · intro ca
      obtain ⟨k,kw,kc,ki⟩ := left.child_l ia ca
      obtain ⟨l,lw,lj,kl⟩ := forth k kw ki
      obtain ⟨d,_,ld⟩ := right.fn_l.2.1 l ((right.2.1 l lw).mpr lj.1)
      have cT := (left.fn_l.bound_l kc).2
      have eq := (sat c).mp (ih c cT ((mems c a).mpr ⟨cT,aT,ca⟩)) k l d kc ld kl
      exact eq.symm ▸ (right.edge_l ld jv).mp lj
    · intro cv
      obtain ⟨l,lw,lc,lj⟩ := right.child_l jv cv
      obtain ⟨k,kw,ki,kl⟩ := back l lw lj
      obtain ⟨d,dT,kd⟩ := left.fn_l.2.1 k ((left.2.1 k kw).mpr ki.1)
      have da := (left.edge_l kd ia).mp ki
      have eq := (sat d).mp (ih d dT ((mems d a).mpr ⟨dT,aT,da⟩)) k l c kd lc kl
      exact eq ▸ da
  exact (sat a).mp (wf_rel_ind_l Z wf φ ρ step a (left.fn_l.bound_l ia).2) i j v ia jv ij

/-- 实际分离左右坍塌图中的相等值对，并以原二值编码把该关系放进实数。 -/
theorem kc_match_complete_l {ω z f g b c D T F x E Y G y : M.Domain}
    (hw : M.IsOmega ω) (index : Kc_index_d I ω f g)
    (left : Kc_iso_d ω z f g b D T F x) (right : Kc_iso_d ω z f g c E Y G y) :
    ∃ s, Bc_binary_d ω s ∧ Kc_match_d ω f g b c s ∧
      ∀ i j, Kc_bit_d f g s i j ↔ ∃ a, Rd_entry_d i a F ∧ Rd_entry_d j a G := by
  let ρ : Env M 2 := ⟨fun i => [F,G].get i, fun _ => F⟩
  let φ : BinarySchema 2 := {
    code := closedₛ .existsE
      (.conj (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))}
  have sat i j : φ.denote ρ i j ↔ ∃ a, Rd_entry_d i a F ∧ Rd_entry_d j a G := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨R,rel,read⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ ω
  obtain ⟨s,bin,bits,_⟩ := bc_edges_encode_l Z hw rel
  have bit i j : Kc_bit_d f g s i j ↔ ∃ a, Rd_entry_d i a F ∧ Rd_entry_d j a G := by
    refine (kc_bit_read_l index bin.1 bits i j).trans ((read i j).trans ⟨fun h => (sat i j).mp h.2.2,?_⟩)
    rintro ⟨a,ia,ja⟩
    exact ⟨left.1 i (left.fn_l.bound_l ia).1,right.1 j (right.fn_l.bound_l ja).1,(sat i j).mpr ⟨a,ia,ja⟩⟩
  refine ⟨s,bin,?_,bit⟩
  intro i _ j _ ij
  obtain ⟨a,ia,ja⟩ := (bit i j).mp ij
  constructor
  · intro k kw ki
    obtain ⟨d,_,kd⟩ := left.fn_l.2.1 k ((left.2.1 k kw).mpr ki.1)
    obtain ⟨l,lw,ld,lj⟩ := right.child_l ja ((left.edge_l kd ia).mp ki)
    exact ⟨l,lw,lj,(bit k l).mpr ⟨d,kd,ld⟩⟩
  · intro l lw lj
    obtain ⟨d,_,ld⟩ := right.fn_l.2.1 l ((right.2.1 l lw).mpr lj.1)
    obtain ⟨k,kw,kd,ki⟩ := left.child_l ia ((right.edge_l ld ja).mp lj)
    exact ⟨k,kw,ki,(bit k l).mpr ⟨d,kd,ld⟩⟩

end YesMetaZFC.SetTheory.Pmax
