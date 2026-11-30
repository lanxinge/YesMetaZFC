import YesMetaZFC.Model.Forcing.Applications.Cohen.RowNames
import YesMetaZFC.Model.Forcing.Extension.Generic
import YesMetaZFC.Model.Forcing.Truth.ClosedTruth
import YesMetaZFC.SetTheory.InnerModel.OD.Graph

/-! # 有限行参数下的唯一可定义性
保留有限参数行，交换被定义的行和一条新行。原条件及其像的共同加强让两个唯一值在同一泛型下相遇。
-/

namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}} (Z : M.Models ZFC)
local notation "ZZ" => ZFC.models_zf_l Z
local notation "I" => kpair_interpretation_l M (And.left Z) (KP.exists_pair (ZF.modelsKP ZZ))
variable {ω X Y o l B R A : M.Domain}

/-- 任一只使用地参数、整个行族及有限条行的唯一值，若为 Cohen 行，就必在参数行中。 -/
theorem cr_unique_row_l (O : Cond_order_d M B R B)
    (hω : M.IsOmega ω) (ho : ∀ a, ¬ M.mem a o) (ol : o ≠ l)
    (hX : M.IsCartesianProduct I X ω ω) (hY : Pair_d M Y o l)
    (hB : ∀ p, M.mem p B ↔ Fn_d I ω X Y p)
    (hR : ∀ p q, Entry_d M p q R ↔ M.mem p B ∧ M.mem q B ∧ M.MemberSubset q p)
    (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (nA : Name_d M B A)
    (hA : ∀ t p, Entry_d M t p A ↔ p = o ∧ ∃ i, M.mem i ω ∧ Cr_name_d M B o ω l i t)
    {n} (φ : BinarySchema n) (ρ : Env M n) (L : List M.Domain)
    (params : ∀ k, (∃ a, Check_d M o a (ρ.bound k)) ∨
      ∃ i ∈ L, Cr_name_d M B o ω l i (ρ.bound k))
    {i s p : M.Domain} (hi : M.mem i ω) (hs : Cr_name_d M B o ω l i s) (hp : M.mem p B)
    (h : Forces_d M B R B (od_unique_s φ).code.erase ((ρ.push A).push s) p) : i ∈ L := by
  classical
  apply Classical.byContradiction
  intro ni
  obtain ⟨j, hj, nj, fresh⟩ := cs_fresh_l Z hω ((hB p).mp hp).2 (i :: L)
  have ij : i ≠ j := fun eq => nj (eq ▸ List.mem_cons_self)
  obtain ⟨F, hF, hf⟩ := cohen_row_swap_l ZZ hX hB hR hi hj
  have hoB := (hB o).mpr (ZF.fn_empty_l I ZZ hω ho)
  have oo := (hf o o).mpr ⟨hoB, cs_empty_l ho⟩
  have move p q h := ((hf p q).mp h).2
  obtain ⟨q, pq⟩ := hF.total p hp
  have hq := (hF.domain p q pq).2
  obtain ⟨r, hr, rp, rq⟩ := cs_common_l ZZ hω hB hR hp hq (move p q pq) fresh
  have nz {p} (hp : M.mem p B) : p ≠ B :=
    fun eq => KP.mem_irrefl_d (ZF.modelsKP ZZ) B (eq ▸ hp)
  obtain ⟨V, hV, vr⟩ := internal_generic_l O enum onto hr (nz hr)
  have vo := hV.upward r o vr hoB ((hR r o).mpr ⟨hr, hoB, fun x hx => (ho x hx).elim⟩)
  obtain ⟨t, ht⟩ := cr_name_exists_l (ω := ω) (l := l) ZZ hoB j
  have name k : Name_d M B (ρ.bound k) := by
    rcases params k with ⟨a, ha⟩ | ⟨a, _, ha⟩
    · exact check_name_l M (check_range_l M ZZ) hoB ha
    · exact ha.1
  have fix k : Nmap_d M F (ρ.bound k) (ρ.bound k) := by
    rcases params k with ⟨a, ha⟩ | ⟨a, ha, ha'⟩
    · exact aut_check_fixed_l ZZ hF oo ha
    · have ai : a ≠ i := fun e => ni (e ▸ ha)
      have aj : a ≠ j := fun e => nj (List.mem_cons_of_mem i (e ▸ ha))
      exact cr_name_swap_l ZZ hF move oo (Or.inr (Or.inr ⟨ai, aj, rfl⟩)) ha' ha'
  have aA := cr_family_swap_l ZZ hF move oo hi hj nA hA
  have st := cr_name_swap_l ZZ hF move oo (Or.inl ⟨rfl, rfl⟩) hs ht
  let ψ := od_unique_s φ
  have hmap : ∀ k, Nmap_d M F (((ρ.push A).push s).bound k) (((ρ.push A).push t).bound k) :=
    fin_cases st (fin_cases aA fix)
  have hnames : ∀ k, Name_d M B (((ρ.push A).push s).bound k) := fin_cases hs.1 (fin_cases nA name)
  have hq' := (aut_forces_closed_l ZZ hF ψ.code.erase ψ.code.closed _ _ hnames hmap pq).mp h
  let E := extension_l M ZZ B R B V
  obtain ⟨u, hu⟩ := name_value_l (R := R) (z := B) (U := V) nA
  obtain ⟨x, hx⟩ := name_value_l (R := R) (z := B) (U := V) hs.1
  obtain ⟨y, hy⟩ := name_value_l (R := R) (z := B) (U := V) ht.1
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice (fun k => name_value_l (R := R) (z := B) (U := V) (name k))
  let η : Env E n := ⟨v, fun _ => x⟩
  have sat_x : ψ.denote η u x :=
    (BinarySchema.denote_iff ψ η u x).mpr ((forcing_closed_truth_l ZZ O hV ψ.code.erase ψ.code.closed ((ρ.push A).push s)
      ((η.push u).push x) (fin_cases hx (fin_cases hu hv))).mp
        ⟨p, hV.upward r p vr hp rp, h⟩)
  have sat_y : ψ.denote η u y :=
    (BinarySchema.denote_iff ψ η u y).mpr ((forcing_closed_truth_l ZZ O hV ψ.code.erase ψ.code.closed ((ρ.push A).push t)
      ((η.push u).push y) (fin_cases hy (fin_cases hu hv))).mp
        ⟨q, hV.upward r q vr hq rq, hq'⟩)
  have ext := (preserves_zf_l O ZZ hV).1
  have eq := ((od_unique_sat_l ext φ η u x).mp sat_x).2 y ((od_unique_sat_l ext φ η u y).mp sat_y).1
  exact cr_name_ne_l Z O hV hω vo hX hY ol hB hR hi hj ij hs ht hx hy eq.symm

end YesMetaZFC.Model.Forcing.Internal
