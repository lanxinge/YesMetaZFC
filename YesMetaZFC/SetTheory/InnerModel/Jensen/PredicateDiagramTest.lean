import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteRecord
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCardinalTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTerm

/-! # 有限基的统一检验号

只要求向前传递真例。相等和隶属各有正反两项，其余三项
分别记录传递性、谓词切取和真基数。运算项沿用推导码的编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable (l : M.Models KP) in
set_predicate Rdg_test_d / rdg_test_m (P C i x y z t) in M using l,l.1 :=
  ⟪(num0_sat_l[0] (i) ∧ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∨
    (num0_sat_l[1] (i) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(x,y)) ∨
    (num0_sat_l[2] (i) ∧ x ∈ y) ∨ (num0_sat_l[3] (i) ∧ x ∉ y) ∨
    (num0_sat_l[4] (i) ∧ Formula.satisfies_isTransitive_iff(x)) ∨
    (num0_sat_l[5] (i) ∧ Ra_cut_d(P,x,y)) ∨ (num0_sat_l[6] (i) ∧ x ∈ C) ∨
    (⋁ˡ r ∈ rd_menu_l, num0_sat_l[pc_tag_l r + 7] (i) ∧ rd_graph_sat_l[r] (x,y,z,t))⟫

theoremₛ rdg_test_delta_l {l} (P C i x y z t : Term l) : (rdg_test_m P C i x y z t).IsDelta0 := by
  refine .disj (.conj (num0_delta_l ..) (.atom ..)) (.disj (.conj (num0_delta_l ..) (.neg (.atom ..)))
    (.disj (.conj (num0_delta_l ..) (.mem ..)) (.disj (.conj (num0_delta_l ..) (.neg (.mem ..))) ?_)))
  exact .disj (.conj (num0_delta_l ..) (Formula.isTransitive_delta0 _))
    (.disj (.conj (num0_delta_l ..) (ra_cut_delta_l ..))
      (.disj (.conj (num0_delta_l ..) (.mem ..))
        (rd_any_delta_l _ _ (fun _ => .conj (num0_delta_l ..) (rd_graph_delta_l ..)))))

private def Rdg_case_d (j : Nat) (P C x y z t : M.Domain) : Prop :=
  j = 0 ∧ x = y ∨ j = 1 ∧ x ≠ y ∨ j = 2 ∧ M.mem x y ∨ j = 3 ∧ ¬ M.mem x y ∨
  j = 4 ∧ M.TransitiveSet x ∨ j = 5 ∧ Ra_cut_d P x y ∨ j = 6 ∧ M.mem x C ∨
  ∃ r, r ∈ rd_menu_l ∧ j = pc_tag_l r + 7 ∧ Rd_fun_d r x y z t

variable (k : M.Models KP)
include k

private theoremₛ rdg_read_l {j : Nat} (q : Num_d j i) :
    Rdg_test_d P C i x y z t ↔ Rdg_case_d j P C x y z t := by
  have num (m : Nat) : Num_d m i ↔ j = m := ⟨num_injective_l k q,fun h => h ▸ q⟩
  simp only [Rdg_test_d,Rdg_case_d,num]

theoremₛ rdg_record_iff_l (hw : M.IsOmega ω) (cx : Ra_card_set_d X C) (dy : Ra_card_set_d Y D) :
    Ra_record_d X P Y Q a b c h x y z t ↔
      ∀ i, M.mem i ω → Rdg_test_d Q D i a b c h → Rdg_test_d P C i x y z t := by
  constructor
  · intro rec' i _
    refine Or.imp (And.imp_right rec'.1.mp) ?_
    refine Or.imp (And.imp_right (mt rec'.1.mpr)) ?_
    refine Or.imp (And.imp_right rec'.2.1.mp) ?_
    refine Or.imp (And.imp_right (mt rec'.2.1.mpr)) ?_
    refine Or.imp (And.imp_right rec'.2.2.1) ?_
    refine Or.imp (And.imp_right rec'.2.2.2.1) ?_
    refine Or.imp (And.imp_right fun v => (cx x).mpr (rec'.2.2.2.2.1 ((dy a).mp v))) ?_
    exact fun ⟨r,hr,e,v⟩ => ⟨r,hr,e,rec'.rud_l r v⟩
  · intro all
    have read (m : Nat) : Rdg_case_d m Q D a b c h → Rdg_case_d m P C x y z t := by
      obtain_dep ⟨i,hi⟩ := num_exists_l k m
      exact fun r => (rdg_read_l k hi).mp (all i (num_mem_l k.1 hw hi) ((rdg_read_l k hi).mpr r))
    have pos := read 0
    have neg := read 1
    have mem := read 2
    have out := read 3
    have tr := read 4
    have cut := read 5
    have mark := read 6
    simp [Rdg_case_d] at pos neg mem out tr cut mark
    refine ⟨⟨pos,fun h => Classical.byContradiction fun v => neg v h⟩,⟨mem,?_⟩,tr,cut,
      fun card => (cx x).mp (mark ((dy a).mpr card)),?_⟩
    · exact fun h => Classical.byContradiction fun v => out v h
    · rintro ⟨r,hr,val,no⟩
      have step := read (pc_tag_l r + 7)
      simp [Rdg_case_d] at step
      obtain_dep ⟨s,_,e,yes⟩ := step r hr rfl val
      exact no (pc_tag_inj_l e ▸ yes)

end YesMetaZFC.SetTheory.InnerModel
