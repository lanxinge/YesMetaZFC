import YesMetaZFC.SetTheory.InnerModel.DoddJensen.ExtenderSelection

/-! # 像内函数重标与区分不同的代表
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {Λ ω κ X U δ Y V j A G : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 同一坐标的两个代表取值不同时，第三个代表在这一坐标给出区分它们的元素。 -/
def Dj_distinguish_d (G : M.Domain) : Prop :=
  ∀ f g, M.mem f G → M.mem g G → ∃ r, M.mem r G ∧ ∀ i x y z,
    Rd_entry_d i x f → Rd_entry_d i y g → Rd_entry_d i z r → (M.mem z x ↔ M.mem z y) → x = y

theoremₛ Dj_base_d.distinguish_l {γ ε}
    (s : Dj_base_d k γ X U ε Y V j) (ly : Ra_level_d V Y)
    (cy : M.mem Y Λ) (cv : M.mem V Λ)
    (ran : ∀ y, M.mem y A ↔ ∃ x, Rd_entry_d x y j) (pool : Dj_pool_d Λ κ A G) :
    Dj_distinguish_d G := by
  obtain_dep ⟨_, _, lx⟩ := s.level
  have tr := ja_value_trans_l K lx
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ .imp (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))
      (Formula.extensionalEq (.bound 1) (.bound 2))
    delta0 := deltaₛ .imp (.iff (.mem ..) (.mem ..)) (.atom ..) }
  intro f g fg gg
  let h : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  obtain_dep ⟨r, rg, test⟩ := s.select_l Z ly cy cv ran pool h (Fin.cases fg (fun _ => gg))
    pool.1.1 (fun _ p => p) φ (by
    intro i _ a b _ par
    let x := a 0
    let y := a 1
    have xx := (s.inject_l Z).1.input_mem_of_pairMember (par 0)
    have yx := (s.inject_l Z).1.input_mem_of_pairMember (par 1)
    have pull z (val : (M.mem z x ↔ M.mem z y) → x = y) :
        φ.denote ⟨a, fun _ => i⟩ z := by
      simp only [schema_read, φ, Formula.satisfies_imp_iff, Formula.satisfies_iff_iff,
        Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq Z.1]
      exact val
    by_cases eq : x = y
    · exact ⟨x, xx, pull x fun _ => eq⟩
    apply Classical.byContradiction
    intro miss
    apply eq
    refine Z.1.eq_of_same_members x y (fun z => ⟨fun zx => ?_, fun zy => ?_⟩)
    · exact Classical.byContradiction fun no => miss ⟨z, tr x xx z zx, pull z
        fun same => (no (same.mp zx)).elim⟩
    · exact Classical.byContradiction fun no => miss ⟨z, tr y yx z zy, pull z
        fun same => (no (same.mpr zy)).elim⟩)
  refine ⟨r, rg, fun i x y z ix iy iz => ?_⟩
  obtain_dep ⟨v, row, sat⟩ := test i (((pool.2 f).mp fg).1.bound_l ix).1
  have a : v 1 = x := (fn0_function_l k ((pool.2 f).mp fg).1).1.2 i _ _ (row 1) ix
  have b : v 2 = y := (fn0_function_l k ((pool.2 g).mp gg).1).1.2 i _ _ (row 2) iy
  have c : v 0 = z := (fn0_function_l k ((pool.2 r).mp rg).1).1.2 i _ _ (row 0) iz
  simp only [φ, Definitional.ClosedFormula.erase_of_open, Formula.satisfies_imp_iff,
    Formula.satisfies_iff_iff, Formula.satisfies_mem_iff, Formula.satisfies_extensionalEq_iff_eq Z.1] at sat
  change (M.mem (v 0) (v 1) ↔ M.mem (v 0) (v 2)) → v 1 = v 2 at sat
  exact a ▸ b ▸ c ▸ sat

def Dj_projectable_d (κ X A G : M.Domain) : Prop :=
  ∀ p f, M.mem p X → Fn0_d κ κ p → M.mem f G → ∃ g, M.mem g G ∧ Cp0_d κ κ A p f g

include Z in
theoremₛ Dj_stock_d.reindex_l {P : M.Domain → Prop} {T} (pool : Dj_stock_d κ A G P) (ct : P T) (at' : M.MemberSubset A T)
    (inside : ∀ p, M.mem p X → Fn0_d κ κ p → P p) : Dj_projectable_d κ X A G := by
  intro p f px fp fg
  obtain ⟨ff, cf⟩ := (pool.read f).mp fg
  let φ : Delta0BinarySchema 3 := {
    code := closedₛ Formula.existsMem (.bound 2) (.conj (rd_entry0_m (.bound 1) .newest (.bound 4))
      (rd_entry0_m .newest (.bound 2) (.bound 5)))
    delta0 := deltaₛ .existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)) }
  let ρ : Env M 3 := ⟨Fin.cases κ (Fin.cases p (fun _ => f)), fun _ => κ⟩
  have read i y : φ.denote ρ y i ↔ ∃ x, M.mem x κ ∧ Rd_entry_d i x p ∧ Rd_entry_d x y f := by
    simp only [φ, schema_eval, Formula.satisfies_existsMem_iff, Formula.satisfies_conj_iff, rd_entry0_sat_l Z.1]
    rfl
  obtain_dep ⟨g,cg,fn,pick⟩ := pool.select ct φ ρ
    (Fin.cases pool.index (Fin.cases (inside p px fp) (fun _ => cf))) (by
      intro i ik
      obtain_dep ⟨x,xk,ix⟩ := fp.2.1 i ik
      obtain_dep ⟨y,ya,xy⟩ := ff.2.1 x xk
      exact ⟨y,at' y ya,(read i y).mpr ⟨x,xk,ix,xy⟩⟩)
  have type := fn.retarget_l (C := A) fun i y iy => by
    obtain_dep ⟨_,_,_,xy⟩ := (read i y).mp (pick i y iy)
    exact (ff.bound_l xy).2
  refine ⟨g,(pool.read g).mpr ⟨type,cg⟩,type,fun i ik => ?_⟩
  obtain_dep ⟨y,ya,iy⟩ := type.2.1 i ik
  obtain_dep ⟨x,xk,ix,xy⟩ := (read i y).mp (pick i y iy)
  exact ⟨x,xk,y,ya,ix,xy,iy⟩

end YesMetaZFC.SetTheory.InnerModel
