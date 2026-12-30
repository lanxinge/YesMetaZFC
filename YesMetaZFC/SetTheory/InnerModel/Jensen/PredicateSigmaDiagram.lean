import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaNameQuery

/-! # 一张表同时记录有解、多解和原结构的边

以 ⟨t,a,b⟩ 为查询。第零列读两个名字均有解，第一列读存在不同的解，
第二列读存在能形成原结构一条边的解。前两列仅在 a=b 处用于检查唯一性。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

set_predicate Rnm_test_d / rnm_test_m (B t y z) in M using (Extensional M) :=
  ⟪num0_sat_l[0] (t) ∨ (num0_sat_l[1] (t) ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(y,z)) ∨
    (num0_sat_l[2] (t) ∧ (y ∈ z ∨ Formula.satisfies_extensionalEq_iff_eq(y,z) ∧ y ∈ B))⟫

variable (l : M.Models KP) in
set_predicate Rnm_cell_d / rnm_cell_m (X B p w) in M using l,l.1 :=
  ⟪∃ t ∈ X, ∃ a ∈ X, ∃ b ∈ X, rd_triple0_sat_l(w,t,a,b) ∧
    ∃ y ∈ X, ∃ z ∈ X, Rnm_test_d(B,t,y,z) ∧ Rnm_value_d(X,B,p,a,y) ∧ Rnm_value_d(X,B,p,b,z)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hs : Spred_d I c X B R) (tr : M.TransitiveSet X)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hs tr

private theoremₛ rnm_test_formula_l :
    ∃ φ : Formula 1 7, Pr_delta_d φ ∧ φ.FreeClosed ∧
      ∀ η : Env N₀ 7, Formula.satisfies η φ ↔
        Rd_triple_d (η.bound 5).val (η.bound 0).val (η.bound 1).val (η.bound 2).val ∧
          Rnm_test_d B (η.bound 0).val (η.bound 3).val (η.bound 4).val := by
  let t : Term 7 := .newest
  let y : Term 7 := .bound 3
  let z : Term 7 := .bound 4
  let tag := rd_triple0_m (.bound 5) t (.bound 1) (.bound 2)
  let eq := pr_base_m (Formula.extensionalEq y z)
  let num (i : Nat) := pr_base_m (num0_m i t)
  let edge := (pr_mem_m y z).disj (eq.conj (.mem y y))
  let φ := (pr_base_m tag).conj ((num 0).disj (((num 1).conj eq.neg).disj ((num 2).conj edge)))
  have dt : tag.IsDelta0 := rd_triple0_delta_l ..
  have de : Pr_delta_d eq := .pure (.atom ..)
  have dn i : Pr_delta_d (num i) := .pure (num0_delta_l ..)
  have ct : tag.FreeClosed := by closedₛ [tag, t]
  have ce : eq.FreeClosed := pr_base_closed_l _ (by simp [y,z])
  have cn i : (num i).FreeClosed := pr_base_closed_l _ (by simp -implicitDefEqProofs [t])
  refine ⟨φ,.conj (.pure dt) (.disj (dn 0) (.disj (.conj (dn 1) (.neg de))
    (.conj (dn 2) (.disj (.member ..) (.conj de (.predicate _)))))),
    ⟨pr_base_closed_l _ ct,cn 0,⟨cn 1,ce⟩,cn 2,pr_mem_closed_l _ _ rfl rfl,ce,rfl,rfl⟩,?_⟩
  intro η
  have n i : Formula.satisfies η (num i) ↔ Num_d i (η.bound 0).val :=
    (pr_base_sat_l I k hs tr η _ (num0_delta_l ..)).trans (num0_sat_l Z.1 i _ t)
  have e : Formula.satisfies η eq ↔ (η.bound 3).val = (η.bound 4).val :=
    (pr_base_sat_l I k hs tr η _ (.atom ..)).trans (Formula.satisfies_extensionalEq_iff_eq Z.1 _ y z)
  have m : Formula.satisfies η (.mem y y) ↔ M.mem (η.bound 3).val B :=
    (Formula.satisfies_mem_iff ..).trans (spred_read_l I k hs (η.bound 3).val (η.bound 3).val).1
  simp only [φ,edge,Formula.satisfies_conj_iff,Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,n,e,m,
    pr_mem_sat_l I k hs,pr_base_sat_l I k hs tr η _ dt]
  exact and_congr (rd_triple0_sat_l Z.1 _ (.bound 5) t (.bound 1) (.bound 2)) Iff.rfl

theoremₛ rnm_cell_formula_l :
    ∃ ψ : Formula 1 2, Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ η : Env N₀ 2, Formula.satisfies η ψ ↔ Rnm_cell_d k X B (η.bound 1).val (η.bound 0).val := by
  obtain ⟨φ,hφ,cφ,law₀⟩ := rnm_value_formula_l Z
  have read := law₀ hs tr
  obtain ⟨δ,hδ,cδ,test⟩ := rnm_test_formula_l Z hs tr
  let f : Fin 3 → Term 7 := fun i => .bound (([1,3,6] : List (Fin 7)).get i)
  let g : Fin 3 → Term 7 := fun i => .bound (([2,4,6] : List (Fin 7)).get i)
  obtain ⟨a,ha,ca,both⟩ := pr_s1_conj_l (hφ.bind_l f)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed f (fun _ => rfl) φ).mpr cφ) (hφ.bind_l g)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed g (fun _ => rfl) φ).mpr cφ)
  obtain ⟨ψ,hψ,cψ,join⟩ := pr_s1_guard_l hδ cδ ha ca
  refine ⟨rt_exists_m 5 ψ,hψ.rt_exists_l (n := 5),(rt_exists_closed_l _).mpr cψ,?_⟩
  intro η
  have row (v : Fin 5 → N₀.Domain) :
      Formula.satisfies (rt_push_d η 5 v) ψ ↔
      (Rd_triple_d (η.bound 0).val (v 0).val (v 1).val (v 2).val ∧ Rnm_test_d B (v 0).val (v 3).val (v 4).val) ∧
        Rnm_value_d k X B (η.bound 1).val (v 1).val (v 3).val ∧
        Rnm_value_d k X B (η.bound 1).val (v 2).val (v 4).val := by
    let ξ := rt_push_d η 5 v
    refine (join ξ).trans (and_congr (test ξ) ((both ξ).trans (and_congr ?_ ?_)))
    · exact (Formula.satisfies_bind_closed_l ⟨φ,cφ⟩ ξ .newest f).trans (read _)
    · exact (Formula.satisfies_bind_closed_l ⟨φ,cφ⟩ ξ .newest g).trans (read _)
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨v,h⟩
    have ⟨⟨tag,ok⟩,x,y⟩ := (row v).mp h
    exact ⟨_,(v 0).property,_,(v 1).property,_,(v 2).property,tag,_,(v 3).property,_,(v 4).property,ok,x,y⟩
  · rintro ⟨t,tx,a,ax,b,bx,tag,y,yx,z,zx,ok,x,h⟩
    let v : Fin 5 → N₀.Domain := fun i => [⟨t,tx⟩,⟨a,ax⟩,⟨b,bx⟩,⟨y,yx⟩,⟨z,zx⟩].get i
    exact ⟨v,(row v).mpr ⟨⟨tag,ok⟩,x,h⟩⟩

end YesMetaZFC.SetTheory.InnerModel
