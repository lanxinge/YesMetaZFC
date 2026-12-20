import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverPredicateReindex

/-! # 高等级代表的有界选择与外延性

固定谓词和活动谓词都能在整个载体上逐行选择。取有界子问题得到 Łoś
所用的选择函数，取对称差问题得到商的外延性见证。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {v X L D : M.Domain} {n : Nat}

def Dj_witness_d (X : M.Domain) (f : Fin n → M.Domain) (φ : Formula 1 (n+1)) (i : M.Domain) : Prop :=
  ∃ e : Fin n → M.Domain, (∀ j, Rd_entry_d i (e j) (f j)) ∧
    ∃ y, M.mem y X ∧ Formula.satisfies ((⟨e,fun _ => i⟩ : Env M n).push y) φ

def Dj_pick_d (v X L D : M.Domain) : Prop :=
  ∀ {n} (f : Fin n → M.Domain), (∀ j, M.mem (f j) D) → ∀ {φ : Formula 1 (n+1)},
    φ.IsDelta0 → φ.FreeClosed → ∃ W g, M.mem W L ∧ M.mem g D ∧
      (∀ i, M.mem i W ↔ M.mem i v ∧ Dj_witness_d X f φ i) ∧
      ∀ i, M.mem i W → Dj_point_d (Fin.cases g f) φ i

namespace Dj_pick_d
variable (Z : M.Models ZF) (tr : M.TransitiveSet X)
  (rows : ∀ f, M.mem f D → Fn0_d v X f) (pick : Dj_pick_d v X L D)
include tr rows pick

theoremₛ choice_l (trace : ∀ {n} (h : Fin n → M.Domain), (∀ r, M.mem (h r) D) →
    ∀ {φ : Formula 1 n}, φ.IsDelta0 → φ.FreeClosed →
      ∃ S, M.mem S L ∧ ∀ i, M.mem i S ↔ M.mem i v ∧ Dj_point_d h φ i) : Dj_choice_d v L D := by
  refine ⟨@trace,?_⟩
  intro n f fd t ht φ hd cl
  let θ : Formula 1 (n+1) := .conj (.mem .newest t.weaken) φ
  have closed : θ.FreeClosed := ⟨⟨rfl,(Definitional.Term.freeSupport_weaken _).trans ht⟩,cl⟩
  obtain_dep ⟨W,g,_,gd,read,sel⟩ := pick f fd (φ := θ) (.conj (.mem ..) hd) closed
  refine ⟨g,gd,?_⟩
  rintro i iv ⟨e,he,yes⟩
  obtain_dep ⟨y,yt,sat⟩ := (Formula.satisfies_existsMem_iff ..).mp yes
  have tx : M.mem (t.eval (⟨e,fun _ => i⟩ : Env M n)) X := by
    cases t with
    | free => cases ht
    | bound j => exact ((rows _ (fd j)).bound_l (he j)).2
  apply sel i
  refine (read i).mpr ⟨iv,e,he,y,tr _ tx _ yt,?_⟩
  simp only [θ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
    Definitional.Term.eval_newest,Definitional.Term.eval_weaken]
  exact ⟨yt,sat⟩

include Z in
/-- 对不等的两个输出，在对称差中选取一员。相等时任何值都合格。 -/
theoremₛ distinguish_l : Dj_distinguish_d D := by
  intro f g fd gd
  let φ : Formula 1 3 := .imp (.iff (.mem .newest (.bound 1)) (.mem .newest (.bound 2)))
    (Formula.extensionalEq (.bound 1) (.bound 2))
  have hd : φ.IsDelta0 := .imp (.iff (.mem ..) (.mem ..)) (.atom ..)
  have cl : φ.FreeClosed := ⟨⟨⟨rfl,rfl⟩,rfl,rfl⟩,(Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩⟩
  have spec (ρ : Env M 3) : Formula.satisfies ρ φ ↔
      ((M.mem (ρ.bound 0) (ρ.bound 1) ↔ M.mem (ρ.bound 0) (ρ.bound 2)) → ρ.bound 1 = ρ.bound 2) := by
    simp only [φ,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,Formula.satisfies_mem_iff,
      Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  let args : Fin 2 → M.Domain := Fin.cases f (fun _ => g)
  have all : ∀ i, M.mem (args i) D := Fin.cases fd (fun _ => gd)
  obtain_dep ⟨W,l,_,ld,read,pick⟩ := pick args all hd cl
  refine ⟨l,ld,?_⟩
  intro i x y z ix iy iz
  obtain ⟨iv,xx⟩ := (rows f fd).bound_l ix
  have yx := ((rows g gd).bound_l iy).2
  let e : Fin 2 → M.Domain := Fin.cases x (fun _ => y)
  let ρ : Env M 2 := ⟨e,fun _ => i⟩
  have xy : ∀ j, Rd_entry_d i (e j) (args j) := Fin.cases ix (fun _ => iy)
  have wi : M.mem i W := by
    refine (read i).mpr ⟨iv,e,xy,?_⟩
    by_cases eq : x = y
    · exact ⟨x,xx,(spec (ρ.push x)).mpr (fun _ => eq)⟩
    apply Classical.byContradiction
    intro no
    apply eq
    refine Z.1.eq_of_same_members x y fun w => ⟨fun wx => ?_,fun wy => ?_⟩
    · exact Classical.byContradiction fun miss =>
        no ⟨w,tr x xx w wx,(spec (ρ.push w)).mpr fun hit => (miss (hit.mp wx)).elim⟩
    · exact Classical.byContradiction fun miss =>
        no ⟨w,tr y yx w wy,(spec (ρ.push w)).mpr fun hit => (miss (hit.mpr wy)).elim⟩
  have fn : ∀ j, Fn0_d v X (Fin.cases l args j) :=
    Fin.cases (rows _ ld) (fun j => rows _ (all j))
  exact (spec (ρ.push z)).mp ((dj_point_env_l fn iv (ρ.push z).bound (Fin.cases iz xy) φ).mp (pick i wi))

end Dj_pick_d
end YesMetaZFC.SetTheory.InnerModel
