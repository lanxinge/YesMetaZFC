import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLimitSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange

/-! # 直极限中带谓词公式的一步回读

L 枚举实际的分量和到极限的图。对极限中的给定点，
可以从当前分量继续到同时容纳该点和所有旧参数的分量。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {X A Y B f g j k' p' x y a b c d R S : M.Domain}
variable {U V P Q e h t : M.Domain} {n : Nat}
variable {L : M.Domain → M.Domain → M.Domain → Prop}

structure Pl_cone_d (l : M.Models KP) (L : M.Domain → M.Domain → M.Domain → Prop)
    (Y B : M.Domain) : Prop where
  inject : ∀ ⦃X A f⦄, L X A f → M.IsSetInjectionFromTo (kp_pair_l l) f X Y
  member : ∀ ⦃X A f⦄, L X A f → ∀ ⦃x y a b⦄, Rd_entry_d x a f → Rd_entry_d y b f →
    (M.mem x y ↔ M.mem a b)
  predicate : ∀ ⦃X A f⦄, L X A f → ∀ ⦃x a⦄, Rd_entry_d x a f → (M.mem x A ↔ M.mem a B)
  later : ∀ ⦃X A f⦄, L X A f → ∀ y, M.mem y Y →
    ∃ U P g j t, L U P g ∧ Spred_s1_emb_d (kp_pair_l l) X A U P j ∧ Rd_entry_d t y g ∧
      ∀ ⦃x a b⦄, Rd_entry_d x a j → Rd_entry_d x b f → Rd_entry_d a b g

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k

def Pl_read_d (L : M.Domain → M.Domain → M.Domain → Prop)
    (sy : Spred_d I d Y B S) (p : Formula 1 n) : Prop :=
  ∀ ⦃X A f c R⦄ (sx : Spred_d I c X A R), L X A f →
    ∀ (ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) n)
      (η : Env (smdl_structure_l I (R := S) sy.1.2.1) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val f) →
      (Formula.satisfies ρ p ↔ Formula.satisfies η p)

variable (cone : Pl_cone_d k L Y B) (sy : Spred_d I d Y B S)
include cone sy

theoremₛ Pl_cone_d.atom_l (x y : Term n) (cx : x.freeSupport = []) (cy : y.freeSupport = []) :
    Pl_read_d k L sy (.mem x y) := by
  obtain ⟨i,rfl⟩ := rt_term_l x cx
  obtain ⟨j,rfl⟩ := rt_term_l y cy
  intro X A f c R sx leg ρ η par
  let u := ρ.bound i
  let v := ρ.bound j
  let a := η.bound i
  let b := η.bound j
  have inj := cone.inject leg
  have eq : u.val = v.val ↔ a.val = b.val :=
    ⟨fun e => inj.1.1.2 _ _ _ (e ▸ (show Rd_entry_d u.val a.val f from par i)) (par j),
      fun e => inj.2 _ _ _ (e ▸ (show Rd_entry_d u.val a.val f from par i)) (par j)⟩
  rw [Formula.satisfies_mem_iff,Formula.satisfies_mem_iff]
  change Rd_entry_d u.val v.val R ↔ Rd_entry_d a.val b.val S
  exact (sx.2.2 _ _).trans ((and_iff_right u.property).trans ((and_iff_right v.property).trans
    ((or_congr (cone.member leg (par i) (par j)) (and_congr eq (cone.predicate leg (par i)))).trans
      ((sy.2.2 _ _).trans ((and_iff_right a.property).trans (and_iff_right b.property))).symm)))

theoremₛ Pl_cone_d.lift_l {p : Formula 1 n} (cp : p.FreeClosed) (ok : Pr_sigma1_d p)
    (sx : Spred_d I c X A R) (leg : L X A f)
    (ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) n)
    (η : Env (smdl_structure_l I (R := S) sy.1.2.1) n)
    (par : ∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val f)
    (y : {y // M.mem y Y}) :
    ∃ U P g e Q, ∃ su : Spred_d I e U P Q,
      ∃ ξ : Env (smdl_structure_l I (R := Q) su.1.2.1) n, ∃ u : {x // M.mem x U},
        L U P g ∧ (Formula.satisfies ρ p ↔ Formula.satisfies ξ p) ∧
        ∀ i, Rd_entry_d ((ξ.push u).bound i).val ((η.push y).bound i).val g := by
  obtain_dep ⟨U,P,g,j,t,leg',⟨c',R',e,Q,sx',su,h⟩,ty,comm⟩ := cone.later leg _ y.property
  obtain ⟨rfl,rfl⟩ := spred_unique_l I k.1 sx sx'
  let D := smdl_structure_l I (R := Q) su.1.2.1
  let u : D.Domain := ⟨t,(cone.inject leg').1.input_mem_of_pairMember ty⟩
  have choose i : ∃ a : D.Domain, Rd_entry_d (ρ.bound i).val a.val j := by
    obtain_dep ⟨v,vu,iv⟩ := h.inject.1.2.2 _ (ρ.bound i).property
    exact ⟨⟨v,vu⟩,iv⟩
  obtain ⟨w,move⟩ := Classical.axiomOfChoice choose
  let ξ : Env D n := ⟨w,fun _ => u⟩
  exact ⟨U,P,g,e,Q,su,ξ,u,leg',h.source p cp ok ρ ξ move,
    Fin.cases ty (fun i => comm (move i) (par i))⟩

end YesMetaZFC.SetTheory.InnerModel
