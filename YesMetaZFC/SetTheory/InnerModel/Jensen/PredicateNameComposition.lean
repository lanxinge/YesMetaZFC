import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaNameQuery

/-! # 单值名字的有限代入

先合取各实参名字的求值证书与目标公式，再一次存在量化所有实参值。
若给定名字的值唯一，这个存在式就准确回放目标公式。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}

theoremₛ pr_s1_family_l {d n : Nat} {p : Formula 1 d} {q : Fin n → Formula 1 d}
    (hp : Pr_sigma1_d p) (cp : p.FreeClosed)
    (hq : ∀ i, Pr_sigma1_d (q i)) (cq : ∀ i, (q i).FreeClosed) :
    ∃ r : Formula 1 d, Pr_sigma1_d r ∧ r.FreeClosed ∧ ∀ {N : Structure.{u}} (ξ : Env N d),
      Formula.satisfies ξ r ↔ Formula.satisfies ξ p ∧ ∀ i, Formula.satisfies ξ (q i) := by
  induction n with
  | zero => exact ⟨p,hp,cp,fun _ => (and_iff_left fun i => i.elim0).symm⟩
  | succ n ih =>
    obtain ⟨r,hr,cr,tail⟩ := ih (q := fun i => q i.succ) (fun _ => hq _) (fun _ => cq _)
    obtain ⟨a,ha,ca,test⟩ := pr_s1_conj_l hr cr (hq 0) (cq 0)
    refine ⟨a,ha,ca,fun ξ => (test ξ).trans ?_⟩
    rw [tail]
    exact ⟨fun h => ⟨h.1.1,Fin.cases h.2 h.1.2⟩,fun h => ⟨⟨h.1,fun i => h.2 i.succ⟩,h.2 0⟩⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (tr : M.TransitiveSet X) (hs : Spred_d I c X B R)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include tr hs

/-- 新式的槽从前到后是候选值、d 个名字和原参数。 -/
theoremₛ rnm_compose_l {d} {φ : Formula 1 (d+1)} (hf : Pr_sigma1_d φ) (cf : φ.FreeClosed) :
    ∃ ψ : Formula 1 (d+2), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ (η : Env N₀ (d+2)) (ξ : Env N₀ d),
        (∀ i, Rnm_name_d k X B (η.bound (Fin.last (d+1))).val
          (η.bound i.castSucc.succ).val (ξ.bound i).val) →
        (Formula.satisfies η ψ ↔ Formula.satisfies (ξ.push (η.bound 0)) φ) := by
  obtain ⟨v,hv,cv,eval⟩ := rnm_value_formula_l Z hs tr
  let slot (i : Fin d) : Term (d+2+d) := .bound ⟨i.val,by omega⟩
  let old (i : Fin (d+2)) : Term (d+2+d) := .bound ⟨d+i.val,by omega⟩
  let arg : Fin (d+1) → Term (d+2+d) := Fin.cases (old 0) slot
  let call (i : Fin d) : Fin 3 → Term (d+2+d) :=
    Fin.cases (old i.castSucc.succ) (Fin.cases (slot i) (fun _ => old (Fin.last (d+1))))
  have ac i : (arg i).freeSupport = [] := Fin.cases rfl (fun _ => rfl) i
  have cc i j : (call i j).freeSupport = [] := Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) j
  obtain ⟨r,hr,cr,test⟩ := pr_s1_family_l (q := fun i => v.bind (call i)) (hf.bind_l arg)
    ((Definitional.Formula.freeClosed_bind_iff_of_closed arg ac φ).mpr cf) (fun i => hv.bind_l (call i))
    (fun i => (Definitional.Formula.freeClosed_bind_iff_of_closed _ (cc i) v).mpr cv)
  refine ⟨rt_exists_m d r,hr.rt_exists_l (n := d),(rt_exists_closed_l _).mpr cr,?_⟩
  intro η ξ names
  have row (x : Fin d → N₀.Domain) (i : Fin d) :
      Formula.satisfies (rt_push_d η d x) (v.bind (call i)) ↔
        Rnm_value_d k X B (η.bound (Fin.last (d+1))).val (η.bound i.castSucc.succ).val (x i).val := by
    let ρ : Env N₀ 3 := ⟨Fin.cases (η.bound i.castSucc.succ)
      (Fin.cases (x i) (fun _ => η.bound (Fin.last (d+1)))),η.free⟩
    refine (Formula.satisfies_bind_closed_l ⟨v,cv⟩ _ (old 0) (call i)).trans
      ((Formula.closed_env_l _ cv ?_).trans (eval ρ))
    exact funext (Fin.cases (rt_push_old_l η x i.castSucc.succ)
      (Fin.cases (rt_push_new_l η x i) (fun _ => rt_push_old_l η x (Fin.last (d+1)))))
  have body : Formula.satisfies (rt_push_d η d ξ.bound) (φ.bind arg) ↔
      Formula.satisfies (ξ.push (η.bound 0)) φ := by
    refine (Formula.satisfies_bind_closed_l ⟨φ,cf⟩ _ (old 0) arg).trans (Formula.closed_env_l _ cf ?_)
    exact funext (Fin.cases (rt_push_old_l η ξ.bound 0) (rt_push_new_l η ξ.bound))
  rw [rt_exists_sat_l]
  constructor
  · rintro ⟨x,h⟩
    have ⟨out,ok⟩ := (test _).mp h
    have eq : x = ξ.bound := funext fun i =>
      Subtype.ext ((names i).2 _ (x i).property ((row x i).mp (ok i)))
    exact body.mp (eq ▸ out)
  · exact fun h => ⟨ξ.bound,(test _).mpr ⟨body.mpr h,fun i => (row _ i).mpr (names i).1⟩⟩

end YesMetaZFC.SetTheory.InnerModel
