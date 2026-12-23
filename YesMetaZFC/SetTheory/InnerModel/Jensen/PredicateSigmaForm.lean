import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaNameQuery

/-! # 带有限参数的一级存在式及其代换
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {c X B R : M.Domain}

/-- n 个实参之外另有一列固定参数。量词在带谓词结构里解释，
自由实参和见证都直接以原模型中的对象书写。 -/
def Rs_def_d {I : kpair_convention_l.Interpretation M} {n : Nat}
    (model : Spred_d I c X B R) (Φ : (Fin n → M.Domain) → Prop) : Prop :=
  let N := smdl_structure_l I (R := R) model.1.2.1
  ∃ m, ∃ ρ : Env N m, ∃ φ : Formula 1 (m+n), Pr_sigma1_d φ ∧ φ.FreeClosed ∧
    ∀ v : Fin n → N.Domain, Formula.satisfies (rt_push_d ρ n v) φ ↔ Φ (fun i => (v i).val)

section
variable {N : Structure.{u}} {n m r s : Nat}

/-- 实参按 f 取列，参数按 g 放到更大的环境里。 -/
private theoremₛ rs_reindex_l (ρ : Env N m) (η : Env N r)
    (f : Fin n → Fin s) (g : Fin m → Fin r) (hg : ∀ i, η.bound (g i) = ρ.bound i)
    {φ : Formula 1 (m+n)} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    ∃ ψ : Formula 1 (r+s), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ v : Fin s → N.Domain, Formula.satisfies (rt_push_d η s v) ψ ↔
        Formula.satisfies (rt_push_d ρ n (fun i => v (f i))) φ := by
  let col (i : Fin (m+n)) : Fin (r+s) :=
    if h : i.val < n then ⟨(f ⟨i.val,h⟩).val,by omega⟩
    else ⟨s+(g ⟨i.val-n,by omega⟩).val,by omega⟩
  refine ⟨φ.rename col,pr.bind_l (fun i => .bound (col i)),
    (Definitional.Formula.freeClosed_rename col φ).mpr hc,fun v => ?_⟩
  rw [Formula.satisfies_rename]
  apply Formula.closed_env_l φ hc
  funext i
  change (rt_push_d η s v).bound (col i) = _
  unfold col
  split
  next hi =>
    exact (rt_push_new_l η v (f ⟨i.val,hi⟩)).trans
      (rt_push_new_l ρ (fun j => v (f j)) ⟨i.val,hi⟩).symm
  next hi =>
    let j : Fin m := ⟨i.val-n,by omega⟩
    have eq : (⟨n+j.val,by omega⟩ : Fin (m+n)) = i := Fin.ext (show n+(i.val-n) = i.val by omega)
    exact (rt_push_old_l η v (g j)).trans ((hg j).trans
      ((rt_push_old_l ρ (fun l => v (f l)) j).symm.trans (congrArg _ eq)))
end

variable {I : kpair_convention_l.Interpretation M} {model : Spred_d I c X B R}
variable {n m : Nat} {Φ Ψ : (Fin n → M.Domain) → Prop}
local_alias "N" => smdl_structure_l I (R := R) model.1.2.1

theoremₛ Rs_def_d.congr_l (h : Rs_def_d model Φ)
    (eq : ∀ v, (∀ i, M.mem (v i) X) → (Φ v ↔ Ψ v)) : Rs_def_d model Ψ := by
  haveₛ⟨_,ρ,φ,p,cl,read⟩ := h
  exact ⟨_,ρ,φ,p,cl,fun v => (read v).trans (eq _ (fun i => (v i).property))⟩

theoremₛ Rs_def_d.reindex_l (h : Rs_def_d model Φ) (f : Fin n → Fin m) :
    Rs_def_d model (n := m) (fun v => Φ (fun i => v (f i))) := by
  haveₛ⟨_,ρ,_,pr,hc,read⟩ := h
  haveₛ⟨ψ,p,c,eq⟩ := rs_reindex_l ρ ρ f id (fun _ => rfl) pr hc
  exact ⟨_,ρ,ψ,p,c,fun v => (eq v).trans (read _)⟩

/-- 两个存在式的参数可完全不同，合并时只共享实参。 -/
theoremₛ Rs_def_d.and_l (h : Rs_def_d model Φ) (g : Rs_def_d model Ψ) :
    Rs_def_d model (fun v => Φ v ∧ Ψ v) := by
  haveₛ⟨r,ρ,_,pr,hc,left⟩ := h
  haveₛ⟨s,σ,_,qr,gc,right⟩ := g
  let η : Env N (r+s) := ⟨Fin.addCases ρ.bound σ.bound,ρ.free⟩
  haveₛ⟨φ,p,c,a⟩ := rs_reindex_l ρ η id (fun i => i.castAdd s) (by intro i; simp only [η,Fin.addCases_left]) pr hc
  haveₛ⟨ψ,q,d,b⟩ := rs_reindex_l σ η id (Fin.natAdd r) (by intro i; simp only [η,Fin.addCases_right]) qr gc
  haveₛ⟨χ,e,l,eq⟩ := pr_s1_conj_l.{u} p c q d
  exact ⟨_,η,χ,e,l,fun v => (eq _).trans (and_congr ((a v).trans (left v)) ((b v).trans (right v)))⟩

theoremₛ Rs_def_d.exists_l {F : (Fin (n+1) → M.Domain) → Prop} (h : Rs_def_d model F) :
    Rs_def_d model (n := n) (fun v => ∃ x, M.mem x X ∧ F (Fin.cases x v)) := by
  haveₛ⟨r,ρ,φ,pr,hc,read⟩ := h
  refine ⟨r,ρ,.existsE φ,.existsE pr,hc,fun v => ?_⟩
  have eval (x : N.Domain) : Formula.satisfies ((rt_push_d ρ n v).push x) φ ↔
      F (Fin.cases x.val (fun i => (v i).val)) := by
    have eq : (fun i => ((Fin.cases x v : Fin (n+1) → N.Domain) i).val) =
        Fin.cases x.val (fun i => (v i).val) := funext (Fin.cases rfl fun _ => rfl)
    simpa only [rt_push_d,Fin.cases_succ,Fin.cases_zero,eq] using read (Fin.cases x v)
  rw [Formula.satisfies_exists_iff]
  exact ⟨fun ⟨x,t⟩ => ⟨x.val,x.property,(eval x).mp t⟩,
    fun ⟨x,xx,t⟩ => ⟨⟨x,xx⟩,(eval _).mpr t⟩⟩

end YesMetaZFC.SetTheory.InnerModel
