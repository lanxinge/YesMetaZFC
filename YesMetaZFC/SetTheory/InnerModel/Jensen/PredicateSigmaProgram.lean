import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaGraph

/-! # 可定义二元关系的统一程序
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X c R j i x y a b r n z t F u v w η m v' B s : M.Domain}
variable {N ρ K Φ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hs : Spred_d I c X B R)
local_alias "N" => smdl_structure_l I (R := R) hs.1.2.1
include Z hs

/-- 把二元存在关系编成一个固定程序。返回值取第零槽，
变化的输入放到末槽，从而整列常参数只编一次。 -/
theoremₛ Rs_def_d.binary_program_l (hw : M.IsOmega ω) (tr : M.TransitiveSet X) (closed : Rd_closed_d X)
    {Φ : M.Domain → M.Domain → Prop}
    (test : Rs_def_d hs (n := 2) (fun v => Φ (v 0) (v 1))) :
    ∃ a n F r i s, Ss1_formula_d I ω a n F r ∧ M.mem i ω ∧ M.mem s X ∧
      ∀ x y, M.mem x X → M.mem y X → (Ssk_wit_d I ω c X x a i s y ↔ Φ y x) := by
  haveₛ⟨m,ρ,φ,pr,cl,read⟩ := test
  let rot : Fin (m+2) → Fin (m+2) :=
    Fin.cases 0 (Fin.cases (Fin.last (m+1)) (fun j => j.castSucc.succ))
  haveₛ⟨a,n,F,r,v,ha,num,compile⟩ := pr_s1_code_l I Z hw
    (pr.bind_l (fun i => .bound (rot i))) ((Definitional.Formula.freeClosed_rename rot φ).mpr cl)
  let w (i : Fin (m+1)) := v i.castSucc
  let u : Fin (m+1) → M.Domain := Fin.cases (ρ.free 0).val (fun i => (ρ.bound i).val)
  haveₛ⟨b,s,nb,fn,args⟩ := ra_s1_assign_l Z hw w u (fun j => num j.castSucc)
    (Fin.cases (ρ.free 0).property fun i => (ρ.bound i).property)
  have sx := rd_finite_seq_mem_l Z hw closed (ρ.free 0).property (num_mem_l Z.1 hw nb) fn
  refine ⟨a,n,F,r,v 0,s,ha,num_mem_l Z.1 hw (num 0),sx,fun x y xx yx => ?_⟩
  let t : N.Domain := ⟨x,xx⟩
  let η : Env N (m+1) := ⟨Fin.lastCases t ρ.bound,ρ.free⟩
  have old (j : Fin m) : η.bound j.castSucc = ρ.bound j :=
    Fin.lastCases_castSucc (motive := fun _ => N.Domain) (last := t) (cast := ρ.bound) j
  let v' : Fin 2 → N.Domain := Fin.cases ⟨y,yx⟩ (fun _ => ⟨x,xx⟩)
  have vals (i : Fin m) : Rd_entry_d (v i.succ.castSucc) (η.bound i.castSucc).val s := by
    rw [old]
    exact args i.succ
  have last : (η.bound (Fin.last m)).val = x :=
    congrArg (fun z : N.Domain => z.val) (Fin.lastCases_last (motive := fun _ => N.Domain)
      (last := t) (cast := ρ.bound))
  apply (compile.default_read_l Z hw hs tr xx ha.1 num nb fn η vals last ⟨y,yx⟩).trans
  change Formula.satisfies _ (φ.rename rot) ↔ _
  rw [Formula.satisfies_rename]
  refine (Formula.closed_env_l φ cl ?_).trans (read v')
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  revert j
  refine Fin.cases ?_ (fun j => ?_)
  · change η.bound (Fin.last m) = ⟨x,xx⟩
    exact Subtype.ext last
  · change η.bound j.castSucc = ρ.bound j
    exact old j

end YesMetaZFC.SetTheory.InnerModel
