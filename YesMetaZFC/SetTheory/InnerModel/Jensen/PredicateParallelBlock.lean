import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParallelRelation
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeLineBlock

/-! # 单表存在块的共同定义
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X Y c e R S j i a A n D p v w β η m E B T σ τ : M.Domain}
variable {θ K l : M.Domain}

/-- 将存在块的三个见证槽和同一低级输入 w 核对。 -/
def Rj_unpack_d {Jp : kpair_convention_l.Interpretation M} (sx : Spred_d Jp c X A R)
    {l : Nat} (φ : Formula 1 (l+3)) (v : Fin (l+1) → M.Domain) : Prop :=
  ∃ T, M.mem T X ∧ ∃ p, M.mem p X ∧ ∃ a, M.mem a X ∧ Rd_triple_d (v 0) a p T ∧
    Rs_sat_d sx φ (Fin.cases a (Fin.cases p (Fin.cases T (fun i => v i.succ))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {sx : Spred_d I c X A R} {sy : Spred_d I e Y B S} {l : Nat} {φ : Formula 1 (l+3)}
include Z

private theoremₛ rj_unpack_l :
    Rj_val_d X (.step θ m D σ) (Rg_block_d sx D σ φ) (Rj_unpack_d sx φ) := by
  intro v _
  constructor
  · rintro ⟨T,tx,p,px,a,ax,hit,as',read⟩
    haveₛ⟨w,tag⟩ := pc_triple_exists_l k a p T
    exact ⟨w,⟨a,as',p,px,T,tx,read,tag⟩,T,tx,p,px,a,ax,tag,hit⟩
  rintro ⟨w,⟨a,as',p,px,T,tx,read,tag⟩,_,_,_,_,_,ax,key,hit⟩
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l key
  exact ⟨T,tx,p,px,a,ax,hit,as',read⟩

/-- 在同一行的两个后继语言中，任意元数的单表存在块由同一个定义给出。 -/
theoremₛ rj_block_l (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (fn : M.IsSetFunctionFromTo I j X Y)
    (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    Rj_def_d sx sy j (.step θ m D σ) (.step β n E τ)
      (Rg_block_d sx D σ φ) (Rg_block_d sy E τ φ) := by
  have tag : Rj_form_d sx sy (l := 4)
      (fun v => Rd_triple_d (v 3) (v 0) (v 1) (v 2)) (fun v => Rd_triple_d (v 3) (v 0) (v 1) (v 2)) :=
    rj_delta_l Z sx sy tx ty (set! (a p T w) ⟪⌜rd_triple0_m⌝ₚ(w,a,p,T)⟫) (rd_triple0_delta_l ..)
      (by closedₛ) (fun _ => rd_triple0_sat_l Z.1 ..)
  have matrix : Rj_form_d sx sy (Rs_sat_d sx φ) (Rs_sat_d sy φ) :=
    ⟨φ,pr,hc,fun η => (rs_sat_iff_l sx hc η).symm,fun η => (rs_sat_iff_l sy hc η).symm⟩
  let col : Fin (l+3) → Fin (l+4) := Fin.cases 0 (Fin.cases 1 (Fin.cases 2 fun i => i.succ.succ.succ.succ))
  have key := tag.rename_l (fun i => ([0,1,2,3] : List (Fin (l+4))).get i)
  have eq (a p T : M.Domain) (v : Fin (l+1) → M.Domain) :
      (fun i => Fin.cases a (Fin.cases p (Fin.cases T v)) (col i)) =
        (Fin.cases a (Fin.cases p (Fin.cases T (fun i => v i.succ))) : Fin (l+3) → M.Domain) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))
  have both : Rj_form_d sx sy (Rj_unpack_d sx φ) (Rj_unpack_d sy φ) := by
    refine (key.and_l (matrix.rename_l col)).ex_l.ex_l.ex_l.congr_l (fun v _ => ?_) (fun v _ => ?_)
    all_goals
      simp only [eq]
      rfl
  exact ⟨_,_,both.open_l fn,rj_unpack_l Z,rj_unpack_l Z⟩

end YesMetaZFC.SetTheory.InnerModel
