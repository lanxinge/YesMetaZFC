import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemReplay
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery

/-! # 由种子集所在层给 Skolem 壳中的每个值取名

允许任意一批种子 D 和一个外加参数 p。若旧层含有 D 的每个成员，
就能在该层中存放整份实际程序、各行次序和根行编号。取值表仍可在大层中。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (hs : Spred_d I c X B S) (same : ∀ y, M.mem y X → (M.mem y A ↔ M.mem y B))
    (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L)
    (seed : ∀ y, M.mem y T ↔ M.mem y D ∨ y = p) (hull : Ra_sw_hull_d k ω A X L T H)
local_alias "N₀" => smdl_structure_l I (R := S) hs.1.2.1
include hw oa lx hs same og ord seed hull

theoremₛ Ra_sw_hull_d.defined_l (cu : Rd_closed_d U) (du : M.MemberSubset D U)
    (wu : M.MemberSubset ω U) (ux : M.MemberSubset U X) (xh : M.mem x H) :
    ∃ a n F r i m s, Ss1_formula_d I ω a n F r ∧ M.mem i ω ∧ M.mem m ω ∧ M.IsSetFunctionFromTo I s m U ∧
      ∀ z, M.mem z X → (Ssk_wit_d I ω c X p a i s z ↔ z = x) := by
  obtain_dep ⟨n,P,R,j,V,nw,pu,ru,fp,fr,fv,jx,rows⟩ := hull.program_l Z hw og ord cu du wu seed xh
  have px := hull.2.1.1 p (hull.1 p ((seed p).mpr (.inr rfl)))
  have nu := wu n nw
  have ju := wu j (hw.transitive k n nw j (fv.input_mem_of_pairMember jx))
  let η : Env N₀ 5 := ⟨fun i =>
    [⟨n,ux _ nu⟩,⟨P,ux _ pu⟩,⟨R,ux _ ru⟩,⟨j,ux _ ju⟩,⟨p,px⟩].get i,fun _ => ⟨p,px⟩⟩
  have low : ∀ i : Fin 4, M.mem (η.bound i.castSucc).val U :=
    Fin.cases nu (Fin.cases pu (Fin.cases ru (Fin.cases ju (fun i => i.elim0))))
  obtain_dep ⟨a,m,F,r,i,b,s,ha,iw,bw,fn,read⟩ :=
    pr_s1_default_query_l Z hw hs (ja_value_trans_l K lx) ux px nu
      pr_sp_replay_sigma1_l pr_sp_replay_closed_l η low rfl
  refine ⟨a,m,F,r,i,b,s,ha,iw,bw,fn,?_⟩
  intro z zx
  let y : N₀.Domain := ⟨z,zx⟩
  have run := pr_sp_replay_read_l Z hw oa lx og ord hs same (fun v h => ux _ (wu v h))
    (η.push y) nw fp fr (fv.mono_target_l I hull.2.1.1) rows
  exact (read y).trans (run.trans ⟨fun jz => fv.1.2 j _ _ jz jx,fun e => (show Rd_entry_d j z V from e.symm ▸ jx)⟩)

end YesMetaZFC.SetTheory.InnerModel
