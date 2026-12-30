import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaSelection
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensationBound

/-! # 最小选值给出的单值闭包

种子含构造谓词或解释结构直接标出构造谓词时，都能恢复规范顺序。
每次内部 Σ₁ 问题的第一个成功包给出单值定义，
所以取全部单值结果无需再把选值图加入语言。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g h l : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (ly : Ja_value_d A β Y)
    (hs : Spred_d I c Y B R) (cl : Ra_closed_d B Y)
    (cv : Rd_closed_d V) (wv : M.MemberSubset ω V) (vy : M.MemberSubset V Y)
    (access : M.mem A V ∨ Rwc_marker_d Y A B) (sy : M.mem s Y) (hull : Rnm_hull_d k Y B s V H)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hw ob ly hs cl cv wv vy access sy hull

theoremₛ Rnm_hull_d.internal_l : Rw_hull_d k ω c Y H := by
  haveₛ ch := hull.rud_l via []
  have hy := hull.sub_l
  have vh := hull.seed_l cv vy
  have wh : M.MemberSubset ω H := fun i iw => vh _ (wv i iw)
  haveₛ⟨γ,L,og,ord⟩ := ja_order_rep_l Z ob ly
  have wo := (ra_order_coherence_l K og ord).2.1
  refine ⟨hy,wh,ch,?_⟩
  rintro u uh a n F r ha i iw v vH ⟨x,xy,yes⟩
  have ah := rd_sformula_mem_l Z hw ch wh ha.1
  have sk := Ra_sw_val_d.realizes_l Z hw ob ly hs cl wo ha (hy _ ah) (hy _ uh) iw (s := v)
  obtain ⟨y,val⟩ := sk.2 ⟨⟨x,xy⟩,yes⟩
  refine ⟨y.val,?_,sk.1 y val⟩
  have single (z : N₀.Domain) : Ra_sw_val_d k B Y L u a i v z.val ↔ z.val = y.val :=
    ⟨fun h => h.unique_l val wo,fun eq => eq.symm ▸ val⟩
  rcases access with av | mark
  · obtain ⟨φ,pr,cf,read⟩ := fillₛ ra_sw_parameter_l via []
    let η : Env N₀ 5 := ⟨fun j =>
      [⟨u,hy _ uh⟩,⟨a,hy _ ah⟩,⟨i,hy _ (wh _ iw)⟩,⟨v,hy _ vH⟩,⟨A,vy _ av⟩].get j,fun _ => y⟩
    exact hull.unique_value_l Z hw ob ly hs cl cv wv vy sy pr cf η (by rowₛ) y.property
      (fun z => (read (η.push z) rfl).trans (single z))
  have old := mark.form_l Z hs (ja_value_trans_l K ly) cl
  haveₛ⟨φ,pr,cf,read⟩ := (rp_rules_l hs).skolem_l Z hs ob ly og ord cl old
  let η : Env N₀ 4 := envₛ[⟨u,hy _ uh⟩,⟨a,hy _ ah⟩,⟨i,hy _ (wh _ iw)⟩,⟨v,hy _ vH⟩]
  exact hull.unique_value_l Z hw ob ly hs cl cv wv vy sy pr cf η (by rowₛ) y.property
    (fun z => (read (η.push z)).trans (single z))

end YesMetaZFC.SetTheory.InnerModel
