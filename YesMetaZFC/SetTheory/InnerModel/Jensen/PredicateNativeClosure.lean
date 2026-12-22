import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCondensationBound

/-! # 以构造谓词为常量的单值闭包

只要种子中已经有构造谓词 A，就能在另一份可截取谓词 B 的语言里
指定 A 的规范顺序。每次内部 Σ₁ 问题的第一个成功包给出单值定义，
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
    (av : M.mem A V) (sy : M.mem s Y) (hull : Rnm_hull_d k Y B s V H)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include hw ob ly hs cl cv wv vy av sy hull

theoremₛ Rnm_hull_d.internal_l : Rw_hull_d k ω c Y H := by
  have ch := hull.rud_l Z hw ob ly hs cl cv wv vy sy
  have hy := hull.sub_l
  have vh := hull.seed_l cv vy
  have wh : M.MemberSubset ω H := fun i iw => vh _ (wv i iw)
  obtain_dep ⟨γ,L,og,ord⟩ := ja_order_rep_l Z ob ly
  have wo := (ra_order_coherence_l K og ord).2.1
  obtain ⟨φ,pr,cf,read⟩ := ra_sw_parameter_l Z ob ly og ord hs cl
  refine ⟨hy,wh,ch,?_⟩
  rintro u uh a n F r ha i iw v vH ⟨x,xy,yes⟩
  have ah := rd_sformula_mem_l Z hw ch wh ha.1
  have sk := Ra_sw_val_d.realizes_l Z hw ob ly hs cl wo ha (hy _ ah) (hy _ uh) iw (s := v)
  obtain ⟨y,val⟩ := sk.2 ⟨⟨x,xy⟩,yes⟩
  let η : Env N₀ 5 := ⟨fun j =>
    [⟨u,hy _ uh⟩,⟨a,hy _ ah⟩,⟨i,hy _ (wh _ iw)⟩,⟨v,hy _ vH⟩,⟨A,vy _ av⟩].get j,fun _ => y⟩
  have inside : ∀ j, M.mem (η.bound j).val H :=
    Fin.cases uh (Fin.cases ah (Fin.cases (wh i iw) (Fin.cases vH (Fin.cases (vh _ av) (fun j => j.elim0)))))
  refine ⟨y.val,?_,sk.1 y val⟩
  apply hull.unique_value_l Z hw ob ly hs cl cv wv vy sy pr cf η inside y.property
  intro z
  have sat : Formula.satisfies (η.push z) φ ↔ Ra_sw_val_d k B Y L u a i v z.val := read (η.push z) rfl
  exact sat.trans ⟨fun h => h.unique_l val wo,fun eq => eq.symm ▸ val⟩

end YesMetaZFC.SetTheory.InnerModel
