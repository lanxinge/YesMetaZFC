import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateNameClosure

/-! # 自嵌入下的单值名字原像

若像由给定参数和一批名字逐点生成，且参数和名字都可拉回，
则原像参数与拉回的名字生成整个源。逐一送出任意竞争取值即可检验唯一性。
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

variable (tr : M.TransitiveSet Y) (hs : Spred_d I c Y B R)
    (emb : Spred_s1map_d I c R c R j hs.1 hs.1)
local_alias "N₀" => smdl_structure_l I (R := R) hs.1.2.1
include tr hs emb

theoremₛ Spred_s1map_d.name_value_l (vv : Rd_entry_d v v' j)
    (ss : Rd_entry_d s t j) (xy : Rd_entry_d x y j) :
    Rnm_value_d k Y B s v x ↔ Rnm_value_d k Y B t v' y := by
  obtain ⟨φ,pr,cf,read⟩ := rnm_value_formula_l Z hs tr
  let η := envₛ[N₀ | v, x, s]
  let ξ := envₛ[N₀ | v', y, t]
  have all : ∀ i, Rd_entry_d (η.bound i).val (ξ.bound i).val j := by rowₛ
  exact (read η).symm.trans ((emb.source φ cf pr η ξ all).trans (read ξ))

theoremₛ Rnm_hull_d.preimage_l (ss : Rd_entry_d s t j)
    (im : ∀ x, M.mem x Y → ∃ y, M.mem y H ∧ Rd_entry_d x y j)
    (pre : ∀ w, M.mem w V → ∃ v, M.mem v U ∧ Rd_entry_d v w j)
    (hull : Rnm_hull_d k Y B t V H) : Rnm_hull_d k Y B s U Y := by
  intro x
  refine ⟨fun xx => ⟨xx,?_⟩,And.left⟩
  obtain_dep ⟨y,yh,xy⟩ := im x xx
  obtain_dep ⟨_,w,wv,name⟩ := (hull y).mp yh
  obtain_dep ⟨v,vu,vw⟩ := pre w wv
  refine ⟨v,vu,(emb.name_value_l Z tr hs vw ss xy).mpr name.1,?_⟩
  intro z zy val
  obtain_dep ⟨u,uy,zu⟩ := emb.inject.1.2.2 z zy
  have eq := name.2 u uy ((emb.name_value_l Z tr hs vw ss zu).mp val)
  exact emb.inject.2 z x y (eq ▸ zu) xy

end YesMetaZFC.SetTheory.InnerModel
