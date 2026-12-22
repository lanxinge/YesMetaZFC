import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateDiagramTrace

/-! # 在壳的截面上限制坍塌图

设 F 把 H 坍塌到 Z₀，且 F(V)=T。若 U=H∩V，
原图限制到 U 就是 U 到 T 的满坍塌，连同 V 上任意额外谓词的像一起给出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}
variable {C E L N d f g : M.Domain}
variable {e e' x' y' f' g' u' v' p' q' t' r' : M.Domain}
variable {Y O W' L' b' a' : M.Domain}
variable {A' B' C' D' N' T' X' Z₀ J : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ rw_restrict_l (tz : M.TransitiveSet Z₀) (iso : Mc_iso_d H Z₀ F)
    (inv : ∀ x y, Rd_entry_d y x j ↔ Rd_entry_d x y F)
    (vt : Rd_entry_d V T F) (tt : M.TransitiveSet T)
    (uv : M.MemberSubset U V) (low : ∀ x, M.mem x V → (M.mem x H ↔ M.mem x U))
    (ev : M.MemberSubset E V) :
    ∃ P G, Rwc_iso_d U E T P G ∧ M.MemberSubset P T ∧
      ∀ x y, M.mem x T → Rd_entry_d x y j → (M.mem x P ↔ M.mem y E) := by
  obtainₛ G,res := ⟪F ↾ U⟫ using I
  have uh : M.MemberSubset U H := fun x h => (low x (uv x h)).mpr h
  have fn := fn0_of_function_l k (res.isSetFunctionFromTo (fn0_function_l k iso.function) uh)
  have edge {x y} (xy : Rd_entry_d x y G) := ((res.2 x y).mp xy).2
  have out x y (xy : Rd_entry_d x y G) :=
    (iso.member x V y T (edge xy) vt).mp (uv x (fn.bound_l xy).1)
  have onto y (yt : M.mem y T) : ∃ x, Rd_entry_d x y G := by
    obtain_dep ⟨x,xy⟩ := iso.onto y (tz _ (iso.function.bound_l vt).2 y yt)
    have xv := (iso.member x V y T xy vt).mpr yt
    exact ⟨x,(res.2 x y).mpr ⟨(low x xv).mp (iso.function.bound_l xy).1,xy⟩⟩
  have restricted : Mc_iso_d U T G :=
    ⟨⟨fn.retarget_l out,onto,fun x y a b xa yb => iso.member x y a b (edge xa) (edge yb)⟩,
      fun x y a xa ya => iso.injective x y a (edge xa) (edge ya)⟩
  obtainₛ P,read := ⟪y ∈ T | ∃ x ∈ E, rd_entry0_sat_l(x,y,G)⟫
  have image y : M.mem y P ↔ ∃ x, M.mem x E ∧ Rd_entry_d x y G :=
    (read y).trans ⟨And.right,fun h => ⟨h.elim fun _ p => out _ _ p.2,h⟩⟩
  refine ⟨P,G,rwc_iso_iff_l.mpr ⟨tt,restricted,image⟩,fun _ h => ((read _).mp h).1,?_⟩
  intro x y _ xy
  have yx := (inv y x).mp xy
  refine (image x).trans ⟨?_,fun h => ⟨y,h,(res.2 _ _).mpr
    ⟨(low _ (ev _ h)).mp (iso.function.bound_l yx).1,yx⟩⟩⟩
  rintro ⟨z,h,zx⟩
  exact iso.injective z y x (edge zx) yx ▸ h

end YesMetaZFC.SetTheory.InnerModel
