import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ShiftTableBound

/-! # 商中逐点像上确界以下的真理论传递
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' g P P' x y a b r δ A V : M.Domain}
variable {n z t h H D D' F F' q p u v w α β μ E E' B B' J L : M.Domain}
variable {s T c' U W G N V' H' U' A' ρ σ τ S' π ν θ L' G' R' p' q' : M.Domain}
variable {K J' r' ν' e' j' : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable {g h : Ru_kind M}
variable (shift : Ej_map_d k ω c X A R d H P e Y B S δ H' P' d' π g h)
include Z shift
variable (inj : Co_inj0_d L L' s)
    (src : Eu_quot_d k ω c X A R d H P L F G V U J c' A' R' g)
    (dst : Eu_quot_d k ω e Y B S δ H' P' L' F' G' V' U' J' e' B' S' h)
    (motion : Ej_motion_d shift L L' s G G' N)
    (sq : Ew_square_d J N J' τ)
include inj src dst motion sq
variable (tag : Ru_at_d k ω c X θ n g) (tag' : Ru_at_d k ω e Y β n h)
    (top : Ru_top_d k ω c X θ d n E ρ g)
    (ob : M.IsOrdinal β) (outrow : Rth_level_d k ω e Y β n E' σ)
    (lift : Rth_lift_d π E ρ E' σ)
include tag tag' top ob outrow lift

/-- 上确界以下的真表传递。a 和 x 都可以不在常值嵌入的值域内。
用同一对代表给出两边的真表，再在源商中用唯一性认回原来的 T。 -/
theoremₛ Ej_motion_d.below_l (old : Ew_diag_d d L J j) (new : Ew_diag_d δ L' J' j')
    (fn : M.IsSetFunctionFromTo I j' Y U')
    (elem : Spred_s0map_d I c' R' e' S' τ src.target.1 dst.target.1)
    (low : Rth_level_d k ω c' U α n D μ)
    (keep : Eu_preserve_d ω d L F J E θ D) (keep' : Eu_preserve_d ω δ L' F' J' E' β D')
    (img : Ra_image_union_d j ρ ν) (img' : Ra_image_union_d j' σ ν') :
    Rth_lift_d τ D ν D' ν' := by
  intro a b x y T W ab xy tw hit
  haveₛ⟨γ,gr,u,gu,au⟩ := (img _).mp hit.1
  haveₛ⟨_,_,oa,lx,_⟩ := src.order
  haveₛ⟨z,zx⟩ := src.source.model.1.2.1
  have ot := (top.height.nonempty_limit_l Z oa lx zx).1
  have lev := top.layer.theory
  have gx := lev.bound_subset_l top.height ot _ gr
  haveₛ⟨γ',gy,gg⟩ := shift.lang.map.inject.1.2.2 _ gx
  haveₛ⟨v,_,gv⟩ := fn.2.2 _ gy
  have uv := motion.diagonal_l Z shift inj src dst sq old new gg gu gv
  have bv := (elem.mem_l k src.target dst.target ab uv).mp au
  have gs := lift.bound_l lev shift.lang.map.inject.1 gr gg
  refine ⟨(img' _).mpr ⟨γ',gs,v,gv,bv⟩,?_⟩
  haveₛ⟨p,p',pa,pp,pb⟩ := (sq a b).mp ab
  haveₛ⟨q,q',qx,qq,qy⟩ := (sq x y).mp xy
  haveₛ⟨r,r',rr,left,right⟩ := motion.tables_l Z shift tag tag' top ob outrow lift
    src.measures.nonempty inj src.raw dst.raw gr gg pp qq
  haveₛ⟨rg,rg'⟩ := motion.1.bound_l rr
  haveₛ⟨t,_,rt⟩ := src.collapse.function.2.1 _ rg
  haveₛ⟨w,_,rw⟩ := dst.collapse.function.2.1 _ rg'
  have lt := left.collapse_l Z src old keep (ot.transitive _ (lev.unfold_l.2.1.sub_l ot _ gr)) gu au pa qx rt
  have high := right.collapse_l Z dst new keep' (ob.transitive _ (outrow.unfold_l.2.1.sub_l ob _ gs))
    gv bv pb qy rw
  obtain rfl := low.single_l lt hit.2
  exact elem.inject.1.1.2 _ _ _ ((sq _ _).mpr ⟨r,r',rt,rr,rw⟩) tw ▸ high

end YesMetaZFC.SetTheory.LargeCardinal
