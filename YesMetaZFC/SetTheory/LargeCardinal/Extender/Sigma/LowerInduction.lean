import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.ProjectionImage
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Sigma.NextRow

/-! # 高次商中全部低级投射与整表
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c R S j d f P i x b r A V n h H D F u v : M.Domain}
variable {β m E E' B J L Q U W G A' ρ σ τ ν θ K C ρ₀ : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (act : Eu_action_d k ω c X B R d H P L F G Q Y J b U S j (.step θ m D σ))
include Z act

/-- 在模型内部对纯理论行号作归纳。从错误行中取最小者，
它的前驱在代表允许的行号以下，因而有选择整份见证所需的那一次升阶。 -/
theoremₛ Eu_action_d.preserve_l (ht : Ra_height_d β Y)
    (lev : Rth_level_d k ω c X θ n A ρ) (nm : M.MemberSubset n m)
    (dst : Rth_level_d k ω b Y β n E τ) : Eu_preserve_d ω d L F J A θ E := by
  have uq := act.quot
  have hw := uq.source.omega
  have om := hw.members_areOrdinals k _ uq.source.ready.2.layer.theory.unfold_l.1
  haveₛ⟨_,_,oa,lx,_⟩ := uq.order
  haveₛ⟨x,xx⟩ := uq.source.model.1.2.1
  have ot := (uq.source.ready.1.nonempty_limit_l Z oa lx xx).1
  letₛ f := ⟪succₛ(m)⟫
  obtainₛ W,read := ⟪i ∈ f | ∃ C u V v, Rth_level_d(ω,c,X,θ,i,C,u) ∧
    Rth_level_d(ω,b,Y,β,i,V,v) ∧ ¬ Eu_preserve_d(ω,d,L,F,J,C,θ,V)⟫
  have nf : M.mem n f := by
    rcases KP.ordinal_trichotomy_l k (hw.members_areOrdinals k _ lev.unfold_l.1) om with eq | lt | gt
    · exact eq.symm ▸ hf.predecessor_mem
    · exact (hf _).mpr (.inl lt)
    exact (KP.mem_irrefl_d k m (nm _ gt)).elim
  apply Classical.byContradiction
  intro fail
  haveₛ⟨i,iw,least⟩ := KP.mem_minimal_exists_d k ⟨n,(read n).mpr ⟨nf,A,ρ,E,τ,lev,dst,fail⟩⟩
  haveₛ⟨fi,C,u,V,v,left,right,bad⟩ := (read i).mp iw
  rcases left.unfold_l.2.2 with ⟨zero,base⟩ | ⟨r,ri,A',ρ₀,succ,low,next⟩
  · exact bad (uq.preserve_zero_l Z ht uq.source.ready.1 base (right.zero_l zero))
  have rm : M.mem r m := ((hf i).mp fi).elim (fun im => om.transitive _ im _ ri) (fun h => (h r).mp ri)
  haveₛ⟨E',ν,low',next'⟩ := right.prev_l hw succ
  have keep : Eu_preserve_d ω d L F J A' θ E' := Classical.byContradiction fun err =>
    least r ((read r).mpr ⟨(hf _).mpr (.inl rm),A',ρ₀,E',ν,low,low',err⟩) ri
  have img := act.projection_image_l Z ht low (om.transitive _ rm) low' keep
  exact bad (uq.preserve_next_l Z ht low low' (.inl rm) img
    (keep.restrict_l (low.unfold_l.2.1.sub_l ot)) next next')

/-- 作用次数以下的每一投射都是对象像或满高度。 -/
theoremₛ Eu_action_d.image_l (ht : Ra_height_d β Y)
    (lev : Rth_level_d k ω c X θ n A ρ) (nm : M.MemberSubset n m)
    (dst : Rth_level_d k ω b Y β n E τ) : Eu_image_d ω X Y d L F J j ρ τ :=
  act.projection_image_l Z ht lev nm dst (act.preserve_l Z ht lev nm dst)

end YesMetaZFC.SetTheory.LargeCardinal
