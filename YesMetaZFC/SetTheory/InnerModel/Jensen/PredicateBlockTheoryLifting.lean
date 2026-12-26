import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBlockLowerGrades
import YesMetaZFC.SetTheory.Card.FiniteOrdinal

/-! # 从真理论传递推出一级初等性及降次
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f i x a b r δ A V n z h D F : M.Domain}
variable {β η m E B B' Q U W ξ V' W' A' ρ σ τ ν θ K σ' ν' l : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω) (lx : Ra_level_d A' X) (ly : Ra_level_d B' Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (cx : Ra_closed_d A X) (cy : Ra_closed_d B Y)
    (hx : Ra_height_d θ X) (hy : Ra_height_d β Y)
    (map : Spred_s0map_d I c R e S j sx.1 sy.1)
    (lev : Rth_level_d k ω c X θ n D ρ) (dst : Rth_level_d k ω e Y β n E τ)
    (lift : Rth_lift_d j D ρ E τ) (ar : M.mem a ρ) (xa : M.mem x a)
include Z hw lx ly sx sy cx cy hx hy map lev dst lift ar xa

/-- 在任意非空低界读高一行的理论，可以同时恢复前一行的块初等性和真表传递。 -/
theoremₛ Rth_lift_d.previous_l (su : M.SuccessorOf n m)
    (src : Rth_level_d k ω c X θ m V σ) (out : Rth_level_d k ω e Y β m W ν) :
    Rg_map_d sx sy V σ W ν j ∧ Rth_lift_d j V σ W ν := by
  haveₛ⟨_,oa,left⟩ := lx
  haveₛ⟨_,ob,right⟩ := ly
  haveₛ⟨_,xx⟩ := sx.1.2.1
  haveₛ⟨_,yy⟩ := sy.1.2.1
  have tx := ja_value_trans_l K left
  have ty := ja_value_trans_l K right
  have ot := (hx.nonempty_limit_l Z oa left xx).1
  have og := (hy.nonempty_limit_l Z ob right yy).1
  haveₛ⟨_,_,prev,next⟩ := lev.prev_l hw su
  haveₛ⟨_,_,prev',next'⟩ := dst.prev_l hw su
  obtain ⟨rfl,rfl⟩ := src.unique_l Z hw ot prev
  obtain ⟨rfl,rfl⟩ := out.unique_l Z hw og prev'
  haveₛ⟨ax,ord⟩ := (hx _).mp (lev.unfold_l.2.1.sub_l ot _ ar)
  have delta : Ra_delta_map_d k X Y j := ⟨map.inject,fun {_ _} d h => map.base_l I k sx sy tx ty d h⟩
  have blocks : Rg_map_d sx sy V σ W ν j := fun {_ _} pr cl {_ _} val =>
    lift.blocks_l Z hw oa left ob right sx sy cx cy (src.bound_subset_l hx ot)
      (out.bound_subset_l hy og) delta lev next next' ar xa ord ax pr cl val
  exact ⟨blocks,Rg_map_d.lift_l Z sx sy tx ty map.inject.1 blocks⟩

/-- 只需一个非空低界，不要求整个 ω 低于投射。
一级直接读实参记录，其他各级用前一行的存在块并忽略三格理论输入。 -/
theoremₛ Rth_lift_d.elementary_l : Spred_s1map_d I c R e S j sx.1 sy.1 := by
  haveₛ⟨_,oa,left⟩ := id lx
  haveₛ⟨_,ob,right⟩ := id ly
  haveₛ⟨_,xx⟩ := sx.1.2.1
  haveₛ⟨_,yy⟩ := sy.1.2.1
  have ot := hx.nonempty_limit_l Z oa left xx
  have og := hy.nonempty_limit_l Z ob right yy
  rcases lev.unfold_l.2.2 with ⟨zero,_⟩ | ⟨m,_,V,σ,su,src,_⟩
  · exact lift.first_l Z hw sx sy (ja_value_trans_l K left) (ja_value_trans_l K right)
      cx.1 cy.1 map hx zero lev dst ar xa ot.1
  haveₛ⟨W,ν,out,_⟩ := dst.prev_l hw su
  haveₛ⟨blocks,_⟩ := lift.previous_l Z hw lx ly sx sy cx cy hx hy map lev dst ar xa su src out
  refine ⟨map.inject,?_⟩
  intro l φ cl pr η ξ val
  let f : Fin l → Fin (l+3) := fun i => i.succ.succ.succ
  have program := pr.bind_l fun i => Term.bound (f i)
  have closed := (Definitional.Formula.freeClosed_rename f φ).mpr cl
  exact (src.ignore_l Z hw hx ot sx cl η).symm.trans
    ((blocks program closed val).trans (out.ignore_l Z hw hy og sy cl ξ))

/-- 沿模型内部的行号降次。若未能恢复指定的较低行，则在两行严格之间
必有一个投射，连一个非空序数都不包含。取最大坏行只用内部有限性。 -/
theoremₛ Rth_lift_d.lower_l (mn : M.mem m n) (src : Rth_level_d k ω c X θ m V σ)
    (out : Rth_level_d k ω e Y β m W ν) :
    (Rg_map_d sx sy V σ W ν j ∧ Rth_lift_d j V σ W ν) ∨
      ∃ i U δ, M.mem m i ∧ M.mem i n ∧ Rth_level_d k ω c X θ i U δ ∧
        ∀ b, M.mem b δ → ∀ z, ¬ M.mem z b := by
  haveₛ⟨_,oa,left⟩ := id lx
  haveₛ⟨_,ob,right⟩ := id ly
  haveₛ⟨_,xx⟩ := sx.1.2.1
  haveₛ⟨_,yy⟩ := sy.1.2.1
  have ot := (hx.nonempty_limit_l Z oa left xx).1
  have og := (hy.nonempty_limit_l Z ob right yy).1
  have nw := lev.unfold_l.1
  have on := hw.members_areOrdinals k _ nw
  letₛ F := ⟪r ∈ n | r = m ∨
    (m ∈ r ∧ ∃ U δ Q ξ, Rth_level_d(ω,c,X,θ,r,U,δ) ∧
      Rth_level_d(ω,e,Y,β,r,Q,ξ) ∧ ¬ Rth_lift_d(j,U,δ,Q,ξ))⟫
  have sub : M.MemberSubset F n := fun _ h => ((hF _).mp h).1
  have fin : Finite_d I ω n := ⟨n,nw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩
  have mf := (hF m).mpr ⟨mn,.inl rfl⟩
  haveₛ⟨r,rf,top⟩ := ZF.finite_max_l I Z hw on (ZF.finite_subset_l I Z fin sub) sub ⟨m,mf⟩
  have rn := sub _ rf
  haveₛ⟨i,oi,su⟩ := KP.ordinal_successor_l k (on.mem rn)
  have mi := (su _).mpr ((top _ mf).imp_right fun eq z => by rw [eq])
  have le : M.MemberSubset i n := by
    intro z zi
    rcases (su z).mp zi with zr | eq
    · exact on.transitive _ rn _ zr
    exact (Z.1.eq_of_same_members _ _ eq).symm ▸ rn
  have next : i = n ∨ M.mem i n :=
    (KP.ordinal_trichotomy_l k oi on).imp_right fun h =>
      h.resolve_right fun ni => KP.mem_irrefl_d k n (le _ ni)
  have iw : M.mem i ω := next.elim (fun eq => eq.symm ▸ nw) ((hw.isOrdinal k).transitive _ nw _)
  haveₛ⟨U,δ,up⟩ := rth_level_exists_l Z hw ot c X i iw
  haveₛ⟨Q,ξ,up'⟩ := rth_level_exists_l Z hw og e Y i iw
  have send : Rth_lift_d j U δ Q ξ := by
    rcases next with eq | inn
    · subst i
      obtain ⟨rfl,rfl⟩ := up.unique_l Z hw ot lev
      obtain ⟨rfl,rfl⟩ := up'.unique_l Z hw og dst
      exact lift
    apply Classical.byContradiction
    intro fail
    have if' := (hF _).mpr ⟨inn,.inr ⟨mi,U,δ,Q,ξ,up,up',fail⟩⟩
    exact KP.mem_irrefl_d k i ((top _ if').elim
      (fun ir => oi.transitive _ su.predecessor_mem _ ir) (fun eq => eq.symm ▸ su.predecessor_mem))
  by_cases wide : ∃ b, M.mem b δ ∧ ∃ z, M.mem z b
  · obtain ⟨b,bd,z,zb⟩ := wide
    rcases ((hF _).mp rf).2 with eq | ⟨_,V',σ',W',ν',lo,lo',fail⟩
    · subst r
      exact .inl (send.previous_l Z hw lx ly sx sy cx cy hx hy map up up' bd zb su src out)
    exact (fail (send.previous_l Z hw lx ly sx sy cx cy hx hy map up up' bd zb su lo lo').2).elim
  have inn := next.resolve_left fun eq => by
    subst i
    obtain ⟨rfl,rfl⟩ := up.unique_l Z hw ot lev
    exact wide ⟨a,ar,x,xa⟩
  exact .inr ⟨i,U,δ,mi,inn,up,fun b bd z zb => wide ⟨b,bd,z,zb⟩⟩

end YesMetaZFC.SetTheory.InnerModel
