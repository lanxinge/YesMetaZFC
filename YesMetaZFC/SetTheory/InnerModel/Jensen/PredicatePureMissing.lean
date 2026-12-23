import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureProjection

/-! # 第一份真正缺失的纯理论

表的正确性与表属于载体分开表述。在投射处先于背景中收集整表，
再由该处缺行证明这张表不属于载体。列域包括内部有限长度的全部序数串。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable (l : M.Models KP) in
set_predicate Rth_table_d / rth_table_m (ω c X θ n a p t) in M using l,l.1 :=
  ⟪(num0_sat_l[0] (n) ∧ Ra_mc_d(ω,c,X,a,p,t)) ∨
    ∃ m ∈ n, ∃ D r, KP.succ0_sat_l(n,m) ∧ Rth_level_d(ω,c,X,θ,m,D,r) ∧
      Rth_positive_d(ω,c,X,D,r,a,p,t)⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
include hw

theoremₛ rth_positive_exists_l (c X D ρ a p : M.Domain) :
    ∃ t, Rth_positive_d k ω c X D ρ a p t := by
  haveₛ⟨S,hs⟩ := ZF.fseq_space_exists_l I Z hw a
  obtainₛ P,hp := ⟪ω ×ₖ S⟫
  obtainₛ U,hu := ⟪a ×ₖ P⟫
  obtainₛ t,read := ⟪z ∈ U | ∃ b ∈ ρ, ∃ q ∈ X, ∃ T ∈ X, Rth_at_d(D,b,q,T) ∧
    ∃ u, Rd_quad_d(u,p,b,q,T) ∧ Ra_mc_row_d(ω,c,X,a,u,z)⟫
  refine ⟨t,fun z => (read z).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,_,_,_,_,_,_,_,x,y,j,s,xy,js,xa,seq,b,i,_,_,_,_,iw,idx,num,_⟩
  haveₛ jw := oc_pair_natural_l via [sc_num_natural_l I Z hw num]
  exact (hu z).mpr ⟨x,xa,y,(hp y).mpr ⟨j,jw,s,(hs s).mpr seq,js⟩,xy⟩

theoremₛ Rth_level_d.table_l (h : Rth_level_d k ω c X θ n D ρ) (a p : M.Domain) :
    ∃ t, Rth_table_d k ω c X θ n a p t := by
  rcases h.unfold_l.2.2 with ⟨zero,_⟩ | ⟨m,mn,A,σ,succ,prev,_⟩
  · haveₛ⟨t,g⟩ := ra_mc_exists_l Z (c := c) (C := X) (ρ := a) (p := p) hw
    exact ⟨t,.inl ⟨zero,g⟩⟩
  · haveₛ⟨t,g⟩ := rth_positive_exists_l Z hw c X A σ a p
    exact ⟨t,.inr ⟨m,mn,A,σ,succ,prev,g⟩⟩

include ot

theoremₛ Rth_table_d.unique_l (h : Rth_table_d k ω c X θ n a p t)
    (g : Rth_table_d k ω c X θ n a p s) : t = s := by
  rcases h with ⟨zero,h⟩ | ⟨i,im,A,τ,su,u,f⟩ <;> rcases g with ⟨empty,g⟩ | ⟨j,jm,B,σ,sv,v,e⟩
  · exact h.unique_l k g
  · exact (zero j jm).elim
  · exact (empty i im).elim
  · obtain rfl := su.predecessor_eq Z.1 (hw.members_areOrdinals k _ u.unfold_l.1) sv
    obtain ⟨rfl,rfl⟩ := u.unique_l Z hw ot v
    exact f.unique_l e

theoremₛ Rth_level_d.entry_l (h : Rth_level_d k ω c X θ n D ρ) :
    Rth_at_d D a p t ↔ M.mem a θ ∧ M.mem p X ∧ M.mem t X ∧ Rth_table_d k ω c X θ n a p t := by
  constructor
  · intro tab
    rcases h.unfold_l.2.2 with ⟨empty,base⟩ | ⟨i,im,A,τ,su,u,f⟩
    · obtain ⟨at',px,tx,read⟩ := base.read_l.mp tab
      exact ⟨at',px,tx,.inl ⟨empty,read⟩⟩
    · obtain ⟨at',px,tx,read⟩ := f.read_l.mp tab
      exact ⟨at',px,tx,.inr ⟨i,im,A,τ,su,u,read⟩⟩
  · rintro ⟨at',px,tx,⟨empty,read⟩ | ⟨i,_,A,τ,su,u,f⟩⟩
    · exact (h.zero_l empty).read_l.mpr ⟨at',px,tx,read⟩
    · haveₛ⟨B,σ,v,next⟩ := h.prev_l hw su
      obtain ⟨rfl,rfl⟩ := u.unique_l Z hw ot v
      balance [next.read_l.mpr]

theoremₛ Rth_level_d.missing_l (rt : M.mem ρ θ) (lev : Rth_level_d k ω c X θ n D ρ) :
    ∃ p, M.mem p X ∧ ∃ t, Rth_table_d k ω c X θ n ρ p t ∧ ¬ M.mem t X := by
  apply Classical.byContradiction
  intro no
  rcases lev.unfold_l.2.1.1 with eq | ⟨_,bad⟩
  · exact KP.mem_irrefl_d k θ (eq ▸ rt)
  apply bad
  intro p px
  haveₛ⟨t,tab⟩ := lev.table_l Z hw ρ p
  have tx := Classical.byContradiction fun out => no ⟨p,px,t,tab,out⟩
  exact ⟨t,tx,(lev.entry_l Z hw ot).mpr ⟨rt,px,tx,tab⟩⟩

theoremₛ Rth_drop_d.missing_l (kt : M.mem κ θ) (h : Rth_drop_d k ω c X θ κ n D ρ) :
    M.mem ρ θ ∧ ∃ p, M.mem p X ∧ ∃ t, Rth_table_d k ω c X θ n ρ p t ∧ ¬ M.mem t X := by
  have pr := h.1.unfold_l.2.1
  have rt := KP.ordinal_mem_transitive_of_subset_l k (pr.ordinal_l ot) (ot.mem kt) h.2.1 ot.transitive kt
  exact ⟨rt,h.1.missing_l Z hw ot rt⟩

end YesMetaZFC.SetTheory.InnerModel
