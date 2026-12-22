import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicatePureTheory

/-! # 纯理论的内部有限递推

每条历史只要求它所列的行有合法来源。沿模型的 ω 归纳证明可以逐行接长，
再由整表的外延性证明不同历史在公共行完全相同。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

namespace Rth_level_d
variable {l : M.Models KP}

theoremₛ unfold_l (h : Rth_level_d l ω c X θ n D ρ) :
    M.mem n ω ∧ Rth_project_d θ X D ρ ∧
      ((Num_d 0 n ∧ Rth_base_d l ω c X θ D) ∨
        ∃ m, M.mem m n ∧ ∃ A σ, M.SuccessorOf n m ∧ Rth_level_d l ω c X θ m A σ ∧
          Rth_next_d l ω c X θ A σ D) := by
  obtain_dep ⟨F,hist,row⟩ := h
  obtain ⟨nw,pr,step⟩ := hist n D ρ row
  refine ⟨nw,pr,step.imp_right ?_⟩
  balance via []

theoremₛ zero_l (h : Rth_level_d l ω c X θ n D ρ) (empty : ∀ j, ¬ M.mem j n) :
    Rth_base_d l ω c X θ D :=
  h.unfold_l.2.2.elim And.right (fun ⟨m,mn,_⟩ => (empty m mn).elim)

theoremₛ prev_l (hw : M.IsOmega ω) (h : Rth_level_d l ω c X θ n D ρ) (mn : M.SuccessorOf n m) :
    ∃ A σ, Rth_level_d l ω c X θ m A σ ∧ Rth_next_d l ω c X θ A σ D := by
  obtain ⟨nw,_,step⟩ := h.unfold_l
  rcases step with ⟨empty,_⟩ | ⟨i,im,A,σ,s,prev,next⟩
  · exact (empty m mn.predecessor_mem).elim
  · obtain rfl := s.predecessor_eq l.1 ((hw.members_areOrdinals l n nw).mem im) mn
    exact ⟨A,σ,prev,next⟩

/-- 同一参数处不可能有两份不同的整表。 -/
theoremₛ single_l (h : Rth_level_d l ω c X θ n D ρ)
    (f : Rth_at_d D a p t) (g : Rth_at_d D a p s) : t = s := by
  rcases h.unfold_l.2.2 with ⟨_,base⟩ | ⟨_,_,_,_,_,_,next⟩
  · exact (base.read_l.mp f).2.2.2.unique_l l (base.read_l.mp g).2.2.2
  · exact (next.read_l.mp f).2.2.2.unique_l (next.read_l.mp g).2.2.2

end Rth_level_d

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

variable (hw : M.IsOmega ω) (ot : M.IsOrdinal θ)
include hw ot

/-- 历史在内部自然数上递推。无需把模型的自然数转为外部长度。 -/
theoremₛ rth_level_exists_l (c X : M.Domain) :
    ∀ n, M.mem n ω → ∃ D ρ, Rth_level_d k ω c X θ n D ρ := by
  apply hw.induction (fun n => ∃ D ρ, Rth_level_d k ω c X θ n D ρ)
  · obtainₛ B,read := ⟪n ∈ ω | ∃ D r, Rth_level_d(ω,c,X,θ,n,D,r)⟫
    exact ⟨B,read⟩
  · intro e empty
    obtain_dep ⟨D,base⟩ := rth_base_l Z ω c X θ
    obtain_dep ⟨ρ,pr⟩ := rth_project_l Z ot X D
    obtain_dep ⟨w,tag⟩ := pc_triple_exists_l k e D ρ
    obtainₛ F,one := ⟪{w,w}⟫
    refine ⟨D,ρ,F,?_,w,(one w).mpr (.inl rfl),tag⟩
    rintro n T s ⟨u,uf,code⟩
    obtain rfl := ((one u).mp uf).elim id id
    obtain ⟨rfl,rfl,rfl⟩ := code.unique_l tag
    exact ⟨hw.empty_mem_l Z.1 empty,pr,.inl ⟨empty,base⟩⟩
  · rintro i iw ⟨A,σ,F,hist,row⟩ j ij
    obtain_dep ⟨j',ij',jw⟩ := hw.1.2 i iw
    have jw : M.mem j ω := ij'.eq Z.1 ij ▸ jw
    obtain_dep ⟨D,next⟩ := rth_next_l Z ω c X θ A σ
    obtain_dep ⟨ρ,pr⟩ := rth_project_l Z ot X D
    obtain_dep ⟨w,tag⟩ := pc_triple_exists_l k j D ρ
    obtainₛ B,ins := ⟪F ∪ {w}⟫
    have lift {n T s} (h : Rth_at_d F n T s) : Rth_at_d B n T s := by
      obtain_dep ⟨u,uf,code⟩ := h
      exact ⟨u,(ins u).mpr (.inl uf),code⟩
    refine ⟨D,ρ,B,?_,w,(ins w).mpr (.inr rfl),tag⟩
    rintro n T s ⟨u,ub,code⟩
    rcases (ins u).mp ub with uf | rfl
    · obtain ⟨nw,p,step⟩ := hist n T s ⟨u,uf,code⟩
      refine ⟨nw,p,step.imp_right ?_⟩
      rintro ⟨m,mn,H,r,succ,h,t⟩
      exact ⟨m,mn,H,r,succ,lift h,t⟩
    · obtain ⟨rfl,rfl,rfl⟩ := code.unique_l tag
      exact ⟨jw,pr,.inr ⟨i,ij.predecessor_mem,A,σ,ij,lift row,next⟩⟩

theoremₛ Rth_level_d.unique_l (h : Rth_level_d k ω c X θ n D ρ)
    (g : Rth_level_d k ω c X θ n G σ) : D = G ∧ ρ = σ := by
  have finish {n D G ρ σ} (h : Rth_level_d k ω c X θ n D ρ) (g : Rth_level_d k ω c X θ n G σ)
      (eq : D = G) : D = G ∧ ρ = σ := by
    subst G
    exact ⟨rfl,h.unfold_l.2.1.unique_l k ot g.unfold_l.2.1⟩
  apply hw.induction (fun i => ∀ D G ρ σ, Rth_level_d k ω c X θ i D ρ →
    Rth_level_d k ω c X θ i G σ → D = G ∧ ρ = σ) ?_ ?_ ?_ n h.unfold_l.1 D G ρ σ h g
  · obtainₛ C,read := ⟪i ∈ ω | ∀ D G r s, Rth_level_d(ω,c,X,θ,i,D,r) → Rth_level_d(ω,c,X,θ,i,G,s) →
      D = G ∧ r = s⟫
    exact ⟨C,read⟩
  · intro e empty A B _ _ a b
    exact finish a b (Z.1.eq_of_same_members A B fun w => (a.zero_l empty w).trans (b.zero_l empty w).symm)
  · intro i _ ih j ij A B _ _ a b
    obtain_dep ⟨_,_,u,f⟩ := a.prev_l hw ij
    obtain_dep ⟨_,_,v,g⟩ := b.prev_l hw ij
    obtain ⟨rfl,rfl⟩ := ih _ _ _ _ u v
    exact finish a b (Z.1.eq_of_same_members A B fun w => (f w).trans (g w).symm)

end YesMetaZFC.SetTheory.InnerModel
