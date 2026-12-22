import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMasterCode
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # 以完整低阶理论为见证的纯公式

下标 n 从零起算，第 n 行对应 rΣ_(n+1)。第一行直接使用 Σ₁ 主码。
以 ⟨a,p,t⟩ 记录载体中实际存在的完整理论，a 以下的序数给有限实参，
p 单占参数位。下一行只以首个缺失界以下的真例 ⟨b,q,T⟩ 为见证，
在原结构上用 ⟨p,b,q,T⟩ 作 Σ₁ 矩阵的参数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω c X θ A B D F G H P Q R S T U V W : M.Domain}
variable {a b p q r s t u v w x y z i j m n α β γ δ η κ ξ ρ σ τ ν : M.Domain}

variable (e : Extensional M) in
set_predicate Rth_at_d / rth_at_m (D a p t) in M using e :=
  ⟪∃ w ∈ D, rd_triple0_sat_l(w,a,p,t)⟫

variable (l : M.Models KP) in
set_predicate Rth_base_d / rth_base_m (ω c X θ D) in M using l,l.1 :=
  ⟪∀ w, w ∈ D ↔ ∃ a ∈ θ, ∃ p ∈ X, ∃ t ∈ X, rd_triple0_sat_l(w,a,p,t) ∧ Ra_mc_d(ω,c,X,a,p,t)⟫

variable (l : M.Models KP) in
set_predicate Rth_positive_d / rth_positive_m (ω c X D ρ a p t) in M using l,l.1 :=
  ⟪∀ z, z ∈ t ↔ ∃ b ∈ ρ, ∃ q ∈ X, ∃ T ∈ X, Rth_at_d(D,b,q,T) ∧
    ∃ u, Rd_quad_d(u,p,b,q,T) ∧ Ra_mc_row_d(ω,c,X,a,u,z)⟫

variable (l : M.Models KP) in
set_predicate Rth_next_d / rth_next_m (ω c X θ D ρ G) in M using l,l.1 :=
  ⟪∀ w, w ∈ G ↔ ∃ a ∈ θ, ∃ p ∈ X, ∃ t ∈ X, rd_triple0_sat_l(w,a,p,t) ∧
    Rth_positive_d(ω,c,X,D,ρ,a,p,t)⟫

variable (e : Extensional M) in
set_predicate Rth_full_d / rth_full_m (X D a) in M using e :=
  ⟪∀ p ∈ X, ∃ t ∈ X, Rth_at_d(D,a,p,t)⟫

variable (e : Extensional M) in
set_predicate Rth_project_d / rth_project_m (θ X D ρ) in M using e :=
  ⟪(Formula.satisfies_extensionalEq_iff_eq(ρ,θ) ∨ (ρ ∈ θ ∧ ¬ Rth_full_d(X,D,ρ))) ∧
    ∀ b ∈ ρ, Rth_full_d(X,D,b)⟫

variable (l : M.Models KP) in
set_predicate Rth_history_d / rth_history_m (ω c X θ F) in M using l,l.1 :=
  ⟪∀ n D ρ, Rth_at_d(F,n,D,ρ) → n ∈ ω ∧ Rth_project_d(θ,X,D,ρ) ∧
    ((num0_sat_l[0] (n) ∧ Rth_base_d(ω,c,X,θ,D)) ∨
     ∃ m ∈ n, ∃ A σ, KP.succ0_sat_l(n,m) ∧ Rth_at_d(F,m,A,σ) ∧ Rth_next_d(ω,c,X,θ,A,σ,D))⟫

variable (l : M.Models KP) in
set_predicate Rth_level_d / rth_level_m (ω c X θ n D ρ) in M using l,l.1 :=
  ⟪∃ F, Rth_history_d(ω,c,X,θ,F) ∧ Rth_at_d(F,n,D,ρ)⟫

theoremₛ Rth_base_d.read_l {l : M.Models KP} (h : Rth_base_d l ω c X θ D) :
    Rth_at_d D a p t ↔ M.mem a θ ∧ M.mem p X ∧ M.mem t X ∧ Ra_mc_d l ω c X a p t := by
  constructor
  · rintro ⟨w,wd,tag⟩
    obtain_dep ⟨_,aa,_,px,_,tx,code,tab⟩ := (h w).mp wd
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
    exact ⟨aa,px,tx,tab⟩
  · rintro ⟨aa,px,tx,tab⟩
    obtain_dep ⟨w,tag⟩ := pc_triple_exists_l l a p t
    exact ⟨w,(h w).mpr ⟨a,aa,p,px,t,tx,tag,tab⟩,tag⟩

theoremₛ Rth_next_d.read_l {l : M.Models KP} (h : Rth_next_d l ω c X θ D ρ G) :
    Rth_at_d G a p t ↔ M.mem a θ ∧ M.mem p X ∧ M.mem t X ∧ Rth_positive_d l ω c X D ρ a p t := by
  constructor
  · rintro ⟨w,wg,tag⟩
    obtain_dep ⟨_,aa,_,px,_,tx,code,tab⟩ := (h w).mp wg
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
    exact ⟨aa,px,tx,tab⟩
  · rintro ⟨aa,px,tx,tab⟩
    obtain_dep ⟨w,tag⟩ := pc_triple_exists_l l a p t
    exact ⟨w,(h w).mpr ⟨a,aa,p,px,t,tx,tag,tab⟩,tag⟩

theoremₛ Rth_positive_d.unique_l {l : M.Models KP}
    (h : Rth_positive_d l ω c X D ρ a p t) (g : Rth_positive_d l ω c X D ρ a p s) : t = s :=
  l.1.eq_of_same_members t s fun x => (h x).trans (g x).symm

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

include Z in
theoremₛ rth_project_l (ot : M.IsOrdinal θ) (X D : M.Domain) :
    ∃ ρ, Rth_project_d θ X D ρ := by
  obtainₛ B,read := ⟪a ∈ θ | ¬ Rth_full_d(X,D,a)⟫
  by_cases hit : ∃ a, M.mem a B
  · obtain_dep ⟨ρ,h,min⟩ := KP.mem_minimal_exists_d k hit
    obtain ⟨rt,no⟩ := (read ρ).mp h
    exact ⟨ρ,.inr ⟨rt,no⟩,fun b br => Classical.byContradiction fun bad =>
      min b ((read b).mpr ⟨ot.transitive _ rt _ br,bad⟩) br⟩
  · exact ⟨θ,.inl rfl,fun a at' => Classical.byContradiction fun no =>
      hit ⟨a,(read a).mpr ⟨at',no⟩⟩⟩

theoremₛ Rth_project_d.sub_l (h : Rth_project_d θ X D ρ) (ot : M.IsOrdinal θ) : M.MemberSubset ρ θ :=
  h.1.elim (fun e => e ▸ fun _ h => h) (fun h => ot.transitive _ h.1)

theoremₛ Rth_project_d.ordinal_l (h : Rth_project_d θ X D ρ) (ot : M.IsOrdinal θ) : M.IsOrdinal ρ :=
  h.1.elim (fun e => e.symm ▸ ot) (fun h => ot.mem h.1)

theoremₛ Rth_project_d.unique_l (l : M.Models KP) (ot : M.IsOrdinal θ)
    (h : Rth_project_d θ X D ρ) (g : Rth_project_d θ X D σ) : ρ = σ := by
  rcases KP.ordinal_trichotomy_l l (h.ordinal_l ot) (g.ordinal_l ot) with eq | lt | gt
  · exact eq
  · rcases h.1 with rfl | ⟨_,bad⟩
    · exact (KP.mem_irrefl_d l _ (g.sub_l ot _ lt)).elim
    · exact (bad (g.2 _ lt)).elim
  · rcases g.1 with rfl | ⟨_,bad⟩
    · exact (KP.mem_irrefl_d l _ (h.sub_l ot _ gt)).elim
    · exact (bad (h.2 _ gt)).elim

theoremₛ rth_base_l (ω c X θ : M.Domain) : ∃ D, Rth_base_d k ω c X θ D := by
  letₛ D := ⟪w ∈ (θ ×ₖ (X ×ₖ X as B) as U) |
    ∃ a ∈ θ, ∃ p ∈ X, ∃ t ∈ X, rd_triple0_sat_l(w,a,p,t) ∧ Ra_mc_d(ω,c,X,a,p,t)⟫ with read
  refine ⟨D,fun w => (read w).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨a,aa,p,px,t,tx,⟨x,pt,ax⟩,_⟩
  exact (hU w).mpr ⟨a,aa,x,(hB x).mpr ⟨p,px,t,tx,pt⟩,ax⟩

theoremₛ rth_next_l (ω c X θ D ρ : M.Domain) : ∃ G, Rth_next_d k ω c X θ D ρ G := by
  letₛ G := ⟪w ∈ (θ ×ₖ (X ×ₖ X as B) as U) |
    ∃ a ∈ θ, ∃ p ∈ X, ∃ t ∈ X, rd_triple0_sat_l(w,a,p,t) ∧ Rth_positive_d(ω,c,X,D,ρ,a,p,t)⟫ with read
  refine ⟨G,fun w => (read w).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨a,aa,p,px,t,tx,⟨x,pt,ax⟩,_⟩
  exact (hU w).mpr ⟨a,aa,x,(hB x).mpr ⟨p,px,t,tx,pt⟩,ax⟩

end YesMetaZFC.SetTheory.InnerModel
