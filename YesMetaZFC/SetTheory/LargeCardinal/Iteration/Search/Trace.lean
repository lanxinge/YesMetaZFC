import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Labels

/-! # 从有效标记恢复共尾分支

名字可以只对指定的无下降尾段提供。把有效标记所在的节点向下闭包，
即可恢复整条分支。没有名字的早期节点仍可在分支上。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {Φ : List Lr_formula}

structure Itb_trace_d (α T A p B X : M.Domain) : Prop where
  branch : It_branch_d α T B
  names : M.MemberSubset X A
  active : ∀ ⦃x i⦄, Rd_entry_d x i p → (M.mem x X ↔ M.mem i B)
  cofinal : ∀ i, M.mem i α → ∃ x j, M.mem x X ∧ Rd_entry_d x j p ∧ (i = j ∨ M.mem i j)

set_predicate Itb_on_d / itb_on_m (A V α p T f i) in M :=
  ⟪∃ x ∈ A, ∃ a ∈ V, ∃ j ∈ α, rd_entry0_sat_l(x,a,f) ∧ rd_entry0_sat_l(x,j,p) ∧ rd_entry0_sat_l(i,j,T)⟫

theoremₛ itb_on_delta_l {n} (A V α p T f i : Term n) :
    (itb_on_m A V α p T f i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

variable (k : M.Models KP) (tree : It_order_d α T) (proj : Fn0_d A α p)
    (m : Itb_marks_d α T A p E R Y P Q L H V W f)
include k tree proj m

theoremₛ Itb_marks_d.trace_l :
    ∃ B X, Itb_trace_d α T A p B X ∧ (∀ i, M.mem i B ↔ Itb_on_d A V α p T f i) ∧
      ∀ ⦃x a⦄, Rd_entry_d x a f → (M.mem x X ↔ M.mem a V) := by
  obtainₛ B,cut := ⟪i ∈ α | Itb_on_d(A,V,α,p,T,f,i)⟫ via₀ k
  obtainₛ X,act := ⟪x ∈ A | ∃ a ∈ V, rd_entry0_sat_l(x,a,f)⟫ via₀ k
  have read i : M.mem i B ↔ Itb_on_d A V α p T f i :=
    (cut i).trans (and_iff_right_of_imp fun ⟨_,_,_,_,_,_,_,_,ij⟩ => (tree.bound _ _ ij).1)
  have valid {x a} (xa : Rd_entry_d x a f) : M.mem x X ↔ M.mem a V := by
    refine (act x).trans ⟨?_,fun av => ⟨(m.labels.bound_l xa).1,a,av,xa⟩⟩
    rintro ⟨_,b,bv,xb⟩
    exact (fn0_function_l k m.labels).1.2 _ _ _ xb xa ▸ bv
  have active {x i} (xi : Rd_entry_d x i p) : M.mem x X ↔ M.mem i B := by
    obtain ⟨xx,ia⟩ := proj.bound_l xi
    obtain_dep ⟨a,_,xa⟩ := m.labels.2.1 _ xx
    rw [valid xa,read]
    refine ⟨fun av => ⟨x,xx,a,av,i,ia,xa,xi,tree.refl _ ia⟩,?_⟩
    rintro ⟨y,_,b,bv,j,ja,yb,yj,ij⟩
    exact ((m.compare xa yb).2.2.1 i ia j ja xi yj bv).1 ij
  have co i (ia : M.mem i α) := m.cofinal i ia
  refine ⟨B,X,⟨⟨fun _ h => ((cut _).mp h).1,?_,?_,?_⟩,
    fun _ h => ((act _).mp h).1,fun {_ _} => active,?_⟩,read,fun {_ _} => valid⟩
  · intro i j ib jb
    obtain_dep ⟨x,_,a,av,u,ua,xa,xu,iu⟩ := (read _).mp ib
    obtain_dep ⟨y,_,b,bv,v,va,yb,yv,jv⟩ := (read _).mp jb
    rcases ((m.compare xa yb).2.2.1 u ua v va xu yv bv).2 av with uv | vu
    · exact tree.chain _ _ v (tree.trans _ _ _ iu uv) jv
    · exact tree.chain _ _ u iu (tree.trans _ _ _ jv vu)
  · intro i j ij jb
    obtain_dep ⟨x,xa,a,av,t,ta,xf,xt,jt⟩ := (read _).mp jb
    exact (read _).mpr ⟨x,xa,a,av,t,ta,xf,xt,tree.trans _ _ _ ij jt⟩
  · intro i ia
    obtain_dep ⟨x,a,j,xa,av,xj,le⟩ := co i ia
    exact ⟨j,(active xj).mp ((valid xa).mpr av),le⟩
  · intro i ia
    obtain_dep ⟨x,a,j,xa,av,xj,le⟩ := co i ia
    exact ⟨x,j,(valid xa).mpr av,xj,le⟩

end YesMetaZFC.SetTheory.LargeCardinal
