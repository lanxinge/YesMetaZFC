import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Quotient

/-! # 将直极限中的传递初段拉到所有代表

使用商投影的整个逆像。向下封闭性保证在初段外的代表
不会成为初段内某点的成员。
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

variable (k : M.Models KP) (lim : Di_limit_d X π F r q C S) (test : Itb_tests_d X E R π F r)
include k lim test

theoremₛ Itb_segment_d.preimage_l (seg : Itb_segment_d A C S Y q P Q L H V f) :
    ∃ D g, Itb_part_d A X E R Y P Q L H D g := by
  obtainₛ D,cut := ⟪x ∈ X | ∃ u ∈ V, rd_entry0_sat_l(x,u,q)⟫ via₀ k
  obtainₛ W,prod := ⟪D ×ₖ Y⟫
  obtainₛ g,read := ⟪s ∈ W | ∃ x ∈ D, ∃ a ∈ Y, ∃ u ∈ V, kpair0_sat_l(s,x,a) ∧
    rd_entry0_sat_l(x,u,q) ∧ rd_entry0_sat_l(u,a,f)⟫ via₀ k
  have fn := fn0_function_l k lim.projection
  have iso := seg.iso
  have edge {x a} : Rd_entry_d x a g ↔ ∃ u, Rd_entry_d x u q ∧ Rd_entry_d u a f := by
    constructor
    · rintro ⟨s,tag,sg⟩
      obtain_dep ⟨_,y,_,b,_,u,_,key,yu,ub⟩ := (read s).mp sg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
      exact ⟨u,yu,ub⟩
    · rintro ⟨u,xu,ua⟩
      obtain ⟨uv,ay⟩ := iso.function.bound_l ua
      have xd := (cut _).mpr ⟨(lim.projection.bound_l xu).1,u,uv,xu⟩
      obtain_dep ⟨s,tag⟩ := (kp_pair_l k).total x a
      exact ⟨s,tag,(read s).mpr ⟨(prod s).mpr ⟨x,xd,a,ay,tag⟩,x,xd,a,ay,u,uv,tag,xu,ua⟩⟩
  have value {x u a} (xu : Rd_entry_d x u q) (xa : Rd_entry_d x a g) : Rd_entry_d u a f := by
    obtain_dep ⟨v,xv,va⟩ := edge.mp xa
    exact fn.1.2 _ _ _ xv xu ▸ va
  refine ⟨D,g,fun _ h => ((cut _).mp h).1,⟨fun s h => (prod s).mp ((read s).mp h).1,?_,?_⟩,
    ?_,?_,?_,?_,?_,fun {_ _} xa ay h => edge.mpr (seg.mark xa ay h)⟩
  · intro x xd
    obtain_dep ⟨_,u,uv,xu⟩ := (cut x).mp xd
    obtain_dep ⟨a,ay,ua⟩ := iso.function.2.1 _ uv
    exact ⟨a,ay,edge.mpr ⟨u,xu,ua⟩⟩
  · intro x _ a _ b _ xa xb
    obtain_dep ⟨u,xu,ua⟩ := edge.mp xa
    exact (fn0_function_l k iso.function).1.2 _ _ _ ua (value xu xb)
  · intro b by'
    obtain_dep ⟨v,vv,vb⟩ := iso.onto _ by'
    obtain_dep ⟨y,yv⟩ := (lim.range v).mp (seg.sub _ vv)
    exact ⟨y,edge.mpr ⟨v,yv,vb⟩⟩
  · intro x y b xx yb
    obtain_dep ⟨v,yv,vb⟩ := edge.mp yb
    obtain_dep ⟨u,_,xu⟩ := lim.projection.2.1 x xx
    refine (test.equal xx (lim.projection.bound_l yv).1).trans
      ((lim.kernel _ _ _ _ xu yv).symm.trans ⟨fun eq => edge.mpr ⟨v,eq ▸ xu,vb⟩,?_⟩)
    intro xb
    have ub := value xu xb
    exact iso.injective _ (iso.function.bound_l ub).1 _ (iso.function.bound_l vb).1 _
      (iso.function.bound_l vb).2 ub vb
  · intro x y b xx yb
    obtain_dep ⟨v,yv,vb⟩ := edge.mp yb
    obtain_dep ⟨u,_,xu⟩ := lim.projection.2.1 x xx
    obtain ⟨vv,by'⟩ := iso.function.bound_l vb
    refine (test.below xx (lim.projection.bound_l yv).1).trans
      ((lim.relation _ _ _ _ xu yv).symm.trans ⟨?_,?_⟩)
    · intro uv
      have v' := seg.down uv vv
      obtain_dep ⟨a,ay,ua⟩ := iso.function.2.1 _ v'
      exact ⟨a,edge.mpr ⟨u,xu,ua⟩,(iso.member u v' v vv a ay b by' ua vb).mp uv⟩
    · rintro ⟨a,xa,ab⟩
      have ua := value xu xa
      obtain ⟨v',ay⟩ := iso.function.bound_l ua
      exact (iso.member u v' v vv a ay b by' ua vb).mpr ab
  · intro x a xa
    obtain_dep ⟨u,xu,ua⟩ := edge.mp xa
    exact seg.predicate xu ua
  · intro x xx xl
    obtain_dep ⟨u,_,xu⟩ := lim.projection.2.1 _ xx
    exact (cut _).mpr ⟨xx,u,seg.cover xu xl,xu⟩

end YesMetaZFC.SetTheory.LargeCardinal
