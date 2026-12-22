import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Segment
import YesMetaZFC.Model.SetTheory.DirectedSystem.Relative
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 从标记图到直极限的真实初段

按直极限的商投影分解标记图，不选择代表元。
得到的像域在整个商中向下封闭，整个商可以不良基。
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

structure Itb_tests_d (X E R π F r : M.Domain) : Prop where
  equal : ∀ ⦃x y⦄, M.mem x X → M.mem y X → (Rd_entry_d x y E ↔ Di_eq_d F x y)
  below : ∀ ⦃x y⦄, M.mem x X → M.mem y X → (Rd_entry_d x y R ↔ Di_rel_d π F r x y)

structure Itb_segment_d (A C S Y q P Q L H V f : M.Domain) : Prop where
  sub : M.MemberSubset V C
  down : ∀ ⦃u v⦄, Rd_entry_d u v S → M.mem v V → M.mem u V
  iso : Wc_iso_d V S Y f
  predicate : ∀ ⦃x u a⦄, Rd_entry_d x u q → Rd_entry_d u a f → (M.mem x P ↔ M.mem a Q)
  cover : ∀ ⦃x u⦄, Rd_entry_d x u q → M.mem x L → M.mem u V
  mark : ∀ ⦃x a⦄, M.mem x A → M.mem a Y → Rd_entry_d x a H → ∃ u, Rd_entry_d x u q ∧ Rd_entry_d u a f

theoremₛ Itb_segment_d.total_l (lim : Di_limit_d X π F r q C S) (xa : M.MemberSubset X L)
    (part : Itb_segment_d A C S Y q P Q L H V f) : M.MemberSubset C V := by
  intro u uc
  obtain_dep ⟨x,xu⟩ := (lim.range u).mp uc
  exact part.cover xu (xa _ (lim.projection.bound_l xu).1)

variable (k : M.Models KP) (lim : Di_limit_d X π F r q C S) (test : Itb_tests_d X E R π F r)
include k lim test

theoremₛ Itb_part_d.quotient_l (ty : M.TransitiveSet Y) (part : Itb_part_d A X E R Y P Q L H D g) :
    ∃ V f, Itb_segment_d A C S Y q P Q L H V f := by
  obtainₛ V,cut := ⟪u ∈ C | ∃ x ∈ D, rd_entry0_sat_l(x,u,q)⟫ via₀ k
  obtainₛ W,prod := ⟪C ×ₖ Y⟫
  obtainₛ f,read := ⟪s ∈ W | ∃ u ∈ C, ∃ a ∈ Y, kpair0_sat_l(s,u,a) ∧
    ∃ x ∈ D, rd_entry0_sat_l(x,u,q) ∧ rd_entry0_sat_l(x,a,g)⟫ via₀ k
  have fn := fn0_function_l k part.values
  have base {x u a} (xu : Rd_entry_d x u q) (xa : Rd_entry_d x a g) : Rd_entry_d u a f := by
    have uc := (lim.projection.bound_l xu).2
    obtain ⟨xd,ay⟩ := part.values.bound_l xa
    obtain_dep ⟨s,tag⟩ := (kp_pair_l k).total u a
    exact ⟨s,tag,(read s).mpr ⟨(prod s).mpr ⟨u,uc,a,ay,tag⟩,u,uc,a,ay,tag,x,xd,xu,xa⟩⟩
  have rep {u a} (ua : Rd_entry_d u a f) : ∃ x, M.mem x D ∧ Rd_entry_d x u q ∧ Rd_entry_d x a g := by
    obtain_dep ⟨s,tag,sf⟩ := ua
    obtain_dep ⟨_,v,_,b,_,key,h⟩ := (read s).mp sf
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag key
    exact h
  have val {x u a} (xu : Rd_entry_d x u q) (ua : Rd_entry_d u a f) : Rd_entry_d x a g := by
    obtain_dep ⟨y,yd,yu,ya⟩ := rep ua
    have xx := (lim.projection.bound_l xu).1
    exact (part.equal xx ya).mp ((test.equal xx (part.sub _ yd)).mpr ((lim.kernel _ _ _ _ xu yu).mp rfl))
  have fun' : Fn0_d V Y f := by
    refine ⟨?_,?_,?_⟩
    · intro s sf
      obtain_dep ⟨_,u,uc,a,ay,key,x,xd,xu,_⟩ := (read s).mp sf
      exact ⟨u,(cut _).mpr ⟨uc,x,xd,xu⟩,a,ay,key⟩
    · intro u uv
      obtain_dep ⟨_,x,xd,xu⟩ := (cut u).mp uv
      obtain_dep ⟨a,ay,xa⟩ := part.values.2.1 _ xd
      exact ⟨a,ay,base xu xa⟩
    · intro u _ a _ b _ ua ub
      obtain_dep ⟨x,_,xu,xa⟩ := rep ua
      exact fn.1.2 _ _ _ xa (val xu ub)
  have below {x y u v b} (xu : Rd_entry_d x u q) (yv : Rd_entry_d y v q) (yb : Rd_entry_d y b g) :
      Rd_entry_d u v S ↔ ∃ a, Rd_entry_d x a g ∧ M.mem a b := by
    have xx := (lim.projection.bound_l xu).1
    have yy := (lim.projection.bound_l yv).1
    exact (lim.relation _ _ _ _ xu yv).trans ((test.below xx yy).symm.trans (part.below xx yb))
  have extend {x a} (xa : Rd_entry_d x a g) : ∃ u, Rd_entry_d x u q ∧ Rd_entry_d u a f := by
    obtain_dep ⟨u,_,xu⟩ := lim.projection.2.1 _ (part.sub _ (part.values.bound_l xa).1)
    exact ⟨u,xu,base xu xa⟩
  refine ⟨V,f,fun _ h => ((cut _).mp h).1,?_,⟨ty,fun',?_,?_,?_⟩,
    fun {_ _ _} xu ua => part.predicate (val xu ua),?_,fun {_ _} xA ay h => extend (part.mark xA ay h)⟩
  · intro u v uv vv
    obtain_dep ⟨x,xu⟩ := (lim.range u).mp (lim.bounded _ _ uv).1
    obtain_dep ⟨b,_,vb⟩ := fun'.2.1 _ vv
    obtain_dep ⟨y,_,yv,yb⟩ := rep vb
    obtain_dep ⟨a,xa,_⟩ := (below xu yv yb).mp uv
    exact (fun'.bound_l (base xu xa)).1
  · intro a ay
    obtain_dep ⟨x,xa⟩ := part.onto _ ay
    obtain_dep ⟨u,_,ua⟩ := extend xa
    exact ⟨u,(fun'.bound_l ua).1,ua⟩
  · intro u _ v _ a _ ua va
    obtain_dep ⟨x,xd,xu,xa⟩ := rep ua
    obtain_dep ⟨y,yd,yv,ya⟩ := rep va
    have xx := part.sub _ xd
    exact (lim.kernel _ _ _ _ xu yv).mpr
      ((test.equal xx (part.sub _ yd)).mp ((part.equal xx ya).mpr xa))
  · intro u _ v _ a _ b _ ua vb
    obtain_dep ⟨x,_,xu,xa⟩ := rep ua
    obtain_dep ⟨y,_,yv,yb⟩ := rep vb
    refine (below xu yv yb).trans ⟨?_,fun ab => ⟨a,xa,ab⟩⟩
    rintro ⟨c,xc,cb⟩
    exact fn.1.2 _ _ _ xc xa ▸ cb
  · intro x u xu xl
    obtain ⟨xx,uc⟩ := lim.projection.bound_l xu
    exact (cut u).mpr ⟨uc,x,part.cover xx xl,xu⟩

end YesMetaZFC.SetTheory.LargeCardinal
