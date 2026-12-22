import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Cone

/-! # 各过渡图共同固定的传递段在末端不动

对首个可能移动的点 x，给它的末端像中任一成员取名，
再把名字和 x 同时送到较晚分量。这个成员已经来自 x 自身。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ u' v' w' E E' B B' C J L Q s T c' : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {N₀ R₀ B₀ B₁ L₁ π₀ F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

open Descriptive
variable {O K D₁' H₁ r₂ P₁ D₁ V₁ X₁ Y₁ : M.Domain}
variable {Φ : List Lr_formula}

variable (k : M.Models KP) (sys : It_system_d U K O G X π F r)
    (lim : Di_limit_d X π F r q C S) (seg : Itb_segment_d A C S Y q P Q L H C f)
local_alias "I" => kp_pair_l k
include k sys lim seg
variable (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (cut : Itb_cut_d T J B U K)
include diag maps cut

theoremₛ Itp_leg_d.fixed_l (leg : Itp_leg_d U O P X q C f Y i V D g)
    (tr : M.TransitiveSet E)
    (fix : ∀ ⦃v h⦄, Rd_entry_d i v K → It_map_d G i v h → ∀ x, M.mem x E → Rd_entry_d x x h) :
    ∀ x, M.mem x E → Rd_entry_d x x g := by
  obtainₛ Z,bad := ⟪x ∈ E | ¬ rd_entry0_sat_l(x,x,g)⟫ via₀ k
  intro t te
  apply Classical.byContradiction
  intro moved
  obtain_dep ⟨x,xz,min⟩ := KP.mem_minimal_exists_d k (set := Z) ⟨t,(bad _).mpr ⟨te,moved⟩⟩
  obtain ⟨xe,no⟩ := (bad x).mp xz
  have low y (yx : M.mem y x) : Rd_entry_d y y g :=
    Classical.byContradiction fun u => min y ((bad _).mpr ⟨tr _ xe _ yx,u⟩) yx
  have ii := sys.system.order.refl i leg.index
  have ij := cut.sub_l _ leg.index
  obtain_dep ⟨b,ib⟩ := (diag.edges ij ij).mp ((cut.order _ _).mp ii).2.2
  obtain_dep ⟨_,_,_,_,_,_,id'⟩ := maps.step_l k ij ij ib leg.source leg.source
  obtain_dep ⟨a,ay,xa⟩ := leg.graph.2.1 _ (id'.inject.1.input_mem_of_pairMember (fix ii ib x xe))
  apply no
  suffices a = x from this ▸ xa
  apply k.1.eq_of_same_members a x
  intro z
  refine ⟨?_,fun zx => (leg.member_l sys lim seg (low _ zx) xa).mp zx⟩
  intro za
  obtain_dep ⟨v,W,D',g',h,y,last,iv,ih,move,yz⟩ :=
    leg.extend_l k sys lim seg diag maps cut (seg.iso.transitive _ ay _ za)
  obtain_dep ⟨_,_,_,_,_,_,step⟩ := move
  have old u (ue : M.mem u E) w (uw : Rd_entry_d u w g) : Rd_entry_d u w g' := by
    have uu := fix iv ih u ue
    exact leg.commute_l k sys lim last ih (step.inject.1.output_mem_of_pairMember uu) uu uw
  have yx := (last.member_l sys lim seg yz (old x xe a xa)).mpr za
  have yy := old y (tr _ xe _ yx) y (low _ yx)
  exact (fn0_function_l k last.graph).1.2 _ _ _ yy yz ▸ yx

end YesMetaZFC.SetTheory.LargeCardinal
