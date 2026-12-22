import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Component

/-! # 指定传递末模型时的分量嵌入

对 x 先取带标号名字 (i,x)，再经商投影和指定同构取值。
这直接给出实际单射及其隶属、谓词方程。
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

structure Itp_leg_d (U O P X q C f Y i V D g : M.Domain) : Prop where
  index : M.mem i U
  source : Itp_node_d O P i V D
  graph : Fn0_d V Y g
  read : ∀ x a, Rd_entry_d x a g ↔ M.mem x V ∧
    ∃ s, M.mem s X ∧ KPair_d M s i x ∧ ∃ u, Rd_entry_d s u q ∧ Rd_entry_d u a f

variable (k : M.Models KP) (sys : It_system_d U K O G X π F r)
    (lim : Di_limit_d X π F r q C S) (seg : Itb_segment_d A C S Y q P Q L H C f)
local_alias "I" => kp_pair_l k
include k sys lim seg

theoremₛ Itb_segment_d.leg_l (iu : M.mem i U) (src : Itp_node_d O P i V D) :
    ∃ g, Itp_leg_d U O P X q C f Y i V D g := by
  obtainₛ Z,prod := ⟪V ×ₖ Y⟫
  obtainₛ g,read := ⟪w ∈ Z | ∃ x ∈ V, ∃ a ∈ Y, ∃ s ∈ X, ∃ u ∈ C, kpair0_sat_l(w,x,a) ∧
    kpair0_sat_l(s,i,x) ∧ rd_entry0_sat_l(s,u,q) ∧ rd_entry0_sat_l(u,a,f)⟫ via₀ k
  have edge x a : Rd_entry_d x a g ↔ M.mem x V ∧
      ∃ s, M.mem s X ∧ KPair_d M s i x ∧ ∃ u, Rd_entry_d s u q ∧ Rd_entry_d u a f := by
    constructor
    · rintro ⟨w,key,wg⟩
      obtain_dep ⟨_,x',xv,a',_,s,sx,u,_,tag,ix,su,ua⟩ := (read w).mp wg
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M key tag
      exact ⟨xv,s,sx,ix,u,su,ua⟩
    · rintro ⟨xv,s,sx,ix,u,su,ua⟩
      obtain ⟨uc,ay⟩ := seg.iso.function.bound_l ua
      obtain_dep ⟨w,key⟩ := I.total x a
      exact ⟨w,key,(read _).mpr ⟨(prod _).mpr ⟨x,xv,a,ay,key⟩,x,xv,a,ay,s,sx,u,uc,key,ix,su,ua⟩⟩
  refine ⟨g,iu,src,⟨fun w h => (prod w).mp ((read w).mp h).1,?_,?_⟩,edge⟩
  · intro x xv
    obtain_dep ⟨s,ix⟩ := I.total i x
    have sx := (sys.tags.nodes s).mpr ⟨i,x,iu,ix,(src.domain x).mp xv⟩
    obtain_dep ⟨u,uc,su⟩ := lim.projection.2.1 _ sx
    obtain_dep ⟨a,ay,ua⟩ := seg.iso.function.2.1 _ uc
    exact ⟨a,ay,(edge _ _).mpr ⟨xv,s,sx,ix,u,su,ua⟩⟩
  · intro x _ a _ b _ xa xb
    obtain_dep ⟨_,s,_,tag,u,su,ua⟩ := (edge _ _).mp xa
    obtain_dep ⟨_,t,_,key,v,tv,vb⟩ := (edge _ _).mp xb
    obtain rfl := I.unique tag key
    obtain rfl := (fn0_function_l k lim.projection).1.2 _ _ _ su tv
    exact (fn0_function_l k seg.iso.function).1.2 _ _ _ ua vb

variable (leg : Itp_leg_d U O P X q C f Y i V D g)
include leg

theoremₛ Itp_leg_d.inject_l : M.IsSetInjectionFromTo I g V Y := by
  refine ⟨fn0_function_l k leg.graph,?_⟩
  intro x y a xa ya
  obtain_dep ⟨_,s,sx,ix,u,su,ua⟩ := (leg.read _ _).mp xa
  obtain_dep ⟨_,t,tx,iy,v,tv,va⟩ := (leg.read _ _).mp ya
  have eq : Di_eq_d F s t := by chaseₛ [seg.iso, lim.kernel]
  obtain rfl := (sys.system.eq_at_l ((sys.tags.index _ _ _ ix).mpr sx)
    ((sys.tags.index _ _ _ iy).mpr tx)).mp eq
  exact (kpair_injective_l M ix iy).2

omit k in
theoremₛ Itp_leg_d.member_l (xa : Rd_entry_d x a g) (yb : Rd_entry_d y b g) :
    M.mem x y ↔ M.mem a b := by
  obtain_dep ⟨xv,s,sx,ix,u,su,ua⟩ := (leg.read _ _).mp xa
  obtain_dep ⟨yv,t,tx,iy,v,tv,vb⟩ := (leg.read _ _).mp yb
  have raw := sys.system.rel_at_l ((sys.tags.index _ _ _ ix).mpr sx)
    ((sys.tags.index _ _ _ iy).mpr tx) (sys.system.identity _ sx) (sys.system.identity _ tx)
  obtain ⟨uc,ay⟩ := seg.iso.function.bound_l ua
  obtain ⟨vc,by'⟩ := seg.iso.function.bound_l vb
  have val := (sys.tags.relation_l ix iy).trans ((and_iff_right sx).trans
    ((and_iff_right tx).trans (leg.source.relation xv yv)))
  exact val.symm.trans (raw.symm.trans ((lim.relation _ _ _ _ su tv).symm.trans
    (seg.iso.member _ uc _ vc _ ay _ by' ua vb)))

omit k sys lim in
theoremₛ Itp_leg_d.predicate_l (xa : Rd_entry_d x a g) : M.mem x D ↔ M.mem a Q := by
  obtain_dep ⟨xv,s,_,ix,u,su,ua⟩ := (leg.read _ _).mp xa
  exact (leg.source.tag xv ix).trans (seg.predicate su ua)

end YesMetaZFC.SetTheory.LargeCardinal
