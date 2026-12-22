import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Leg

/-! # 实际分支直极限的 Σ₁ 锥

先读出给定末端元素的一个原始名字，把当前节点和该名字送到
枝上同一个较晚节点。两条交换方块同时保留旧参数与新元素。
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

def Itp_legs_d (U O P X q C f Y V D g : M.Domain) : Prop :=
  ∃ i, Itp_leg_d U O P X q C f Y i V D g

variable (k : M.Models KP) (sys : It_system_d U K O G X π F r)
    (lim : Di_limit_d X π F r q C S) (seg : Itb_segment_d A C S Y q P Q L H C f)
local_alias "I" => kp_pair_l k
include k sys lim seg

omit seg in
theoremₛ Itp_leg_d.commute_l (left : Itp_leg_d U O P X q C f Y i V D g)
    (right : Itp_leg_d U O P X q C f Y j W E g') (edge : It_map_d G i j h)
    (yw : M.mem y W) (xy : Rd_entry_d x y h) (xa : Rd_entry_d x a g) : Rd_entry_d y a g' := by
  obtain_dep ⟨_,s,sx,ix,u,su,ua⟩ := (left.read _ _).mp xa
  obtain_dep ⟨t,jy⟩ := I.total j y
  have tx := (sys.tags.nodes t).mpr ⟨j,y,right.index,jy,(right.source.domain _).mp yw⟩
  obtain_dep ⟨v,_,tv⟩ := lim.projection.2.1 _ tx
  have st := (sys.arrows s t i j x y ix jy).mpr ⟨sx,tx,h,edge,xy⟩
  exact (right.read _ _).mpr ⟨yw,t,tx,jy,v,tv,lim.commute_l sys.system st su tv ▸ ua⟩

variable (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (cut : Itb_cut_d T J B U K)
include diag maps cut

theoremₛ Itp_leg_d.extend_l (left : Itp_leg_d U O P X q C f Y i V D g) (ay : M.mem a Y) :
    ∃ v V' D' b h y, Itp_leg_d U O P X q C f Y v V' D' b ∧ Rd_entry_d i v K ∧
      It_map_d G i v h ∧ Spred_s1_emb_d I V D V' D' h ∧ Rd_entry_d y a b := by
  obtain_dep ⟨u,uc,ua⟩ := seg.iso.onto a ay
  obtain_dep ⟨s,su⟩ := (lim.range u).mp uc
  have sx := (lim.projection.bound_l su).1
  obtain_dep ⟨j,x,ju,jx,atJ⟩ := (sys.tags.nodes s).mp sx
  obtain_dep ⟨W,E,src,_⟩ := diag.component_l k maps (cut.sub_l _ ju)
  obtain_dep ⟨g',mid⟩ := seg.leg_l k sys lim ju src
  have xv := (src.domain x).mpr atJ
  have xa := (mid.read x a).mpr ⟨xv,s,sx,jx,u,su,ua⟩
  obtain_dep ⟨v,vu,iv,jv⟩ := sys.system.order.directed i j left.index ju
  obtain_dep ⟨V',D',dst,_⟩ := diag.component_l k maps (cut.sub_l _ vu)
  obtain_dep ⟨b,last⟩ := seg.leg_l k sys lim vu dst
  have vi := cut.sub_l _ vu
  have ii := cut.sub_l _ left.index
  have ji := cut.sub_l _ ju
  obtain_dep ⟨h,ih⟩ := (diag.edges ii vi).mp ((cut.order i v).mp iv).2.2
  obtain_dep ⟨t,jt⟩ := (diag.edges ji vi).mp ((cut.order j v).mp jv).2.2
  have first := maps.step_l k ii vi ih left.source dst
  obtain_dep ⟨_,_,_,_,_,_,step⟩ := maps.step_l k ji vi jt src dst
  obtain_dep ⟨y,yv,xy⟩ := step.inject.1.2.2 x xv
  exact ⟨v,V',D',b,h,y,last,iv,ih,first,mid.commute_l k sys lim last jt yv xy xa⟩

theoremₛ Itb_segment_d.cone_l : Pl_cone_d k (Itp_legs_d U O P X q C f Y) Y Q := by
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ _ _ ⟨i,leg⟩
    exact leg.inject_l k sys lim seg
  · rintro _ _ _ ⟨i,leg⟩ _ _ _ _ xa yb
    exact leg.member_l sys lim seg xa yb
  · rintro _ _ _ ⟨i,leg⟩ _ _ xa
    exact leg.predicate_l seg xa
  · rintro V D g ⟨i,left⟩ a ay
    obtain_dep ⟨v,V',D',b,h,y,last,_,ih,first,ya⟩ :=
      left.extend_l k sys lim seg diag maps cut ay
    refine ⟨V',D',b,h,y,⟨v,last⟩,first,ya,?_⟩
    obtain_dep ⟨_,_,_,_,_,_,move⟩ := first
    exact fun {_ _ _} xz => left.commute_l k sys lim last ih
      (move.inject.1.output_mem_of_pairMember xz) xz

end YesMetaZFC.SetTheory.LargeCardinal
