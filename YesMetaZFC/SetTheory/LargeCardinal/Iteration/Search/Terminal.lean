import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Fixed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLimitModel

/-! # 短被动末模型上的实际图

H 的一条记录指定节点 i 上参数 a 的末端值。
整商同构使 i 落在枝上，且从该节点得到的 Σ₁ 图满足指定等式。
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

def Itp_last_d (T J O G A Y P Q H B i V D g : M.Domain) : Prop :=
  ∃ U K X π F r q C S f, Itb_cut_d T J B U K ∧ It_system_d U K O G X π F r ∧
    Di_limit_d X π F r q C S ∧ Itb_segment_d A C S Y q P Q A H C f ∧
    Itp_leg_d U O P X q C f Y i V D g

theoremₛ Itb_match_d.start_l (k : M.Models KP) (rows : It_rows_d J O G A p h t)
    (ans : Itb_match_d α T J O G A Y P Q A H B) (ij : M.mem i J) (src : Itp_node_d O P i V D)
    (av : M.mem a V) (by' : M.mem b Y) (tag : KPair_d M s i a) (mark : Rd_entry_d s b H) :
    M.mem i B ∧ ∃ g, Itp_last_d T J O G A Y P Q H B i V D g ∧ Rd_entry_d a b g := by
  obtain_dep ⟨U,K,X,π,F,r,q,C,S,f,cut,sys,lim,_,seg⟩ := ans.exact_l k rows
  have sa := (rows.tags.nodes s).mpr ⟨i,a,ij,tag,(src.domain a).mp av⟩
  obtain_dep ⟨u,su,ub⟩ := seg.mark sa by' mark
  have sx := (lim.projection.bound_l su).1
  have iu := (sys.tags.projection.bound_l ((sys.tags.index _ _ _ tag).mpr sx)).2
  obtain_dep ⟨g,leg⟩ := seg.leg_l k sys lim iu src
  exact ⟨((cut.nodes _).mp iu).2,g,⟨U,K,X,π,F,r,q,C,S,f,cut,sys,lim,seg,leg⟩,
    (leg.read _ _).mpr ⟨av,s,sx,tag,u,su,ub⟩⟩

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
variable (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (last : Itp_last_d T J O G A Y P Q H B i V D g)
include diag maps last

theoremₛ Itp_last_d.elementary_l (qy : M.MemberSubset Q Y) :
    Spred_s1_emb_d I V D Y Q g := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,cut,sys,lim,seg,leg⟩ := last
  obtain_dep ⟨_,_,src,ne⟩ := diag.component_l k maps (cut.sub_l _ leg.index)
  obtain ⟨rfl,rfl⟩ := leg.source.unique_l k src
  exact (seg.cone_l k sys lim diag maps cut).sigma_l k ⟨i,leg⟩ ne qy

theoremₛ Itp_last_d.fixed_l (tr : M.TransitiveSet E)
    (fix : ∀ ⦃j h⦄, M.mem j B → M.mem j J → It_map_d G i j h → ∀ x, M.mem x E → Rd_entry_d x x h) :
    ∀ x, M.mem x E → Rd_entry_d x x g := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,cut,sys,lim,seg,leg⟩ := last
  refine leg.fixed_l k sys lim seg diag maps cut tr ?_
  chaseₛ [cut.order, cut.nodes]

theoremₛ Itp_last_d.later_l (jb : M.mem j B) (jj : M.mem j J) (edge : It_map_d G i j h) :
    ∃ W E g', Itp_last_d T J O G A Y P Q H B j W E g' ∧ Spred_s1_emb_d I V D W E h ∧
      Cp0_d V W Y h g' g := by
  obtain_dep ⟨U,K,X,π,F,r,q,C,S,f,cut,sys,lim,seg,leg⟩ := last
  obtain_dep ⟨W,E,dst,_⟩ := diag.component_l k maps jj
  have step := maps.step_l k (cut.sub_l _ leg.index) jj edge leg.source dst
  obtain_dep ⟨g',next⟩ := seg.leg_l k sys lim ((cut.nodes _).mpr ⟨jj,jb⟩) dst
  refine ⟨W,E,g',⟨U,K,X,π,F,r,q,C,S,f,cut,sys,lim,seg,next⟩,step,leg.graph,?_⟩
  intro x xv
  obtain_dep ⟨_,_,_,_,_,_,m⟩ := step
  obtain_dep ⟨w,ww,xw⟩ := m.inject.1.2.2 _ xv
  obtain_dep ⟨y,yy,xy⟩ := leg.graph.2.1 _ xv
  exact ⟨w,ww,y,yy,xw,leg.commute_l k sys lim next edge ww xw xy,xy⟩

end YesMetaZFC.SetTheory.LargeCardinal
