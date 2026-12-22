import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Successor

/-! # 从指定起点到后来节点所需的生成规则

极限时直接从旧节点取名。若原名字来自起点以前，
先把它送到起点。后继时保留实际施加的扩张子。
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

def Itp_between_d (T J i : M.Domain) : Prop :=
  ∀ ⦃j u⦄, M.mem j J → Rd_entry_d i u T → Rd_entry_d u j T → M.mem u J

theoremₛ It_order_d.above_l (k : M.Models KP) (tree : It_order_d α T) (ia : M.mem i α) :
    ∃ J, M.mem i J ∧ M.MemberSubset J α ∧ Itp_between_d T J i ∧
      ∀ j, M.mem j J ↔ Rd_entry_d i j T := by
  obtainₛ J,read := ⟪j ∈ α | rd_entry0_sat_l(i,j,T)⟫ via₀ k
  have all j := (read j).trans (and_iff_right_of_imp fun ij => (tree.bound _ _ ij).2)
  exact ⟨J,(all i).mpr (tree.refl i ia),fun _ h => ((read _).mp h).1,
    fun {_ _} _ iu _ => (all _).mpr iu,all⟩

defₛ Itp_growth_d (k) (ω T J O G P i j : M.Domain) : Prop :=
  Itp_covered_d T J O G j ∨ ∃ u V D W E h d L F, M.mem u J ∧ Rd_entry_d i u T ∧
    Itp_edge_d k ω T O G P u j V D W E h d L F

section
variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (graph : It_diagram_d I ω α T O G)
    (start : M.mem i J) (between : Itp_between_d T J i)
    (jj : M.mem j J) (ij : Rd_entry_d i j T) (lt : M.mem i j)
include graph start between jj ij lt

theoremₛ It_limit_d.covered_l (limit : It_limit_d T O G j) : Itp_covered_d T J O G j := by
  rintro y ⟨b,W,Q,jb,key,yw⟩
  obtain_dep ⟨u,uj,edge,h,uh,x,xy⟩ := limit b W Q jb key y yw
  obtain ⟨ua,ja⟩ := graph.order.bound u j edge
  obtain_dep ⟨c,V,R,uc,mv⟩ := graph.model_l Z ua
  obtain_dep ⟨b',W',Q',jb',mw⟩ := graph.model_l Z ja
  have xv := (fillₛ graph.elementary via []).1.1.input_mem_of_pairMember xy
  rcases graph.order.chain i u j ij edge with iu | ui
  · exact ⟨u,x,between jj iu edge,uj,edge,⟨c,V,R,uc,mv.1,xv⟩,h,uh,xy⟩
  obtain_dep ⟨d,X,S,id',mx⟩ := graph.model_l Z (graph.order.bound _ _ ij).1
  obtain_dep ⟨f,uf⟩ := graph.map_l Z ui
  obtain_dep ⟨g,ig⟩ := graph.map_l Z ij
  obtain_dep ⟨z,zx,xz⟩ := (fillₛ graph.elementary via [uf]).1.1.2.2 _ xv
  obtain_dep ⟨v,_,zv⟩ := (fillₛ graph.elementary via [ig]).1.1.2.2 _ zx
  have eq := (fillₛ graph.elementary via [uh]).1.1.1.2 _ _ _ xy
    (graph.comp _ _ _ _ _ _ uf ig uh _ _ _ xz zv)
  exact ⟨i,z,start,lt,ij,⟨d,X,S,id',mx.1,zx⟩,g,ig,eq.symm ▸ zv⟩

end

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (tree : It_tree_d Z ω c α T O G R)
    (models : ∀ i e, Rd_entry_d i e O → It_mem_d I e)
include tree models

theoremₛ It_tree_d.growth_l (P : M.Domain) (start : M.mem i J) (between : Itp_between_d T J i)
    (jj : M.mem j J) (ij : Rd_entry_d i j T) (lt : M.mem i j) :
    Itp_growth_d k ω T J O G P i j := by
  have order := tree.diagram.order
  have ja := (order.bound i j ij).2
  have pred u (prev : It_pred_d T u j) : M.mem u J ∧ Rd_entry_d i u T ∧ Rd_entry_d u j T := by
    have iu := ((prev.2 i).mp ij).resolve_left fun eq => KP.mem_irrefl_d k j (eq ▸ lt)
    have uj := (prev.2 u).mpr (.inr (order.refl u (order.ordinal.transitive j ja u prev.1)))
    exact ⟨between jj iu uj,iu,uj⟩
  rcases (order.ordinal.mem ja).classify Z.1 with empty | ⟨ξ,_,succ⟩ | limit
  · exact (empty _ lt).elim
  · rcases (fillₛ tree.incoming_l via [P]) with ⟨u,up,pad⟩ | ⟨u,V,D,W,E,h,d,L,F,_,_,_,step⟩
    · obtain ⟨uj,_,edge⟩ := pred _ up
      exact .inl (fun y hy => ⟨u,y,uj,up.1,edge,pad y hy⟩)
    · obtain ⟨uj,iu,_⟩ := pred _ step.pred
      exact .inr ⟨u,V,D,W,E,h,d,L,F,uj,iu,step⟩
  · exact .inl ((tree.limits j ja limit).covered_l Z tree.diagram start between jj ij lt)

end YesMetaZFC.SetTheory.LargeCardinal
