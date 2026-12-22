import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.RootReturn

/-! # 同一候选枝上所有分量的统一求值

先将商投影和指定同构复合为一张图 w。
单个分量的末端图正是 w 在该指标上的一行，因而能对首个分歧节点作分离。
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

def Itp_eval_d (T J O G A Y P Q H B w : M.Domain) : Prop :=
  ∃ U K X π F r q C S f, Itb_cut_d T J B U K ∧ It_system_d U K O G X π F r ∧
    Di_limit_d X π F r q C S ∧ Itb_segment_d A C S Y q P Q A H C f ∧ Cp0_d X C Y q f w

def Itp_row_d (i V w g : M.Domain) : Prop :=
  ∀ ⦃x s⦄, M.mem x V → KPair_d M s i x → ∀ a, Rd_entry_d x a g ↔ Rd_entry_d s a w

theoremₛ Itb_match_d.eval_l (k : M.Models KP) (rows : It_rows_d J O G A p h t)
    (ans : Itb_match_d α T J O G A Y P Q A H B) :
    ∃ w, Itp_eval_d T J O G A Y P Q H B w := by
  obtain_dep ⟨U,K,X,π,F,r,q,C,S,f,cut,sys,lim,_,seg⟩ := ans.exact_l k rows
  balance via [cp0_exists_l k lim.projection seg.iso.function]

variable (k : M.Models KP)
local_alias "I" => kp_pair_l k
variable (run : Itp_eval_d T J O G A Y P Q H B w)
include k run

theoremₛ Itp_eval_d.row_l (ij : M.mem i J) (ib : M.mem i B) (src : Itp_node_d O P i V D) :
    ∃ g, Itp_last_d T J O G A Y P Q H B i V D g ∧ Itp_row_d i V w g := by
  obtain_dep ⟨U,K,X,π,F,r,q,C,S,f,cut,sys,lim,seg,comp⟩ := run
  obtain_dep ⟨g,leg⟩ := seg.leg_l k sys lim ((cut.nodes i).mpr ⟨ij,ib⟩) src
  refine ⟨g,⟨U,K,X,π,F,r,q,C,S,f,cut,sys,lim,seg,leg⟩,?_⟩
  intro x s xv tag a
  rw [leg.read,comp.entry_l lim.projection seg.iso.function]
  constructor
  · rintro ⟨_,t,_,key,u,tu,ua⟩
    exact ⟨u,I.unique key tag ▸ tu,ua⟩
  · rintro ⟨u,su,ua⟩
    exact ⟨xv,s,(lim.projection.bound_l su).1,tag,u,su,ua⟩

omit k in
theoremₛ Itp_eval_d.name_l (sa : Rd_entry_d s a w) (tag : KPair_d M s i x) :
    M.mem i J ∧ M.mem i B ∧ Ep_at_d O i x ∧ M.mem a Y := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,cut,sys,_,_,comp⟩ := run
  obtain ⟨sx,ay⟩ := comp.1.bound_l sa
  have iu := (sys.tags.projection.bound_l ((sys.tags.index _ _ _ tag).mpr sx)).2
  obtain ⟨ij,ib⟩ := (cut.nodes _).mp iu
  exact ⟨ij,ib,sys.tags.at_l sx tag,ay⟩

omit k in
theoremₛ Itp_eval_d.value_l (ij : M.mem i J) (ib : M.mem i B)
    (tag : KPair_d M s i x) (at' : Ep_at_d O i x) : ∃ a, Rd_entry_d s a w := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,cut,sys,_,_,comp⟩ := run
  have sx := (sys.tags.nodes s).mpr ⟨i,x,(cut.nodes _).mpr ⟨ij,ib⟩,tag,at'⟩
  exact (comp.1.2.1 s sx).imp fun _ h => h.2

omit k in
theoremₛ Itp_eval_d.unique_l (sa : Rd_entry_d s a w) (sb : Rd_entry_d s b w) : a = b := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,comp⟩ := run
  balance [comp.1.2.2] via [comp.1.bound_l]

omit k in
theoremₛ Itp_eval_d.arrow_l (sj : M.mem j J) (jb : M.mem j B)
    (at' : Ep_at_d O j y) (tag : KPair_d M s i x) (key : KPair_d M t j y)
    (edge : It_arrow_d G i j x y) (sa : Rd_entry_d s a w) : Rd_entry_d t a w := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,cut,sys,lim,seg,comp⟩ := run
  have sx := (comp.1.bound_l sa).1
  have tx := (sys.tags.nodes t).mpr ⟨j,y,(cut.nodes _).mpr ⟨sj,jb⟩,key,at'⟩
  have st := (sys.arrows _ _ _ _ _ _ tag key).mpr ⟨sx,tx,edge⟩
  obtain_dep ⟨u,su,ua⟩ := (comp.entry_l lim.projection seg.iso.function).mp sa
  obtain_dep ⟨v,_,tv⟩ := lim.projection.2.1 _ tx
  exact (comp.entry_l lim.projection seg.iso.function).mpr ⟨v,tv,lim.commute_l sys.system st su tv ▸ ua⟩

end YesMetaZFC.SetTheory.LargeCardinal
