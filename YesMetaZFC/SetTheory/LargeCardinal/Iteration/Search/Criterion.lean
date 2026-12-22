import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Tail
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Preimage

/-! # 一张搜索图与直极限条件的等价性

J 是给定的尾段指标集。候选枝只需在 J 上有共尾的带标号系统。
所有进入检验的名字都在这同一尾段上比较。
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
variable {O K D₁' H₁ r₂ : M.Domain}
variable {Φ : List Lr_formula}

/-- 在允许的无下降尾段 J 上，树序恰好由现有箭头读出。
不要求经过模型下降的节点对有箭头。 -/
structure Itb_tail_d (I : kpair_convention_l.Interpretation M) (α T J O G : M.Domain) : Prop where
  tree : It_order_d α T
  sub : M.MemberSubset J α
  links : It_links_d I α O G
  edges : ∀ ⦃i j⦄, M.mem i J → M.mem j J → (Rd_entry_d i j T ↔ ∃ f, It_map_d G i j f)

theoremₛ It_rel_diagram_d.tail_l (k : M.Models KP)
    (diag : It_rel_diagram_d (kp_pair_l k) α T O G) (sub : M.MemberSubset J α) : Itb_tail_d (kp_pair_l k) α T J O G :=
  ⟨diag.order,sub,diag.links_l,fun {_ _} _ _ => (diag.edge_l k _ _).symm⟩

theoremₛ Itb_tail_d.system_l (k : M.Models KP) (d : Itb_tail_d (kp_pair_l k) α T J O G)
    (cut : Itb_cut_d T J B U K) (ord : Di_order_d U K) :
    ∃ X π F r, It_system_d U K O G X π F r :=
  d.links.system_l k ord (fun i h => d.sub i (cut.sub_l _ h)) fun i j =>
    (cut.order i j).trans (and_congr_right fun iu => and_congr_right fun ju =>
      d.edges (cut.sub_l _ iu) (cut.sub_l _ ju))

def Itb_match_d (α T J O G A Y P Q L H B : M.Domain) : Prop :=
  It_branch_d α T B ∧ ∃ U K X π F r q C S V f, Itb_cut_d T J B U K ∧
    It_system_d U K O G X π F r ∧
    (∀ i, M.mem i α → ∃ x j, Rd_entry_d x j π ∧ (i = j ∨ M.mem i j)) ∧
    Di_limit_d X π F r q C S ∧ Itb_segment_d A C S Y q P Q L H V f

variable (k : M.Models KP) (rows : It_rows_d J O G A p h t) (tab : Itb_table_d A h t E R)
include k rows tab

theoremₛ Itb_match_d.answer_l (match' : Itb_match_d α T J O G A Y P Q L H B) :
    Itb_answer_d α T A p E R Y P Q L H B := by
  obtain_dep ⟨branch,U,K,X,π,F,r,q,C,S,V,f,cut,sys,cf,lim,seg⟩ := match'
  have test := sys.tests_l rows cut.sub_l (cut.linear_l branch) tab
  obtain_dep ⟨D,g,part⟩ := seg.preimage_l k lim test
  exact ⟨X,D,g,(sys.trace_iff_l rows cut branch).mpr cf,part⟩

theoremₛ Itb_answer_d.match_l (diag : Itb_tail_d (kp_pair_l k) α T J O G) (ty : M.TransitiveSet Y)
    (ans : Itb_answer_d α T A p E R Y P Q L H B) : Itb_match_d α T J O G A Y P Q L H B := by
  obtain_dep ⟨X',D,g,trace,part⟩ := ans
  obtain_dep ⟨U,K,cut,order⟩ := itb_cut_l k diag.tree trace.branch J
  obtain_dep ⟨X,π,F,r,sys⟩ := diag.system_l k cut order
  obtain rfl := sys.trace_domain_l rows cut k.1 trace
  have test := sys.tests_l rows cut.sub_l (cut.linear_l trace.branch) tab
  obtain_dep ⟨q,C,S,lim,_⟩ := di_canonical_limit_l k sys.system
  obtain_dep ⟨V,f,seg⟩ := part.quotient_l k lim test ty
  exact ⟨trace.branch,U,K,X,π,F,r,q,C,S,V,f,cut,sys,
    (sys.trace_iff_l rows cut trace.branch).mp trace,lim,seg⟩

omit tab in
theoremₛ Itb_match_d.exact_l (match' : Itb_match_d α T J O G A Y P Q A H B) :
    ∃ U K X π F r q C S f, Itb_cut_d T J B U K ∧
      It_system_d U K O G X π F r ∧ Di_limit_d X π F r q C S ∧
      Wf_rel_d C S ∧ Itb_segment_d A C S Y q P Q A H C f := by
  obtain_dep ⟨_,U,K,X,π,F,r,q,C,S,V,f,cut,sys,_,lim,seg⟩ := match'
  have cv := seg.total_l lim (sys.subrows_l rows cut.sub_l)
  obtain rfl := k.1.eq_of_same_members C V fun x => ⟨cv x,seg.sub x⟩
  exact ⟨U,K,X,π,F,r,q,C,S,f,cut,sys,lim,seg.iso.well_founded_l k,seg⟩

end YesMetaZFC.SetTheory.LargeCardinal
