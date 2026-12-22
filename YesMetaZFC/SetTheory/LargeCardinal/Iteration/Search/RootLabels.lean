import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Search.Agreement

/-! # 任意成功的标记在起点读出同一张图

把一份完整标记本身用作必须满足的配对记录。每个已落入目标层的值
由此保持原样。起点参数的一条记录已足以确定整个起点图。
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

theoremₛ Itb_marks_d.record_l (k : M.Models KP) (m : Itb_marks_d α T A p E R Y P Q L H V W f) :
    Itb_marks_d α T A p E R Y P Q L f V W f := by
  refine ⟨m.labels,m.onto,m.cofinal,?_⟩
  intro x a y b xa yb
  obtain ⟨eq,⟨_,inside,pr⟩,ord,read⟩ := m.compare xa yb
  exact ⟨eq,⟨fun z _ xz => (fn0_function_l k m.labels).1.2 _ _ _ xa xz,inside,pr⟩,ord,read⟩

theoremₛ Itp_last_d.mark_l (last : Itp_last_d T J O G A Y P Q H B i V D g)
    (sa : M.mem s A) (xv : M.mem x V) (yy : M.mem y Y)
    (tag : KPair_d M s i x) (mark : Rd_entry_d s y H) : Rd_entry_d x y g := by
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,lim,seg,leg⟩ := last
  obtain_dep ⟨u,su,uy⟩ := seg.mark sa yy mark
  exact (leg.read x y).mpr ⟨xv,s,(lim.projection.bound_l su).1,tag,u,su,uy⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (diag : Itb_tail_d I α T J O G) (maps : Itp_maps_d k J O G P)
    (target : Ra_level_d Q Y) (qy : M.MemberSubset Q Y) (tr : M.TransitiveSet E)
    (gen : Ra_generated_d k ω D V E a)
    (fix : ∀ ⦃j h⦄, M.mem j J → It_map_d G i j h → ∀ x, M.mem x E → Rd_entry_d x x h)
include hw diag maps target qy tr gen fix
variable (ij : M.mem i J) (src : Itp_node_d O P i V D) (av : M.mem a V) (by' : M.mem b Y)
    (tag : KPair_d M s i a) (mark : Rd_entry_d s b H)
include ij src av by' tag mark

theoremₛ Itb_marks_d.root_l (rows : It_rows_d J O G A p h t) (tab : Itb_table_d A h t E' R)
    (yv : M.MemberSubset Y V') (m : Itb_marks_d α T A p E' R Y P Q A H V' W f)
    (last : Itp_last_d T J O G A Y P Q H B i V D g) (ab : Rd_entry_d a b g)
    (xv : M.mem x V) (key : KPair_d M u i x) :
    ∀ y, Rd_entry_d u y f ↔ Rd_entry_d x y g := by
  have sa := (rows.tags.nodes _).mpr ⟨i,a,ij,tag,(src.domain a).mp av⟩
  have ua := (rows.tags.nodes _).mpr ⟨i,x,ij,key,(src.domain x).mp xv⟩
  obtain_dep ⟨z,_,sz⟩ := m.labels.2.1 _ sa
  have sb : Rd_entry_d s b f := (m.compare sz sz).2.1.1 b by' mark ▸ sz
  have proj := rows.tags.projection.mono_target_l diag.sub
  obtain_dep ⟨B',ans,_⟩ := (m.record_l k).answer_l k diag.tree proj yv
  have match' := ans.match_l k rows tab diag (target.elim fun _ t =>
    ja_value_trans_l (ZF.models_kpi_l Z) t.2)
  obtain_dep ⟨_,g',right,ab'⟩ := match'.start_l k rows ij src av by' tag sb
  obtain rfl := last.agree_l Z hw diag maps target qy tr gen fix right ab ab'
  obtain_dep ⟨v,_,uv⟩ := m.labels.2.1 _ ua
  have si := (rows.tags.index _ _ _ tag).mpr sa
  have ui := (rows.tags.index _ _ _ key).mpr ua
  have ia := diag.sub _ ij
  have cmp := m.compare uv sb
  have vv := (cmp.2.2.1 i ia i ia ui si (yv _ by')).1 (diag.tree.refl i ia)
  have xv' := right.mark_l ua xv (cmp.2.1.2.1 vv ua) key uv
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,leg⟩ := right
  exact fun y => ⟨fun uy => (fn0_function_l k m.labels).1.2 _ _ _ uv uy ▸ xv',
    fun xy => (fn0_function_l k leg.graph).1.2 _ _ _ xv' xy ▸ uv⟩

end YesMetaZFC.SetTheory.LargeCardinal
