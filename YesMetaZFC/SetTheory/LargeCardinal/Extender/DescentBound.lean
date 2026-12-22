import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentNames

/-! # 在低层商中排除固定编号表内的下降

将每个高名字的前驱关系送到标签关系的像。一个高名字可以有多个标签，
从全部可用标签的像中直接取极小元即可，无需同步选择一列编号。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' C J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (dv : M.mem d V) (base : Ew_source_d k ω d ζ V F)
    (raw : Ew_raw_d ω d ζ V F G R) (col : Wc_map_d G R Y J) (diag : Ew_diag_d d ζ J π)
include hw ob lv dv base raw col diag

theoremₛ Ew_links_d.image_l (rel : Ew_links_d d S T h D L)
    (np : Ew_node_d ω d ζ X p) (nq : Ew_node_d ω d ζ X q)
    (lab₁ : Ew_label_d d ζ S T h D p p') (lab₂ : Ew_label_d d ζ S T h D q q')
    (px : Rd_entry_d p' x J) (qy : Rd_entry_d q' y J) (ll : Rd_entry_d L L' π)
    (pq : Ew_cmp_d false ω d ζ F p q) : Rd_entry_d x y L' := by
  apply raw.apply_l Z hw ob lv dv base col diag px qy ll
  refine ((ew_cmp_iff_l false).mp pq).mono_l fun e fe hit u v pu qv => (rel u v).mpr ?_
  obtain_dep ⟨r,_,pr,_⟩ := np.value_l k fe
  obtain_dep ⟨s,_,qs,_⟩ := nq.value_l k fe
  obtain ⟨ud,ur⟩ := lab₁ e fe r u pr pu
  obtain ⟨vd,vs⟩ := lab₂ e fe s v qs qv
  exact ⟨ud,vd,r,s,ur,vs,hit r s pr qs⟩

theoremₛ Ew_links_d.minimal_l (seq : Fseq_space_d I ω d S) (prod : M.IsCartesianProduct I D d S)
    (tr : M.TransitiveSet T) (ht : M.mem h T) (rel : Ew_links_d d S T h D L)
    (dd : M.mem D V) (im : Rd_entry_d D D' π) (ll : Rd_entry_d L L' π)
    (wf : Wf_rel_d D' L') (ne : ∃ p, M.mem p U)
    (node : ∀ p, M.mem p U → Ew_node_d ω d ζ X p) (idx : ∀ p, M.mem p U → Ew_indexed_d d h p) :
    ∃ p, M.mem p U ∧ ∀ q, M.mem q U → ¬ Ew_cmp_d false ω d ζ F q p := by
  have src := ja_generated_source_l Z hw ob lv dv
  obtainₛ B,read := ⟪y ∈ D' | ∃ p ∈ U, ∃ q ∈ G, rd_entry0_sat_l(q,y,J) ∧
    Ew_label_d(d,ζ,S,T,h,D,p,q)⟫
  have cover p (pu : M.mem p U) : ∃ q y, Rd_entry_d q y J ∧ Ew_label_d d ζ S T h D p q ∧ M.mem y B := by
    obtain_dep ⟨q,nq,lab⟩ := (idx p pu).label_l Z src dv seq prod dd tr ht (node p pu)
    have qg := (raw.node q).mpr nq
    obtain_dep ⟨y,_,qy⟩ := col.function.2.1 q qg
    have yd := lab.bound_l Z hw ob lv dv base raw col diag (node p pu) qy im
    exact ⟨q,y,qy,lab,(read y).mpr ⟨yd,p,pu,q,qg,qy,lab⟩⟩
  obtain_dep ⟨a,au⟩ := ne
  obtain_dep ⟨_,x,_,_,xb⟩ := cover a au
  obtain_dep ⟨y,yb,min⟩ := wf B (fun t h => ((read t).mp h).1) ⟨x,xb⟩
  obtain_dep ⟨_,p,pu,p',_,py,lab⟩ := (read y).mp yb
  refine ⟨p,pu,fun q qu qp => ?_⟩
  obtain_dep ⟨q',z,qz,tag,zb⟩ := cover q qu
  exact min z zb (rel.image_l Z hw ob lv dv base raw col diag (node q qu) (node p pu) tag lab qz py ll qp)

end YesMetaZFC.SetTheory.LargeCardinal
