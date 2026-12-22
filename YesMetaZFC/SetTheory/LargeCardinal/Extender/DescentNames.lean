import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentRelation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportEmbedding

/-! # 高代表的低标签名字

将高代表 (a,f) 换成同支撑的低代表 (a,t ↦ ⟨i,t⟩)，其中 h(i)=f。
在每个完整赋值上，低标签的偏求值都存在并等于高代表的值。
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

set_predicate Ew_indexed_d / ew_indexed_m (d h p) in M using (Extensional M) :=
  ⟪∃ n a f, rd_triple0_sat_l(p,n,a,f) ∧ ∃ i ∈ d, rd_entry0_sat_l(i,f,h)⟫

set_predicate Ew_label_d / ew_label_m (d ζ S T h D p q) in M using (Extensional M) :=
  ⟪∀ e, Fn0_d(ζ,d,e) → ∀ x y, Ew_value_d(d,ζ,p,e,x) → Ew_value_d(d,ζ,q,e,y) →
    y ∈ D ∧ Ew_tag_d(d,S,T,h,y,x)⟫

theoremₛ Ew_indexed_d.label_l (src : Eg_source_d ω d V) (dv : M.mem d V)
    (seq : Fseq_space_d I ω d S) (prod : M.IsCartesianProduct I D d S) (dd : M.mem D V)
    (tr : M.TransitiveSet T) (ht : M.mem h T) (np : Ew_node_d ω d ζ X p)
    (idx : Ew_indexed_d d h p) : ∃ q, Ew_node_d ω d ζ V q ∧ Ew_label_d d ζ S T h D p q := by
  obtain_dep ⟨n,a,f,pt,nw,inj,_,fun'⟩ := np
  obtain_dep ⟨m,b,g,code,i,id',ib⟩ := idx
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l code
  have ft := (rd_entry_transitive_l tr ht ib).2
  obtain_dep ⟨E,_,sp⟩ := src.space n nw
  have es t (te : M.mem t E) := (seq t).mpr ⟨n,nw,fn0_function_l k ((sp t).mp te)⟩
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ kpair0_m (.bound 1) (.bound 2) .newest
    delta0 := deltaₛ kpair0_delta_l .. }
  let η : Env M 1 := ⟨fun _ => i,fun _ => V⟩
  have sat w t : φ.denote η w t ↔ KPair_d M w i t := readₛ kpair0_sat_l Z.1 ..
  obtain_dep ⟨r,rv,fr,read⟩ := src.uniform_l Z nw sp dd φ η (fun _ => src.transitive d dv i id') (by
    intro t te
    obtain_dep ⟨w,tag⟩ := I.total i t
    exact ⟨w,(prod w).mpr ⟨i,id',t,es _ te,tag⟩,(sat ..).mpr tag⟩)
  obtain_dep ⟨q,qt⟩ := pc_triple_exists_l k n a r
  refine ⟨q,⟨n,a,r,qt,nw,inj,rv,E,sp,fr.mono_target_l (src.transitive _ dd)⟩,?_⟩
  intro e fe x y px qy
  obtain_dep ⟨t,ct,tx⟩ := (Ew_value_d.read_l pt).mp px
  obtain_dep ⟨u,cu,uy⟩ := (Ew_value_d.read_l qt).mp qy
  obtain rfl := cp0_unique_l Z.1 inj.1 fe ct cu
  obtain ⟨te,yd⟩ := fr.bound_l uy
  exact ⟨yd,(rd_entry_transitive_l tr ft tx).2,i,id',t,es _ te,(sat ..).mp (read _ _ uy),
    f,ft,ib,tx,fun z _ => (fn0_function_l k (fun'.at_l Z.1 sp)).1.2 t x z tx⟩

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (dv : M.mem d V) (base : Ew_source_d k ω d ζ V F)
    (raw : Ew_raw_d ω d ζ V F G R) (col : Wc_map_d G R Y J) (diag : Ew_diag_d d ζ J π)
include hw ob lv dv base raw col diag

theoremₛ Ew_label_d.bound_l (np : Ew_node_d ω d ζ X p) (lab : Ew_label_d d ζ S T h D p q)
    (qy : Rd_entry_d q y J) (dd : Rd_entry_d D D' π) : M.mem y D' := by
  refine (raw.test_l Z hw ob lv dv base col diag qy dd).mpr (base.all_l Z hw fun e fe u qu => ?_)
  obtain_dep ⟨x,_,px,_⟩ := np.value_l k fe
  exact (lab e fe x u px qu).1

end YesMetaZFC.SetTheory.LargeCardinal
