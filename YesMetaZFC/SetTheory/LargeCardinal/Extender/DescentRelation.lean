import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateWellFoundedImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFiniteSequences
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedNormal

/-! # 给定高函数表的低隶属关系

标签由函数编号和有限输入组成。表中甚至可以混有非函数，
只在该输入处有唯一值时才给标签赋值。只把隶属关系送回低层。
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

set_predicate Ew_tag_d / ew_tag_m (d S T h p x) in M using (Extensional M) :=
  ⟪x ∈ T ∧ ∃ i ∈ d, ∃ t ∈ S, kpair0_sat_l(p,i,t) ∧ ∃ f ∈ T,
    rd_entry0_sat_l(i,f,h) ∧ rd_entry0_sat_l(t,x,f) ∧
    ∀ y ∈ T, rd_entry0_sat_l(t,y,f) → Formula.satisfies_extensionalEq_iff_eq(x,y)⟫

theoremₛ ew_tag_delta_l {l} (d S T h p x : Term l) : (ew_tag_m d S T h p x).IsDelta0 :=
  .conj (.mem ..) (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
      (.forallMem _ (.imp (rd_entry0_delta_l ..) (.atom ..)))))))))

set_predicate Ew_link_d / ew_link_m (d S T h D w) in M using (Extensional M) :=
  ⟪∃ p ∈ D, ∃ q ∈ D, kpair0_sat_l(w,p,q) ∧ ∃ x ∈ T, ∃ y ∈ T,
    Ew_tag_d(d,S,T,h,p,x) ∧ Ew_tag_d(d,S,T,h,q,y) ∧ x ∈ y⟫

theoremₛ ew_link_delta_l {l} (d S T h D w : Term l) : (ew_link_m d S T h D w).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (.existsMem _ (.existsMem _
    (.conj (ew_tag_delta_l ..) (.conj (ew_tag_delta_l ..) (.mem ..)))))))

theoremₛ Ew_tag_d.unique_l (l : M.Models KP) (fn : M.IsSetFunction (kp_pair_l l) h)
    (px : Ew_tag_d d S T h p x) (py : Ew_tag_d d S T h p y) : x = y := by
  obtain_dep ⟨_,i,_,t,_,it,f,_,a,_,eq⟩ := px
  obtain_dep ⟨yt,j,_,s,_,js,g,_,b,sy,_⟩ := py
  chaseₛ

def Ew_links_d (d S T h D R : M.Domain) : Prop :=
  ∀ p q, Rd_entry_d p q R ↔ M.mem p D ∧ M.mem q D ∧
    ∃ x y, Ew_tag_d d S T h p x ∧ Ew_tag_d d S T h q y ∧ M.mem x y

theoremₛ Ew_links_d.well_founded_l (fn : M.IsSetFunction I h)
    (rel : Ew_links_d d S T h D R) : Wf_rel_d D R := by
  intro U _ ne
  obtainₛ B,read := ⟪x ∈ T | ∃ p ∈ U, Ew_tag_d(d,S,T,h,p,x)⟫
  by_cases pos : ∃ x, M.mem x B
  · obtain_dep ⟨x,xb,min⟩ := KP.mem_minimal_exists_d k pos
    obtain_dep ⟨_,p,pu,px⟩ := (read x).mp xb
    refine ⟨p,pu,fun q qu qp => ?_⟩
    obtain_dep ⟨_,_,y,z,qy,pz,yz⟩ := (rel q p).mp qp
    exact min y ((read y).mpr ⟨qy.1,q,qu,qy⟩) (pz.unique_l k fn px ▸ yz)
  · obtain_dep ⟨p,pu⟩ := ne
    refine ⟨p,pu,fun q qu qp => ?_⟩
    obtain_dep ⟨_,_,y,_,qy,_⟩ := (rel q p).mp qp
    exact pos ⟨y,(read y).mpr ⟨qy.1,q,qu,qy⟩⟩

include Z in
theoremₛ ew_links_l (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d A b V)
    (oa : M.IsOrdinal β) (lx : InnerModel.Ja_value_d B β X) (agree : Ra_agree_d d V X)
    (sv : M.mem S V) (dv : M.mem D V) (tx : M.mem T X) (hx : M.mem h X) :
    ∃ R, M.mem R V ∧ Ew_links_d d S T h D R := by
  have cl := (ja_value_closed_l K ob lv).1
  obtain_dep ⟨P,pv,prod⟩ := ja_prod_l k cl dv dv
  let φ : Delta0UnarySchema 5 := {
    code := closedₛ ew_link_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest
    delta0 := deltaₛ ew_link_delta_l .. }
  let η : Env M 5 := ⟨fun i => [d,S,T,h,D].get i,fun _ => X⟩
  have sat p : φ.denote η p ↔ Ew_link_d d S T h D p := readₛ ew_link_sat_l Z.1 ..
  have vx := agree.sub
  obtain_dep ⟨R,rx,read⟩ := ja_separation_l Z oa lx (vx _ pv) φ η
    (Fin.cases (vx _ agree.index) (Fin.cases (vx _ sv) (Fin.cases tx
      (Fin.cases hx (Fin.cases (vx _ dv) (fun i => i.elim0))))))
  refine ⟨R,agree.subset_l k cl (ja_value_closed_l K oa lx).1 pv rx
    (fun p h => ((read p).mp h).1),fun p q => ⟨?_,?_⟩⟩
  · rintro ⟨w,tag,wr⟩
    obtain_dep ⟨a,ad,c,cd,ac,x,_,y,_,hit⟩ := (sat w).mp ((read w).mp wr).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag ac
    exact ⟨ad,cd,x,y,hit⟩
  · rintro ⟨pd,qd,x,y,px,qy,xy⟩
    obtain_dep ⟨w,tag⟩ := I.total p q
    exact ⟨w,tag,(read w).mpr ⟨(prod w).mpr ⟨p,pd,q,qd,tag⟩,
      (sat w).mpr ⟨p,pd,q,qd,tag,x,px.1,y,qy.1,px,qy,xy⟩⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
