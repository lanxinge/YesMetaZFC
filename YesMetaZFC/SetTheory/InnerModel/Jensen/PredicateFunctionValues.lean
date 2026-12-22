import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateChoice
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaReflection
import YesMetaZFC.Model.SetTheory.Embedding.FiniteArrowCheck

/-! # 一张函数表中各行的有限元求值

定义域是 d 与全部 d 上有限串的积。只要求某行有合法函数值时正确。
未定义的格子可取任意值，表中其余行不必是函数。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω N W H σ f X V F B G μ A P D c c' π j' t' R S T ν : M.Domain}
variable {C Y Y' κ ξ θ χ ζ d x y a b α β U E h t u g p q r s i j X' N' D' W' H' T' R' E' L Q γ γ' τ ρ : M.Domain}

variable {a' b' c₀ u' v' w' x' y' z' z v w q' m n : M.Domain}
variable {F' Y₀ B' P' C' A' W₀ V' X₀ K' D₀ B₀ a₀ Z₀ Z₁ : M.Domain}

set_predicate Rdg_at_d / rdg_at_m (d S T h p y) in M :=
  ⟪∃ i ∈ d, ∃ a ∈ S, ∃ r ∈ T, kpair0_sat_l(p,i,a) ∧ rd_entry0_sat_l(i,r,h) ∧ rd_entry0_sat_l(a,y,r)⟫

theoremₛ rdg_at_delta_l {l} (d S T h p y : Term l) : (rdg_at_m d S T h p y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

set_predicate Rdg_select_d / rdg_select_m (d S T h y p) in M :=
  ⟪∀ z ∈ T, Rdg_at_d(d,S,T,h,p,z) → Rdg_at_d(d,S,T,h,p,y)⟫

theoremₛ rdg_select_delta_l {l} (d S T h y p : Term l) :
    (rdg_select_m d S T h y p).IsDelta0 :=
  .forallMem _ (.imp (rdg_at_delta_l ..) (rdg_at_delta_l ..))

set_predicate Rdg_values_d / rdg_values_m (d S T h D f) in M :=
  ⟪Formula.satisfies_isTransitive_iff(T) ∧ Fn0_d(d,T,h) ∧ Fn0_d(D,T,f) ∧
    (∀ i ∈ d, ∀ a ∈ S, ∃ p ∈ D, kpair0_sat_l(p,i,a)) ∧
    ∀ p ∈ D, ∀ y ∈ T, rd_entry0_sat_l(p,y,f) → Rdg_select_d(d,S,T,h,y,p)⟫

theoremₛ rdg_values_delta_l {l} (d S T h D f : Term l) :
    (rdg_values_m d S T h D f).IsDelta0 :=
  .conj (Formula.isTransitive_delta0 _) (.conj (fn0_delta_l ..) (.conj (fn0_delta_l ..)
    (.conj (.forallMem _ (.forallMem _ (.existsMem _ (kpair0_delta_l ..))))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (rdg_select_delta_l ..)))))))

theoremₛ Rdg_values_d.read_l (k : M.Models KP) (tab : Rdg_values_d d S T h D f)
    (ir : Rd_entry_d i r h) (as' : M.mem a S) (ay : Rd_entry_d a y r) (fn : M.IsSetFunction (kp_pair_l k) r) :
    ∃ p, Rd_entry_d p y f := by
  obtain ⟨tr,fh,ff,has,read⟩ := tab
  obtain ⟨id',rt⟩ := fh.bound_l ir
  obtain_dep ⟨p,pd,tag⟩ := has i id' a as'
  obtain_dep ⟨z,zt,pz⟩ := ff.2.1 p pd
  obtain_dep ⟨_,_,_,_,v,_,key,iv,az⟩ := read p pd z zt pz y
    (rd_entry_transitive_l tr rt ay).2 ⟨i,id',a,as',r,rt,tag,ir,ay⟩
  chaseₛ

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

theoremₛ ja_values_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (dx : M.mem d X) (sx : M.mem S X) (hx : M.mem h X) (fh : Fn0_d d X h)
    (bx : M.mem D X) (prod : M.IsCartesianProduct I D d S) :
    ∃ T f, M.mem T X ∧ M.mem f X ∧ Fn0_d D X f ∧ Rdg_values_d d S T h D f := by
  obtain_dep ⟨T,tx,tr,ht⟩ := ja_transitive_enclosure_l Z lx hx
  let φ : Delta0BinarySchema 4 := {
    code := closedₛ rdg_select_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 1) .newest
    delta0 := deltaₛ rdg_select_delta_l .. }
  let η : Env M 4 := ⟨fun i => [d,S,T,h].get i,fun _ => X⟩
  have sat y p : φ.denote η y p ↔ Rdg_select_d d S T h y p := readₛ rdg_select_sat_l Z.1 ..
  obtain_dep ⟨f,fx,ff,read⟩ := ja_uniform_l Z oa lx bx tx φ η
    (Fin.cases dx (Fin.cases sx (Fin.cases tx (Fin.cases hx (fun i => i.elim0))))) (by
      intro p _
      by_cases has : ∃ y, M.mem y T ∧ Rdg_at_d d S T h p y
      · obtain_dep ⟨y,yt,yes⟩ := has
        exact ⟨y,yt,(sat y p).mpr (fun _ _ _ => yes)⟩
      · exact ⟨h,ht,(sat h p).mpr (fun z zt r => (has ⟨z,zt,r⟩).elim)⟩)
  refine ⟨T,f,tx,fx,ff.mono_target_l (ja_value_trans_l K lx _ tx),tr,
    fh.retarget_l (fun _ _ ir => (rd_entry_transitive_l tr ht ir).2),ff,?_,
    fun p _ y _ e => (sat _ _).mp (read p y e)⟩
  intro i hi a ha
  obtain_dep ⟨p,tag⟩ := I.total i a
  exact ⟨p,(prod p).mpr ⟨i,hi,a,ha,tag⟩,tag⟩

end YesMetaZFC.SetTheory.InnerModel
