import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameDomain
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportFilter

/-! # 坍塌前的有限支撑名字和两种原子关系

名字是三元组 ⟨元数，支撑，源函数⟩。给定完整赋值后，先取支撑投影，
再代入源函数。相等与隶属分别由对应点态关系在大集上成立来定义。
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

abbrev Ew_node_d (ω d ζ X p : M.Domain) := Eg_word_d ω X d ζ X p

set_predicate Ew_value_d / ew_value_m (d ζ p e x) in M using (Extensional M) :=
  ⟪∃ n a f t, rd_triple0_sat_l(p,n,a,f) ∧ Cp0_d(n,ζ,d,a,e,t) ∧ rd_entry0_sat_l(t,x,f)⟫

variable (o : Bool) in
set_predicate Ew_cmp_d / ew_cmp_m (ω d ζ F p q) in M using o,(Extensional M) :=
  ⟪∃ n a U P, n ∈ ω ∧ Co_inj0_d(n,ζ,a) ∧ rd_entry0_sat_l(a,U,F) ∧ P ∈ U ∧
    ∀ e, Fn0_d(ζ,d,e) → ∀ t, Cp0_d(n,ζ,d,a,e,t) → t ∈ P →
    ∀ x y, Ew_value_d(d,ζ,p,e,x) → Ew_value_d(d,ζ,q,e,y) →
      (if o then Formula.satisfies_extensionalEq_iff_eq(x,y) else x ∈ y)⟫

theoremₛ ew_cmp_iff_l (o : Bool) :
    Ew_cmp_d o ω d ζ F p q ↔ Ew_big_d ω d ζ F (fun e =>
      ∀ x y, Ew_value_d d ζ p e x → Ew_value_d d ζ q e y → if o then x = y else M.mem x y) := by
  cases o <;> exact Iff.rfl

structure Ew_raw_d (ω d ζ X F G R : M.Domain) : Prop where
  node : ∀ p, M.mem p G ↔ Ew_node_d ω d ζ X p
  edge : ∀ p q, Rd_entry_d p q R ↔ M.mem p G ∧ M.mem q G ∧ Ew_cmp_d false ω d ζ F p q

include Z in
theoremₛ ew_raw_l (hw : M.IsOmega ω) (d ζ X F : M.Domain) :
    ∃ G R, Ew_raw_d ω d ζ X F G R := by
  obtain_dep ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw ζ
  letₛ G := ⟪p ∈ (ω ×ₖ (S ×ₖ X as T) as B) | Eg_word_d(ω,X,d,ζ,X,p)⟫ with cut
  obtainₛ R,rel,edge := ⟪p,q ∈ G | ew_cmp_sat_l[false] (ω,d,ζ,F,p,q)⟫ using I
  refine ⟨G,R,fun p => (cut p).trans (and_iff_right_of_imp ?_),edge⟩
  rintro ⟨n,a,f,⟨u,af,nu⟩,nw,inj,fx,_⟩
  exact (hB p).mpr ⟨n,nw,u,(hT u).mpr
    ⟨a,(seq a).mpr ⟨n,nw,fn0_function_l k inj.1⟩,f,fx,af⟩,nu⟩

theoremₛ Ew_value_d.read_l (code : Rd_triple_d p n a f) :
    Ew_value_d d ζ p e x ↔ ∃ t, Cp0_d n ζ d a e t ∧ Rd_entry_d t x f := by
  refine ⟨?_,fun ⟨t,g,h⟩ => ⟨n,a,f,t,code,g,h⟩⟩
  rintro ⟨_,_,_,t,c,g,h⟩
  obtain ⟨rfl,rfl,rfl⟩ := code.unique_l c
  exact ⟨t,g,h⟩

theoremₛ Ew_node_d.value_l (l : M.Models KP) (node : Ew_node_d ω d ζ X p) (fe : Fn0_d ζ d e) :
    ∃ x, M.mem x X ∧ Ew_value_d d ζ p e x ∧ ∀ y, Ew_value_d d ζ p e y → x = y := by
  obtain_dep ⟨n,a,f,code,_,inj,_,D,sp,fn⟩ := node
  obtain_dep ⟨t,comp⟩ := cp0_exists_l l inj.1 fe
  obtain_dep ⟨x,xx,tx⟩ := fn.2.1 t ((sp t).mpr comp.1)
  refine ⟨x,xx,(Ew_value_d.read_l code).mpr ⟨t,comp,tx⟩,?_⟩
  intro y h
  obtain_dep ⟨u,comp',uy⟩ := (Ew_value_d.read_l code).mp h
  obtain rfl := cp0_unique_l l.1 inj.1 fe comp comp'
  exact (fn0_function_l l fn).1.2 t x y tx uy

theoremₛ Ew_node_d.unique_l (l : M.Models KP) (node : Ew_node_d ω d ζ X p) (fe : Fn0_d ζ d e)
    (h : Ew_value_d d ζ p e x) (g : Ew_value_d d ζ p e y) : x = y := by
  obtain_dep ⟨v,_,_,same⟩ := node.value_l l fe
  exact (same x h).symm.trans (same y g)

theoremₛ Ew_node_d.congr_l (mid : Ew_node_d ω d ζ X q)
    (eq : Ew_cmp_d true ω d ζ F q r) (base : Ew_source_d k ω d ζ X F) (hw : M.IsOmega ω)
    (h : Ew_cmp_d false ω d ζ F p q) : Ew_cmp_d false ω d ζ F p r := by
  apply (ew_cmp_iff_l false).mpr
  have e := ((ew_cmp_iff_l true).mp eq).and_l Z base hw ((ew_cmp_iff_l false).mp h)
  refine e.mono_l fun u hu h x z px rz => ?_
  obtain_dep ⟨y,_,qy,_⟩ := mid.value_l k hu
  exact h.1 y z qy rz ▸ h.2 x y px qy

end YesMetaZFC.SetTheory.LargeCardinal
