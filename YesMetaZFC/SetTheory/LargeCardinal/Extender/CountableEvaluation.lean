import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableDiagram

/-! # 同一赋值上的可数复制图

把小载体中的元素送到其名字在公共赋值上的值。允许同一元素有多个名字，
检验表保证结果与选择无关，这使随后加入的同步名字也能直接使用。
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
variable {J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

def Ew_represents_d (J j D : M.Domain) : Prop :=
  ∀ ⦃x y⦄, Rd_entry_d x y j → ∃ p, M.mem p D ∧ Rd_entry_d p y J

def Ew_evaluates_d (d ζ J j D e f : M.Domain) : Prop :=
  ∀ ⦃x y p z⦄, Rd_entry_d x y j → M.mem p D → Rd_entry_d p y J →
    (Rd_entry_d x z f ↔ Ew_value_d d ζ p e z)

include Z in
theoremₛ Ew_diagram_d.evaluate_l
    (raw : Ew_raw_d ω d ζ X F G R) (dg : M.MemberSubset D G)
    (diagram : Ew_diagram_d d ζ X P Y Q J D e) (names : Ew_represents_d J j D)
    (m : Ra_fin_map_d k U B Y Q j) (card : Ra_cards_d U Y j) :
    ∃ f, Ra_fin_map_d k U B X P f ∧ Ra_cards_d U X f ∧ Ew_evaluates_d d ζ J j D e f := by
  have node {p} (pd : M.mem p D) := (raw.node p).mp (dg p pd)
  have same {p q a b x y} (pd : M.mem p D) (qd : M.mem q D)
      (pa : Rd_entry_d p a J) (qb : Rd_entry_d q b J)
      (px : Ew_value_d d ζ p e x) (qy : Ew_value_d d ζ q e y) :=
    diagram.2 p q p q pd qd pd qd a b a b pa qb pa qb x y x y px qy px qy
  obtainₛ f,fn,read := ⟪x ∈ U ↦ z ∈ X | ∃ y, rd_entry0_sat_l(x,y,j) ∧ ∃ p ∈ D,
    rd_entry0_sat_l(p,y,J) ∧ Ew_value_d(d,ζ,p,e,z)⟫ using I
  case total =>
    intro x xu
    obtain_dep ⟨y,_,xy⟩ := m.inject.1.2.2 x xu
    obtain_dep ⟨p,pd,py⟩ := names xy
    obtain_dep ⟨z,_,pz,_⟩ := (node pd).value_l k diagram.1
    exact ⟨z,y,xy,p,pd,py,pz⟩
  case bound =>
    rintro x z _ ⟨_,_,p,pd,_,pz⟩
    obtain_dep ⟨y,yx,_,eq⟩ := (node pd).value_l k diagram.1
    exact eq z pz ▸ yx
  case unique =>
    rintro x _ u v ⟨a,xa,p,pd,pa,pu⟩ ⟨b,xb,q,qd,qb,qv⟩
    exact (same pd qd pa qb pu qv).1.mp (m.inject.1.1.2 x a b xa xb)
  have eval : Ew_evaluates_d d ζ J j D e f := by
    intro x y p z xy pd py
    refine ⟨?_,fun pz => (read x z).mpr ⟨m.inject.1.input_mem_of_pairMember xy,y,xy,p,pd,py,pz⟩⟩
    intro xz
    obtain_dep ⟨v,_,pv,_⟩ := (node pd).value_l k diagram.1
    have xv := (read x v).mpr ⟨m.inject.1.input_mem_of_pairMember xy,y,xy,p,pd,py,pv⟩
    exact fn.1.2 x v z xv xz ▸ pv
  have get {x z} (xz : Rd_entry_d x z f) := ((read x z).mp xz).2
  have proof := ra_record_map_l k (P := P) (Q := B) fn (by
    intro x y z t u v w h xu yv zw th
    obtain_dep ⟨a,xa,p,pd,pa,pu⟩ := get xu
    obtain_dep ⟨b,yb,q,qd,qb,qv⟩ := get yv
    obtain_dep ⟨c,zc,r,rd,rc,rw⟩ := get zw
    obtain_dep ⟨i,ti,s,sd,si,sh⟩ := get th
    exact (m.record_l k card xa yb zc ti).trans_l
      (diagram.2 p q r s pd qd rd sd a b c i pa qb rc si u v w h pu qv rw sh))
  exact ⟨f,proof.1,proof.2,eval⟩

end YesMetaZFC.SetTheory.LargeCardinal
