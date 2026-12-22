import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftSurjective

/-! # 等价类满射的两个结论

无须在各等价类中作选择，把一个非空子集的全部原像取回即可反射良基性。
若目标已经坍塌，直接复合两张图便给出源的坍塌，传递载体完全相同。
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
variable {F₀ σ₀ L₀ D₁ j₁ σ₁ J' r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (base : Ew_source_d k ω d ζ X F)
    (raw : Ew_raw_d ω d ζ X F G R) (fn : Fn0_d G₀ G L)
    (edge : ∀ p q u v, Rd_entry_d p u L → Rd_entry_d q v L →
      (Rd_entry_d p q R' ↔ Rd_entry_d u v R)) (onto : Ew_onto_d ω d ζ F G L)
include hw base raw fn edge onto

theoremₛ Ew_onto_d.wf_iff_l : Wf_rel_d G₀ R' ↔ Wf_rel_d G R := by
  refine ⟨?_,fun wf => wf_of_map_l Z wf fn (fun p q u v pq pu qv => (edge _ _ _ _ pu qv).mp pq)⟩
  intro wf B sub ne
  obtainₛ D,all := ⟪p ∈ G₀ | ∃ u, rd_entry0_sat_l(p,u,L) ∧
    ∃ x ∈ B, ew_cmp_sat_l[true] (ω,d,ζ,F,u,x)⟫
  obtain_dep ⟨x,xb⟩ := ne
  obtain_dep ⟨p,u,pu,ux⟩ := onto x (sub _ xb)
  have pd := (all p).mpr ⟨(fn.bound_l pu).1,u,pu,x,xb,ux⟩
  obtain_dep ⟨a,ad,min⟩ := wf D (fun t h => ((all t).mp h).1) ⟨p,pd⟩
  obtain_dep ⟨_,v,av,y,yb,vy⟩ := (all a).mp ad
  refine ⟨y,yb,fun z zb zy => ?_⟩
  obtain_dep ⟨q,w,qw,wz⟩ := onto z (sub _ zb)
  have qd := (all q).mpr ⟨(fn.bound_l qw).1,w,qw,z,zb,wz⟩
  apply min q qd
  apply (edge _ _ _ _ qw av).mpr
  obtain ⟨zg,yg,test⟩ := (raw.edge _ _).mp zy
  have wy := ((raw.node _).mp zg).left_l Z wz.symm_l base hw test
  have wv := ((raw.node _).mp yg).congr_l Z vy.symm_l base hw wy
  exact (raw.edge _ _).mpr ⟨(fn.bound_l qw).2,(fn.bound_l av).2,wv⟩

theoremₛ Ew_onto_d.collapse_l (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (dx : M.mem d X) (col : Wc_map_d G R Y J) :
    ∃ J₀, Wc_map_d G₀ R' Y J₀ ∧ Cp0_d G₀ G Y L J J₀ := by
  obtain_dep ⟨J₀,comp⟩ := cp0_exists_l k fn col.function
  have full x (xy : M.mem x Y) : ∃ p, M.mem p G₀ ∧ Rd_entry_d p x J₀ := by
    obtain_dep ⟨q,qg,qx⟩ := col.onto x xy
    obtain_dep ⟨p,u,pu,uq⟩ := onto q qg
    obtain_dep ⟨y,_,uy⟩ := col.function.2.1 u (fn.bound_l pu).2
    have eq := (raw.equal_l Z hw ob lx dx base col uy qx).mpr uq
    exact ⟨p,(fn.bound_l pu).1,(comp.value_l fn col.function pu).mpr (eq ▸ uy)⟩
  refine ⟨J₀,⟨col.transitive,comp.1,full,?_⟩,comp⟩
  intro p _ x _ px y yy
  obtain_dep ⟨u,pu,ux⟩ := (comp.entry_l fn col.function).mp px
  have rel q (qy : Rd_entry_d q y J₀) : M.mem y x ↔ Rd_entry_d q p R' := by
    obtain_dep ⟨v,qv,vy⟩ := (comp.entry_l fn col.function).mp qy
    refine (raw.member_l Z hw ob lx dx base col vy ux).trans ?_
    exact ((edge q p v u qv pu).trans ((raw.edge v u).trans
      ((and_iff_right (fn.bound_l qv).2).trans (and_iff_right (fn.bound_l pu).2)))).symm
  refine ⟨fun yx => ?_,fun ⟨q,_,qp,qy⟩ => (rel q qy).mpr qp⟩
  obtain_dep ⟨q,qg,qy⟩ := full y yy
  exact ⟨q,qg,(rel q qy).mp yx,qy⟩

omit fn in
/-- 同一传递商上的两张常值图，连同逐点复合等式。 -/
theoremₛ Ew_onto_d.common_l (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (src : Eg_source_d ω d₀ X₀) (ne : ∃ x, M.mem x d₀)
    (map : Ra_delta_map_d k X₀ X π) (dd : Rd_entry_d d₀ d π)
    (old : Ew_raw_d ω d₀ ζ X₀ F₀ G₀ R') (motion : Ew_motion_d ζ ζ d π s G₀ G L)
    (col : Wc_map_d G R Y J) (diag : Ew_diag_d d ζ J j) (emb : Ra_delta_map_d k X Y j) :
    ∃ J₀ j₀, Wc_map_d G₀ R' Y J₀ ∧ Cp0_d G₀ G Y L J J₀ ∧
      Ew_diag_d d₀ ζ J₀ j₀ ∧ Cp0_d X₀ X Y π j j₀ := by
  have dx := map.inject.1.output_mem_of_pairMember dd
  obtain_dep ⟨J₀,low,comp⟩ := onto.collapse_l Z hw base raw motion.1 edge ob lx dx col
  have fp := fn0_of_function_l k map.inject.1
  have fj := fn0_of_function_l k emb.inject.1
  obtain_dep ⟨j₀,c⟩ := cp0_exists_l k fp fj
  refine ⟨J₀,j₀,low,comp,?_,c⟩
  intro x y xy
  obtain_dep ⟨u,xu,uy⟩ := (c.entry_l fp fj).mp xy
  obtain_dep ⟨p,np,px⟩ := src.constant_l Z hw ζ (fp.bound_l xu).1
  obtain_dep ⟨q,qg,pq⟩ := motion.1.2.1 p ((old.node p).mpr np)
  obtain_dep ⟨r,ry,ru⟩ := diag uy
  have qu := px.move_l Z hw src ne map dd (fun _ h => h) np (motion.2 pq) xu
  have qy := raw.replace_l Z hw ob lx dx base col qg ry (fun e fe => ⟨u,qu e fe,ru e fe⟩)
  exact ⟨p,(comp.value_l motion.1 col.function pq).mpr qy,px⟩

end YesMetaZFC.SetTheory.LargeCardinal
