import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportNames

/-! # 零次移位的代表函数与支撑

π 送出源函数，s 逐点移动支撑。允许目标的输入上界 δ 严格小于 π(d)，
此时取像函数在 δⁿ 上的实际限制。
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
variable {ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

set_predicate Ew_move_d / ew_move_m (ζ ζ' δ π s p q) in M using (Extensional M) :=
  ⟪∃ n a f b u v, rd_triple0_sat_l(p,n,a,f) ∧ rd_triple0_sat_l(q,n,b,v) ∧
    Cp0_d(n,ζ,ζ',a,s,b) ∧ rd_entry0_sat_l(f,u,π) ∧
    ∀ t y, rd_entry0_sat_l(t,y,v) ↔ Fn0_d(n,δ,t) ∧ rd_entry0_sat_l(t,y,u)⟫

theoremₛ ew_move_inj_l (l : M.Models KP) (a₀ : Co_inj0_d n ζ a) (s₀ : Co_inj0_d ζ ζ' s)
    (ab : Cp0_d n ζ ζ' a s b) : Co_inj0_d n ζ' b := by
  refine (co_inj0_iff_l l).mpr ⟨fn0_function_l l ab.1,?_⟩
  intro x y v xv yv
  obtain_dep ⟨p,xp,pv⟩ := (ab.entry_l a₀.1 s₀.1).mp xv
  obtain_dep ⟨q,yq,qv⟩ := (ab.entry_l a₀.1 s₀.1).mp yv
  obtain rfl := ((co_inj0_iff_l l).mp s₀).2 p q v pv qv
  exact ((co_inj0_iff_l l).mp a₀).2 x y p xp yq

theoremₛ Ew_move_d.unique_l (l : M.Models KP) (map : Ra_delta_map_d l X Y π)
    (fs : Fn0_d ζ ζ' s) (np : Ew_node_d ω d ζ X p)
    (one : Ew_move_d ζ ζ' δ π s p q) (two : Ew_move_d ζ ζ' δ π s p r)
    (nq : Ew_node_d ω δ ζ' Y q) (nr : Ew_node_d ω δ ζ' Y r) : q = r := by
  obtain_dep ⟨n,a,f,b,u,v,pt,qt,ab,fu,read⟩ := one
  obtain_dep ⟨_,_,_,b',u',v',pt',rt,ab',fu',read'⟩ := two
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l pt'
  obtain_dep ⟨_,_,_,tag,_,ha,_⟩ := np
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l tag
  obtain rfl := cp0_unique_l l.1 ha.1 fs ab ab'
  obtain rfl := map.inject.1.1.2 f u u' fu fu'
  obtain_dep ⟨_,_,_,tq,_,_,_,D,sp,fn⟩ := nq
  obtain_dep ⟨_,_,_,tr,_,_,_,gn⟩ := nr
  obtain ⟨rfl,rfl,rfl⟩ := qt.unique_l tq
  obtain ⟨rfl,rfl,rfl⟩ := rt.unique_l tr
  have eq : v = v' := by
    refine fn.ext_l l.1 (gn.at_l l.1 sp) fun t td => ?_
    obtain_dep ⟨x,_,tx⟩ := fn.2.1 t td
    exact ⟨x,tx,(read' t x).mpr ((read t x).mp tx)⟩
  subst v'
  exact pn_triple_unique_l l.1 qt rt

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X) (dst : Eg_source_d ω δ Y)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (inj : Co_inj0_d ζ ζ' s)
include hw src dst map dd sub inj

theoremₛ Ew_node_d.move_l (np : Ew_node_d ω d ζ X p) :
    ∃ q, Ew_node_d ω δ ζ' Y q ∧ Ew_move_d ζ ζ' δ π s p q := by
  obtain_dep ⟨n,a,f,pt,nw,ha,fx,fun'⟩ := np
  obtain_dep ⟨b,ab⟩ := cp0_exists_l k ha.1 inj.1
  obtain_dep ⟨D,D',_,sp,im,sq⟩ := src.spaces_l Z hw map dd nw
  obtain_dep ⟨E,_,se⟩ := dst.space n nw
  obtain_dep ⟨B,bx,ran⟩ := src.closed.exists_l k .range fx fx fx
  obtain_dep ⟨B',by',bb⟩ := map.inject.1.2.2 B bx
  obtain_dep ⟨u,uy,fu⟩ := map.inject.1.2.2 f fx
  have fn := (fun'.at_l Z.1 sp).retarget_l (C := B) (fun t x tx => (ran x).mpr ⟨t,tx⟩)
  have fof : Fn0_d D' B' u := by
    transferₛ from fn via map.delta using [im,bb,fu,fn0_delta_l] reading fn0_sat_l
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)
    delta0 := deltaₛ rd_entry0_delta_l .. }
  let η : Env M 1 := ⟨fun _ => u,fun _ => Y⟩
  have read y t : φ.denote η y t ↔ Rd_entry_d t y u := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨v,vy,new,at'⟩ := dst.uniform_l Z nw se by' φ η (fun _ => uy) (by
    intro t te
    obtain_dep ⟨y,yb,ty⟩ := fof.2.1 t ((sq t).mpr (((se t).mp te).mono_target_l sub))
    exact ⟨y,yb,(read y t).mpr ty⟩)
  obtain_dep ⟨q,qt⟩ := pc_triple_exists_l k n b v
  refine ⟨q,⟨n,b,v,qt,nw,ew_move_inj_l k ha inj ab,vy,E,se,new.mono_target_l (dst.transitive _ by')⟩,
    n,a,f,b,u,v,pt,qt,ab,fu,fun t y => ⟨fun ty =>
      ⟨(se t).mp (new.bound_l ty).1,(read y t).mp (at' _ _ ty)⟩,?_⟩⟩
  rintro ⟨ft,ty⟩
  obtain_dep ⟨z,_,tz⟩ := new.2.1 t ((se t).mpr ft)
  exact (fn0_function_l k fof).1.2 t z y ((read _ _).mp (at' t z tz)) ty ▸ tz

end YesMetaZFC.SetTheory.LargeCardinal
