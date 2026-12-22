import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftRelation
import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedFactor

/-! # 固定支撑时把指定名字拉回移位的原像

代表函数有原像就够了。有限幂函数的条件会自动向下反射，
因此原像仍是合法代表。对一条下降列只须预先捕获可数多个函数。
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

variable (hw : M.IsOmega ω) (src : Eg_source_d ω d X) (ty : M.TransitiveSet Y)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (inj : Co_inj0_d ζ ζ s)
    (fix : ∀ i, M.mem i ζ → Rd_entry_d i i s)
    (raw : Ew_raw_d ω d ζ X F G R) (out : Ew_raw_d ω d' ζ Y F' G' R')
    (motion : Ew_motion_d ζ ζ d' π s G G' T)
include hw src ty map dd inj fix raw out motion

theoremₛ Ew_motion_d.preimage_l (qg : M.mem q G') (tag : Rd_triple_d q n a f) (uf : Rd_entry_d u f π) :
    ∃ p, M.mem p G ∧ Rd_triple_d p n a u ∧ Rd_entry_d p q T := by
  have name := (out.node q).mp qg
  obtain_dep ⟨_,_,_,code,nw,ha,_,fn⟩ := name
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
  obtain_dep ⟨p,pt⟩ := pc_triple_exists_l k n a u
  have old := (src.function_iff_l Z hw map dd ty nw uf).mpr fn
  have np : Ew_node_d ω d ζ X p := ⟨n,a,u,pt,nw,ha,map.inject.1.input_mem_of_pairMember uf,old⟩
  have pg := (raw.node p).mpr np
  have ab : Cp0_d n ζ ζ a s a := by
    refine ⟨ha.1,fun i hi => ?_⟩
    obtain_dep ⟨x,xz,ix⟩ := ha.1.2.1 i hi
    exact ⟨x,xz,x,xz,ix,fix x xz,ix⟩
  have move : Ew_move_d ζ ζ d' π s p q := by
    obtain_dep ⟨D,sp,ff⟩ := fn
    exact ⟨n,a,u,a,f,f,pt,tag,ab,uf,fun t y => ⟨fun h => ⟨(sp t).mp (ff.bound_l h).1,h⟩,And.right⟩⟩
  obtain_dep ⟨v,vg,pv⟩ := motion.1.2.1 p pg
  have eq := (motion.2 pv).unique_l k map inj.1 np move ((out.node v).mp vg) ((out.node q).mp qg)
  exact ⟨p,pg,pt,eq ▸ pv⟩

theoremₛ Ew_motion_d.line_l (line : Fn0_d ω G' L)
    (hit : ∀ i p n a f, Rd_entry_d i p L → Rd_triple_d p n a f → ∃ u, Rd_entry_d u f π) :
    ∃ K', Fn0_d ω G K' ∧ ∀ i p q, Rd_entry_d i p K' → Rd_entry_d i q L → Rd_entry_d p q T := by
  obtainₛ K',fk,read := ⟪i ∈ ω ↦ p ∈ G | ∃ q n a f u, rd_entry0_sat_l(i,q,L) ∧
    rd_triple0_sat_l(q,n,a,f) ∧ rd_entry0_sat_l(u,f,π) ∧ rd_triple0_sat_l(p,n,a,u) ∧
    rd_entry0_sat_l(p,q,T)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨q,qg,iq⟩ := line.2.1 i iw
    obtain_dep ⟨n,a,f,tag,_⟩ := (out.node q).mp qg
    obtain_dep ⟨u,uf⟩ := hit i q n a f iq tag
    obtain_dep ⟨p,_,pt,pq⟩ := motion.preimage_l Z hw src ty map dd inj fix raw out qg tag uf
    exact ⟨p,q,n,a,f,u,iq,tag,uf,pt,pq⟩
  case bound =>
    rintro _ _ _ ⟨_,_,_,_,_,_,_,_,_,pq⟩
    exact (motion.1.bound_l pq).1
  case unique =>
    rintro i _ p v ⟨q,n,a,f,u,iq,tag,uf,pt,_⟩ ⟨q',_,_,_,u',iq',code,uf',vt,_⟩
    obtain rfl := (fn0_function_l k line).1.2 _ _ _ iq iq'
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
    obtain rfl := map.inject.2 _ _ _ uf uf'
    exact pn_triple_unique_l Z.1 pt vt
  refine ⟨K',fn0_of_function_l k fk,fun i p q ip iq => ?_⟩
  obtain_dep ⟨_,v,_,_,_,_,iv,_,_,_,pv⟩ := (read i p).mp ip
  exact (fn0_function_l k line).1.2 _ _ _ iv iq ▸ pv

end YesMetaZFC.SetTheory.LargeCardinal
