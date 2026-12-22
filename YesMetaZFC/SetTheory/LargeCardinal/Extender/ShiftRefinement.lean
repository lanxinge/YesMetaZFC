import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportRefinement

/-! # 移位和支撑细化可交换

在完整赋值上成立的投影关系，可由单射支撑的延拓写成有限幂上的有界条件。
位置表逐点固定，故细化后的函数像在任意目标支撑处都给出相同的值。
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
variable {r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

private set_predicate Ew_project_d / ew_project_m (m n d D E T h f g) in M :=
  ⟪∀ t ∈ E, ∀ x ∈ T, rd_entry0_sat_l(t,x,g) → Eg_pull_at_d(m,n,d,h,D,f,x,t)⟫

private theoremₛ ew_project_delta_l {l} (m n d D E T h f g : Term l) :
    (ew_project_m m n d D E T h f g).IsDelta0 :=
  .forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..) (eg_pull_at_delta_l ..)))

theoremₛ Ew_move_d.refined_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X) (ne : ∃ t, M.mem t d)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (fs : Fn0_d ζ ζ' s) (np : Ew_node_d ω d ζ X p) (move : Ew_move_d ζ ζ' δ π s p q)
    (nw : M.mem n ω) (tag : Co_inj0_d n ζ r) (cov : Ew_covers_d p r)
    (rep : Ew_rep_d d ζ X p n r g) (gg : Rd_entry_d g g' π) (tt : Rd_entry_d T T' π)
    (rr : Cp0_d n ζ ζ' r s r') (fe : Fn0_d ζ' δ e) (ct : Cp0_d n ζ' δ r' e t)
    (xt : M.mem x T') (tx : Rd_entry_d t x g') : Ew_value_d δ ζ' q e x := by
  obtain_dep ⟨m,a,f,b,u,v,pt,qt,ab,fu,read⟩ := move
  obtain_dep ⟨_,_,_,code,mw,ha,_,_⟩ := np
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l code
  obtain_dep ⟨h,fh,proj⟩ := (cov m a f pt).map_l Z ha.1 tag
  have dx := map.inject.1.input_mem_of_pairMember dd
  have wx := src.closed.naturals_l Z hw dx
  have hx := rd_finite_seq_mem_l Z hw src.closed dx mw
    (fn0_function_l k (fh.mono_target_l (src.transitive _ (wx n nw))))
  have hh := map.positions_l Z hw src.transitive wx mw nw hx fh
  have mm := map.natural_l Z hw src.transitive mw (wx m mw)
  have nn := map.natural_l Z hw src.transitive nw (wx n nw)
  obtain_dep ⟨D,D',_,sp,di,_⟩ := src.spaces_l Z hw map dd mw
  obtain_dep ⟨E,E',_,sq,ei,target⟩ := src.spaces_l Z hw map dd nw
  have old : Ew_project_d m n d D E T h f g := by
    intro z ze y _ zy
    obtain_dep ⟨w,fw,cw⟩ := ew_extend_l Z ne tag ((sq z).mp ze)
    obtain_dep ⟨l,cl,ly⟩ := (Ew_value_d.read_l pt).mp (rep.2.2 w fw z cw y zy)
    obtain_dep ⟨v,pv⟩ := cp0_exists_l k fh cw.1
    obtain rfl := cp0_unique_l Z.1 ha.1 fw (Cp0_d.assoc_l tag.1 fh proj fw cw pv) cl
    exact ⟨v,(sp v).mpr pv.1,pv,ly⟩
  have new : Ew_project_d m n d' D' E' T' h u g' := by
    transferₛ from old via map.delta using [mm,nn,dd,di,ei,tt,hh,fu,gg,ew_project_delta_l]
      reading ew_project_sat_l
  obtain_dep ⟨z,_,pull,zu⟩ := new t ((target t).mpr (ct.1.mono_target_l sub)) x xt tx
  have low := pull.retarget_l ct.1
  obtain_dep ⟨w,cw⟩ := cp0_exists_l k fh rr.1
  obtain rfl := cp0_unique_l Z.1 ha.1 fs ab (Cp0_d.assoc_l tag.1 fh proj fs rr cw)
  exact (Ew_value_d.read_l qt).mpr
    ⟨z,Cp0_d.assoc_l rr.1 fh cw fe ct low,(read z x).mpr ⟨low.1,zu⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
