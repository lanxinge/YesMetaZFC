import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftCollapse
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportSeed

/-! # 常值图和移位图组成的交换方块

常值名字可以有非空支撑。给每个元组延拓一个完整赋值，就得到
代表函数在整个输入域为常值的有界断言，可直接送出并取限制。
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

private set_predicate Ew_constant_on_d / ew_constant_on_m (D x f) in M :=
  ⟪∀ t ∈ D, rd_entry0_sat_l(t,x,f)⟫

private theoremₛ ew_constant_on_delta_l {l} (D x f : Term l) : (ew_constant_on_m D x f).IsDelta0 :=
  .forallMem _ (rd_entry0_delta_l ..)

theoremₛ Ew_raw_d.replace_l (hw : M.IsOmega ω) (ob : M.IsOrdinal β)
    (lx : InnerModel.Ja_value_d A β X) (dx : M.mem d X) (base : Ew_source_d k ω d ζ X F)
    (raw : Ew_raw_d ω d ζ X F G R) (col : Wc_map_d G R U J)
    (pg : M.mem p G) (qy : Rd_entry_d q y J)
    (same : ∀ e, Fn0_d ζ d e → ∃ x, Ew_value_d d ζ p e x ∧ Ew_value_d d ζ q e x) :
    Rd_entry_d p y J := by
  obtain_dep ⟨v,_,pv⟩ := col.function.2.1 p pg
  have np := (raw.node _).mp pg
  have nq := (raw.node _).mp (col.function.bound_l qy).1
  have eq : Ew_cmp_d true ω d ζ F p q := by
    refine (ew_cmp_iff_l true).mpr (base.all_l Z hw fun e fe x z px qz => ?_)
    obtain_dep ⟨t,pt,qt⟩ := same e fe
    exact (np.unique_l k fe px pt).trans (nq.unique_l k fe qt qz)
  exact (raw.equal_l Z hw ob lx dx base col pv qy).mpr eq ▸ pv

theoremₛ Ew_const_d.image_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X) (ne : ∃ t, M.mem t d)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π)
    (pt : Rd_triple_d p n a f) (nw : M.mem n ω) (ha : Co_inj0_d n ζ a)
    (fu : Rd_entry_d f u π) (px : Ew_const_d d ζ p x) (xy : Rd_entry_d x y π)
    (ht : Fn0_d n d' t) : Rd_entry_d t y u := by
  obtain_dep ⟨D,E,_,sp,de,sq⟩ := src.spaces_l Z hw map dd nw
  have old : Ew_constant_on_d D x f := by
    intro t td
    obtain_dep ⟨e,fe,ct⟩ := ew_extend_l Z ne ha ((sp t).mp td)
    obtain_dep ⟨w,cw,wx⟩ := (Ew_value_d.read_l pt).mp (px e fe)
    exact cp0_unique_l Z.1 ha.1 fe cw ct ▸ wx
  have yes : Ew_constant_on_d E y u := by
    transferₛ from old via map.delta using [de,xy,fu,ew_constant_on_delta_l] reading ew_constant_on_sat_l
  exact yes t ((sq t).mpr ht)

theoremₛ Ew_const_d.move_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X) (ne : ∃ t, M.mem t d)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (np : Ew_node_d ω d ζ X p) (m : Ew_move_d ζ ζ' δ π s p q)
    (px : Ew_const_d d ζ p x) (xy : Rd_entry_d x y π) : Ew_const_d δ ζ' q y := by
  obtain_dep ⟨n,a,f,b,u,v,pt,qt,ab,fu,read⟩ := m
  obtain_dep ⟨_,_,_,tag,nw,ha,_⟩ := np
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l tag
  intro e fe
  obtain_dep ⟨t,ct⟩ := cp0_exists_l k ab.1 fe
  exact (Ew_value_d.read_l qt).mpr ⟨t,ct,(read t y).mpr
    ⟨ct.1,px.image_l Z hw src ne map dd pt nw ha fu xy (ct.1.mono_target_l sub)⟩⟩

theoremₛ Ew_square_d.diagonal_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X) (ne : ∃ t, M.mem t d)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (raw : Ew_raw_d ω d ζ X F G R) (out : Ew_raw_d ω δ ζ' Y F' G' R')
    (oa : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y) (dy : M.mem δ Y)
    (target : Ew_source_d k ω δ ζ' Y F') (motion : Ew_motion_d ζ ζ' δ π s G G' L)
    (col : Wc_map_d G R U J) (image : Wc_map_d G' R' V J')
    (sq : Ew_square_d J L J' τ) (old : Ew_diag_d d ζ J j) (new : Ew_diag_d δ ζ' J' j₀)
    (xy : Rd_entry_d x y π) (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j₀) : Rd_entry_d u v τ := by
  obtain_dep ⟨p,pu,px⟩ := old xu
  obtain_dep ⟨q,qv,qy⟩ := new yv
  have pg := (col.function.bound_l pu).1
  obtain_dep ⟨r,rg,pr⟩ := motion.1.2.1 p pg
  have ry := px.move_l Z hw src ne map dd sub ((raw.node p).mp pg) (motion.2 pr) xy
  exact (sq u v).mpr ⟨p,r,pu,pr,out.replace_l Z hw oa ly dy target image rg qv
    (fun e fe => ⟨y,ry e fe,qy e fe⟩)⟩

end YesMetaZFC.SetTheory.LargeCardinal
