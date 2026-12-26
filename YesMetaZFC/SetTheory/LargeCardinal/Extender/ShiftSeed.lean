import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftDiagonal

/-! # 移位图在全部有限支撑上的值

源端恒等函数的像在整个像空间上仍为恒等函数，即使再缩小输入域，
它在新支撑上的商值依然是该支撑本身。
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

/-- 恒等函数给出的投影名字在移位后仍为相应支撑的投影。 -/
theoremₛ Eg_source_d.projection_move_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (inj : Co_inj0_d ζ ζ' s)
    (nw : M.mem n ω) (ha : Co_inj0_d n ζ a) (ab : Cp0_d n ζ ζ' a s b) :
    ∃ p, Eg_word_d ω X d ζ X p ∧
      (∀ e t, Cp0_d n ζ d a e t → Ew_value_d d ζ p e t) ∧
      ∀ q, Ew_move_d ζ ζ' δ π s p q → ∀ e t, Cp0_d n ζ' δ b e t → Ew_value_d δ ζ' q e t := by
  haveₛ⟨D,E,ds,sp,de,se⟩ := src.spaces_l Z hw map dd nw
  haveₛ⟨f,fx,fn,id⟩ := src.identity_l Z nw ds sp
  haveₛ⟨p,pt⟩ := pc_triple_exists_l k n a f
  refine ⟨p,⟨n,a,f,pt,nw,ha,fx,D,sp,fn.mono_target_l (src.transitive _ ds)⟩,
    fun _ t ct => (Ew_value_d.read_l pt).mpr ⟨t,ct,id _ ((sp t).mpr ct.1)⟩,?_⟩
  rintro q ⟨_,_,_,b',u,v,code,qt,ab',fu,read⟩
  obtain ⟨rfl,rfl,rfl⟩ := pt.unique_l code
  obtain rfl := cp0_unique_l Z.1 ha.1 inj.1 ab ab'
  have high : Ew_identity_d E u := by
    transferₛ from id via map.delta using [de,fu,ew_identity_delta_l] reading ew_identity_sat_l
  exact fun _ t ct => (Ew_value_d.read_l qt).mpr
    ⟨t,ct,(read t t).mpr ⟨ct.1,high _ ((se t).mpr (ct.1.mono_target_l sub))⟩⟩

/-- 一个支撑和它的像各有投影名字，而且这两个名字在同一条移位边上。 -/
theoremₛ Ew_motion_d.projections_l (hw : M.IsOmega ω) (src : Eg_source_d ω d X)
    (map : Ra_delta_map_d k X Y π) (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d')
    (inj : Co_inj0_d ζ ζ' s) (raw : Ew_raw_d ω d ζ X X F G R)
    (motion : Ew_motion_d ζ ζ' δ π s G G' L)
    (nw : M.mem n ω) (ha : Co_inj0_d n ζ a) (ab : Cp0_d n ζ ζ' a s b) :
    ∃ p q, Rd_entry_d p q L ∧
      (∀ e t, Cp0_d n ζ d a e t → Ew_value_d d ζ p e t) ∧
      ∀ e t, Cp0_d n ζ' δ b e t → Ew_value_d δ ζ' q e t := by
  haveₛ⟨p,np,left,right⟩ := src.projection_move_l Z hw map dd sub inj nw ha ab
  haveₛ⟨q,_,pq⟩ := motion.1.2.1 p ((raw.node p).mpr np)
  exact ⟨p,q,pq,left,right q (motion.2 pq)⟩

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (lx : InnerModel.Ja_value_d A β X)
    (base : Ew_source_d k ω d ζ X F) (map : Ra_delta_map_d k X Y π)
    (dd : Rd_entry_d d d' π) (sub : M.MemberSubset δ d') (inj : Co_inj0_d ζ ζ' s)
    (push : Ew_push_d ω ζ ζ' F F' π s)
include hw ob lx base map dd sub inj push
variable (raw : Ew_raw_d ω d ζ X X F G R) (out : Ew_raw_d ω δ ζ' Y Y F' G' R')
include raw out
variable (oa : M.IsOrdinal α) (ly : InnerModel.Ja_value_d B α Y) (dy : M.mem δ Y)
    (target : Ew_source_d k ω δ ζ' Y F') (motion : Ew_motion_d ζ ζ' δ π s G G' L)
    (col : Wc_map_d G R U J) (image : Wc_map_d G' R' V J')
include oa ly dy target motion col image

omit push in
theoremₛ Ew_square_d.seed_l (sq : Ew_square_d J L J' τ)
    (old : Ew_seeds_d ω d ζ J) (new : Ew_seeds_d ω δ ζ' J')
    (nw ha ab) :
    Rd_entry_d a b τ := by
  have dx := map.inject.1.input_mem_of_pairMember dd
  haveₛ src := ja_generated_source_l via [lx]
  haveₛ⟨p,q,pq,left,right⟩ := motion.projections_l via []
  obtain ⟨pg,qg⟩ := motion.1.bound_l pq
  haveₛ⟨r,ra,eval⟩ := old nw ha
  have pa : Rd_entry_d p a J := by
    apply raw.replace_l Z hw base (ew_zero_separates_l Z hw ob lx dx base) col pg ra
    intro e fe
    haveₛ⟨t,ct⟩ := cp0_exists_l k ha.1 fe
    exact ⟨t,left e t ct,(eval e fe t).mpr ct⟩
  haveₛ⟨w,wb,value⟩ := new nw (ew_move_inj_l k ha inj ab)
  refine (sq a b).mpr ⟨p,q,pa,pq,out.replace_l Z hw target (ew_zero_separates_l Z hw oa ly dy target) image qg wb ?_⟩
  intro e fe
  haveₛ⟨t,ct⟩ := cp0_exists_l k ab.1 fe
  balance via []

end YesMetaZFC.SetTheory.LargeCardinal
