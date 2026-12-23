import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSuccessorBoundSequence

/-! # 后继序数界的理论条目在原界内的编码
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω j i x y a b r V n z t q p s W ξ ζ K l : M.Domain}

variable (k : M.Models KP) in
/-- 公式号 j 保留，首个序数和赋值串一起重排。V 只给两张赋值图提供量词界。 -/
set_predicate Rsu_entry_d / rsu_entry_m (V ω ξ ζ z x) in M using k,k.1 :=
  ⟪∃ i ∈ ζ, ∃ b ∈ ξ, ∃ j ∈ ω, ∃ n ∈ ω, ∃ s ∈ V, ∃ t ∈ V,
    rd_triple0_sat_l(z,i,j,s) ∧ rd_triple0_sat_l(x,b,j,t) ∧
    Rsu_slot_d(ω,ξ,i,b) ∧ Rsu_seq_d(ω,ξ,ζ,n,s,t)⟫

theoremₛ rsu_entry_delta_l {l} (V ω ξ ζ z x : Term l) :
    (rsu_entry_m V ω ξ ζ z x).IsDelta0 := by
  repeat apply Formula.IsDelta0.existsMem
  exact .conj (rd_triple0_delta_l ..) (.conj (rd_triple0_delta_l ..)
    (.conj (rsu_slot_delta_l ..) (rsu_seq_delta_l ..)))

theoremₛ Rsu_entry_d.scope_l (k : M.Models KP) (code : Rsu_entry_d V ω ξ ζ z x) :
    Rth_scope_d ω ζ z ∧ Rth_scope_d ω ξ x := by
  haveₛ⟨_,iz,_,bi,_,jw,n,nw,_,_,_,_,left,right,_,fs,ft,_⟩ := code
  exact ⟨(rth_scope_l k left).mpr ⟨iz,jw,n,nw,fn0_function_l k fs⟩,
    (rth_scope_l k right).mpr ⟨bi,jw,n,nw,fn0_function_l k ft⟩⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
variable (hw : M.IsOmega ω)
include Z hw

theoremₛ Rsu_entry_d.injective_l (a : Rsu_entry_d V ω ξ ζ z x)
    (b : Rsu_entry_d W ω ξ ζ y x) : z = y := by
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨_,js,ir⟩,left,p,seq⟩ := a
  haveₛ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨_,js',ir'⟩,right,q,seq'⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := left.unique_l right
  obtain rfl := p.injective_l Z hw q
  obtain rfl := seq.injective_l Z hw seq'
  obtain rfl := I.unique js js'
  exact I.unique ir ir'

theoremₛ Rth_scope_d.encode_l (tv : M.TransitiveSet V) (cv : Rd_closed_d V) (iv : M.mem ξ V)
    (wk : M.MemberSubset ω ξ) (next : M.SuccessorOf ζ ξ)
    (scope : Rth_scope_d ω ζ z) : ∃ x, Rsu_entry_d V ω ξ ζ z x := by
  haveₛ⟨i,iz,_,_,r,_,ir,j,jw,_,_,s,_,js,n,nw,fn⟩ := scope
  haveₛ⟨b,bi,slot,_⟩ := rsu_slot_l Z hw wk next iz
  haveₛ⟨t,seq⟩ := rsu_seq_l Z hw wk next (fn0_function_l k fn)
  have zv := rd_succ_closed_l k cv iv next
  have sv := rd_finite_seq_mem_l Z hw cv iv nw (fn0_function_l k (fn.mono_target_l (tv _ zv)))
  have tv' := rd_finite_seq_mem_l Z hw cv iv nw (fn0_function_l k (seq.2.1.mono_target_l (tv _ iv)))
  haveₛ⟨x,tag⟩ := pc_triple_exists_l k b j t
  exact ⟨x,i,iz,b,bi,j,jw,n,nw,s,sv,t,tv',⟨r,js,ir⟩,tag,slot,seq⟩

end YesMetaZFC.SetTheory.InnerModel
