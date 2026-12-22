import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportCylinder

/-! # 低层名字在导出嵌入中的解释

不要求整个低层是自己的元素。把两个代表函数同时放进一个传递容器，
即可在该容器内形成共同真值表，并与导出嵌入的求值比较。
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

theoremₛ Eg_word_d.enlarge_l (vx : M.MemberSubset V X) (cx : M.MemberSubset C X)
    (word : Eg_word_d ω V d ζ C p) : Ew_node_d ω d ζ X p := by
  obtain_dep ⟨n,a,f,tag,nw,inj,fv,D,sp,fn⟩ := word
  exact ⟨n,a,f,tag,nw,inj,vx f fv,D,sp,fn.mono_target_l cx⟩

theoremₛ Eg_name_d.bound_l (tc : M.TransitiveSet C) (fc : M.mem f C)
    (name : Eg_name_d ω V d ζ V n a f) : Eg_name_d ω V d ζ C n a f := by
  obtain_dep ⟨nw,inj,fv,D,sp,fn⟩ := name
  exact ⟨nw,inj,fv,D,sp,fn.retarget_l (fun _ _ tu => (rd_entry_transitive_l tc fc tu).2)⟩

variable (hw : M.IsOmega ω) (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V)
    (map : Ra_delta_map_d k V W π) (dz : Rd_entry_d d ζ π)
include hw ob lv map dz

theoremₛ Ew_node_d.denote_l (node : Ew_node_d ω d ζ V p) :
    ∃ x, Eg_denote_d ω V π d ζ V p x ∧ ∀ y, Eg_denote_d ω V π d ζ V p y → x = y := by
  obtain_dep ⟨n,a,f,tag,name⟩ := node
  have src := ja_generated_source_l Z hw ob lv (map.inject.1.input_mem_of_pairMember dz)
  obtain_dep ⟨C,cv,tc,fc⟩ := ja_transitive_enclosure_l Z lv name.2.2.1
  obtain_dep ⟨C',_,cc⟩ := map.inject.1.2.2 C cv
  obtain_dep ⟨x,_,val,uniq⟩ := (name.bound_l tc fc).value_l Z hw src map dz
    (fun _ h => h) (fun _ h => h) cc
  refine ⟨x,⟨n,a,f,tag,name,val⟩,?_⟩
  rintro y ⟨m,r,g,code,_,value⟩
  obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
  exact uniq y value

theoremₛ Eg_denote_d.enclosed_l (val : Eg_denote_d ω V π d ζ V p x) :
    ∃ C T, M.mem C V ∧ Rd_entry_d C T π ∧ M.mem x T := by
  obtain_dep ⟨n,a,f,_,name,out⟩ := val
  have src := ja_generated_source_l Z hw ob lv (map.inject.1.input_mem_of_pairMember dz)
  obtain_dep ⟨C,cv,tc,fc⟩ := ja_transitive_enclosure_l Z lv name.2.2.1
  obtain_dep ⟨T,_,ct⟩ := map.inject.1.2.2 C cv
  obtain_dep ⟨y,yt,_,uniq⟩ := (name.bound_l tc fc).value_l Z hw src map dz
    (fun _ h => h) (fun _ h => h) ct
  exact ⟨C,T,cv,ct,uniq x out ▸ yt⟩

theoremₛ Eg_denote_d.compare_raw_l (base : Ew_source_d k ω d ζ V F)
    (trace : Eg_trace_d ω d ζ V π F) (px : Eg_denote_d ω V π d ζ V p x)
    (qy : Eg_denote_d ω V π d ζ V q y) (o : Bool) :
    Ew_cmp_d o ω d ζ F p q ↔ if o then x = y else M.mem x y := by
  obtain_dep ⟨m,a,f,pt,left,ax⟩ := px
  obtain_dep ⟨n,r,g,qt,right,ry⟩ := qy
  have dv := map.inject.1.input_mem_of_pairMember dz
  have src := ja_generated_source_l Z hw ob lv dv
  obtain_dep ⟨B,bv,pair⟩ := src.closed.exists_l k .pair left.2.2.1 right.2.2.1 left.2.2.1
  obtain_dep ⟨C,cv,tc,bc⟩ := ja_transitive_enclosure_l Z lv bv
  have first := left.bound_l tc (tc _ bc _ ((pair f).mpr (.inl rfl)))
  have second := right.bound_l tc (tc _ bc _ ((pair g).mpr (.inr rfl)))
  obtain_dep ⟨c,T,tv,test⟩ := eg_check_exists_l Z hw ob lv dv cv first second o
  have raw := test.raw_l Z hw base src.closed ob lv dv (fun _ h => h) first second pt qt tv
  exact raw.symm.trans (test.read_l Z hw ob lv dv cv first second src map dz
    (fun _ h => h) (fun _ h => h) trace (fun _ h => h) ax ry tv)

end YesMetaZFC.SetTheory.LargeCardinal
