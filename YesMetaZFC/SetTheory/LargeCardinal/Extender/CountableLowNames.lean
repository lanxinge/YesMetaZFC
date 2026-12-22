import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportLowCollapse
import YesMetaZFC.SetTheory.CountableSelection

/-! # 共同低段上指定点的代表列

每个待同步的值都在低图的有界像之并中。先从低层挑出名字，
再分离支撑列与实际低函数列。其名字集将加入第二根的求值图。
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

structure Ew_low_rows_d (ω d ζ V π j T L A B D : M.Domain) : Prop where
  cover : ∀ x, M.mem x T → ∃ i, M.mem i ω ∧ Rd_entry_d i x L
  node : ∀ p, M.mem p D → Ew_node_d ω d ζ V p
  row : ∀ i a f x, Rd_entry_d i a A → Rd_entry_d i f B → Rd_entry_d i x L →
    ∃ p n y, M.mem p D ∧ Rd_triple_d p n a f ∧ Eg_name_d ω V d ζ V n a f ∧
      Ee_value_d π a f y ∧ Rd_entry_d x y j

theoremₛ Ra_image_union_d.low_rows_l (hw : M.IsOmega ω) (dc : Dc_d I ω)
    (ob : M.IsOrdinal b) (lv : InnerModel.Ja_value_d P b V) (map : Ra_delta_map_d k V W π)
    (dz : Rd_entry_d d ζ π) (small : Ra_enumerable_d d V) (seq : Fseq_space_d I ω ζ S)
    (low : Ra_image_union_d π V X) (fn : M.IsSetFunctionFromTo I j U Y)
    (size : M.CardinalLessOrEqual I U ω) (sub : M.MemberSubset T U) (ne : ∃ x, M.mem x T)
    (inside : ∀ x y, M.mem x T → Rd_entry_d x y j → M.mem y X) :
    ∃ L A B D, Fn0_d ω U L ∧ Fn0_d ω S A ∧ Fn0_d ω V B ∧ M.CardinalLessOrEqual I D ω ∧
      Ew_low_rows_d ω d ζ V π j T L A B D := by
  obtain_dep ⟨x,xt⟩ := ne
  obtain_dep ⟨_,iu⟩ := size
  obtainₛ h,inc := ⟪T ↪ U⟫ using I via sub
  obtain_dep ⟨r,inj⟩ := ZF.exists_compositionInjection Z I inc iu
  obtain_dep ⟨L,fl,back⟩ := ZF.injection_retract_l I Z inj (fun _ h => h) xt
  obtainₛ M',pair := ⟪S ×ₖ V⟫
  obtainₛ G,triple := ⟪ω ×ₖ M'⟫
  obtainₛ H,add := ⟪ω ∪ G⟫
  obtainₛ R,rel,read := ⟪i,p ∈ H | ∃ x y, rd_entry0_sat_l(i,x,L) ∧ rd_entry0_sat_l(x,y,j) ∧
    Eg_denote_d(ω,V,π,d,ζ,V,p,y)⟫ using I
  obtain_dep ⟨J,fj,pick⟩ := dc_uniformize_l Z hw dc (X := G) (R := R) (by
    intro i iw
    obtain_dep ⟨u,ut,iu⟩ := fl.2.2 i iw
    obtain_dep ⟨y,_,uy⟩ := fn.2.2 u (sub _ ut)
    obtain_dep ⟨p,n,a,f,tag,name,val⟩ := (Ra_image_union_d.denote_l Z hw ob lv map dz small low
      (inside u y ut uy)).2
    obtain_dep ⟨v,af,nv⟩ := tag
    have as' := (seq a).mpr ⟨n,name.1,fn0_function_l k name.2.1.1⟩
    have pg := (triple p).mpr ⟨n,name.1,v,(pair v).mpr ⟨a,as',f,name.2.2.1,af⟩,nv⟩
    exact ⟨p,pg,(read i p).mpr ⟨(add i).mpr (.inl iw),(add p).mpr (.inr pg),u,y,iu,uy,n,a,f,⟨v,af,nv⟩,name,val⟩⟩)
  have graph := fn0_function_l k fj
  obtainₛ D,range := ⟪ranₛ(J)⟫ via graph
  have node p (pd : M.mem p D) : Ew_node_d ω d ζ V p := by
    obtain_dep ⟨i,ip⟩ := (range p).mp pd
    obtain_dep ⟨_,_,_,_,_,_,n,a,f,tag,name,_⟩ := (read i p).mp (pick _ _ ip)
    exact ⟨n,a,f,tag,name⟩
  have data i (iw : M.mem i ω) : ∃ p n a f, Rd_entry_d i p J ∧ Rd_triple_d p n a f ∧
      M.mem a S ∧ M.mem f V := by
    obtain_dep ⟨p,_,ip⟩ := fj.2.1 i iw
    obtain_dep ⟨n,a,f,tag,nw,inj,fv,_⟩ := node p ((range p).mpr ⟨i,ip⟩)
    exact ⟨p,n,a,f,ip,tag,(seq a).mpr ⟨n,nw,fn0_function_l k inj.1⟩,fv⟩
  obtainₛ (point) A,fa,ar := ⟪i ∈ ω ↦ a ∈ S | ∃ p n f, rd_entry0_sat_l(i,p,J) ∧
    rd_triple0_sat_l(p,n,a,f)⟫ using I
  case value =>
    intro i iw
    obtain_dep ⟨p,n,a,f,ip,tag,as',_⟩ := data i iw
    refine ⟨a,as',⟨p,n,f,ip,tag⟩,?_⟩
    rintro a' ⟨p',_,_,ip',tag'⟩
    obtain rfl := graph.1.2 i p p' ip ip'
    exact (tag.unique_l tag').2.1
  obtainₛ (point) B,fb,br := ⟪i ∈ ω ↦ f ∈ V | ∃ p n a, rd_entry0_sat_l(i,p,J) ∧
    rd_triple0_sat_l(p,n,a,f)⟫ using I
  case value =>
    intro i iw
    obtain_dep ⟨p,n,a,f,ip,tag,_,fv⟩ := data i iw
    refine ⟨f,fv,⟨p,n,a,ip,tag⟩,?_⟩
    rintro f' ⟨p',_,_,ip',tag'⟩
    obtain rfl := graph.1.2 i p p' ip ip'
    exact (tag.unique_l tag').2.2
  have sw : M.CardinalLessOrEqual I ω ω := ZF.exists_inclusionInjection Z I (fun _ h => h)
  refine ⟨L,A,B,D,(fn0_of_function_l k fl).mono_target_l sub,fn0_of_function_l k fa,
    fn0_of_function_l k fb,ZF.range_size_l I Z (hw.isOrdinal k) sw graph range,?_,node,?_⟩
  · intro u ut
    obtain_dep ⟨i,iw,ui⟩ := inj.1.2.2 u ut
    exact ⟨i,iw,back u i ui⟩
  · intro i a f x ia ifi ix
    obtain_dep ⟨_,p,n,v,ip,tag⟩ := (ar i a).mp ia
    obtain_dep ⟨_,p',_,_,ip',tag'⟩ := (br i f).mp ifi
    obtain rfl := graph.1.2 i p p' ip ip'
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l tag'
    obtain_dep ⟨_,_,u,y,iu,uy,_,_,_,code,name,val⟩ := (read i p).mp (pick _ _ ip)
    obtain rfl := fl.1.2 i u x iu ix
    obtain ⟨rfl,rfl,rfl⟩ := tag.unique_l code
    exact ⟨p,n,y,(range p).mpr ⟨i,ip⟩,tag,name,val,uy⟩

end YesMetaZFC.SetTheory.LargeCardinal
