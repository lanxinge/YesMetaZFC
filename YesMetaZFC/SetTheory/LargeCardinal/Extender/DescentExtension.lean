import YesMetaZFC.SetTheory.LargeCardinal.Extender.DescentCoordinates
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportRecovery
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Shift
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalFactor
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCofinalAgreement
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateCommonImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTraceSquare

/-! # 沿低层因子延拓到高作用段

将可数低图 r 分解为 g ∘ τ。在同一可数载体 U 上用 τ 导出长商，
沿 g 移动支撑，目标商由原嵌入 j 的生成表示直接认成 X。
所得图 σ 在整个 V₀ 上等于 g，且 j = σ ∘ j₀。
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

structure Ew_extension_d (l : M.Models KP) (A X V₀ d₀ g X₀ A₀ σ : M.Domain) : Prop where
  level : Ra_level_d A₀ X₀
  map : Ra_delta_map_d l X₀ X σ
  passive : Ra_fin_map_d l X₀ A₀ X A σ
  cofinal : Ra_cofinal_d X σ
  restriction : M.IsRestrictionOf (kp_pair_l l) g σ V₀
  agree : Ra_agree_d d₀ V₀ X₀

variable (hw : M.IsOmega ω) (sample : Ew_sample_d k ω A X V d U P L Q δ j r)
    (tw : M.TransitiveSet V₀) (cw : Rd_closed_d V₀)
    (donor : Ra_delta_map_d k V₀ V g) (dd : Rd_entry_d d₀ d g)
    (sub : ∀ x y, Rd_entry_d x y r → ∃ u, Rd_entry_d u y g)
include hw sample tw cw donor dd sub

theoremₛ Ew_sample_d.extend_l (tx : M.TransitiveSet X) (agree : Ra_agree_d d V X)
    (ne : ∃ x, M.mem x δ) :
    ∃ X₀ A₀ σ j₀, Ew_extension_d k A X V₀ d₀ g X₀ A₀ σ ∧ Ra_delta_map_d k U X₀ j₀ ∧
      Ra_fin_map_d k U P X₀ A₀ j₀ ∧ Ra_cofinal_d X₀ j₀ ∧ Rd_entry_d δ d₀ j₀ ∧
      ∀ x y, Rd_entry_d x y j ↔ ∃ u, Rd_entry_d x u j₀ ∧ Rd_entry_d u y σ := by
  obtain_dep ⟨τ,small,triangle,co⟩ := sample.low_map.factor_l Z donor sub
  have step := (triangle δ d₀).mpr ⟨d,sample.low_index,dd⟩
  have final := co sample.low_cofinal
  have low : Ra_image_union_d τ L V₀ := fun x => ⟨fun xv => by
    obtain_dep ⟨u,v,uv,xv⟩ := final x xv
    exact ⟨u,small.inject.1.input_mem_of_pairMember uv,v,uv,xv⟩,
    fun ⟨_,_,_,uv,xv⟩ => tw _ (small.inject.1.output_mem_of_pairMember uv) _ xv⟩
  obtain_dep ⟨α,oa,lu⟩ := sample.level
  obtain_dep ⟨b,ob,ll⟩ := sample.low_level
  have cl := ja_value_closed_l K oa lu
  have du := sample.agree.sub _ sample.agree.index
  have high := ((sample.restriction.2 _ _).mp sample.low_index).2
  -- 目标商的坍塌和常值图都由原图给定。
  obtain_dep ⟨S,F,G,R,J,seq,fam,base,raw,col,diag,read⟩ :=
    sample.hull.recover_l Z hw oa lu sample.map high tx ne
  obtain_dep ⟨S₀,seq₀⟩ := ZF.fseq_space_exists_l I Z hw d₀
  obtain_dep ⟨F₀,fam₀⟩ := es_family_exists_l I Z hw seq₀ τ δ
  have seed := fam₀.direct_l Z hw ob ll ne small step seq₀
  have base₀ := fam₀.supports_l Z hw ob ll ne sample.agree cl.1 small step seq₀
  obtain_dep ⟨G₀,R',raw₀⟩ := ew_raw_l Z hw δ d₀ U F₀
  obtain_dep ⟨t,ident,top,id⟩ := ra_identity_l Z U P
  obtain_dep ⟨s,inj,res,push⟩ := sample.coordinates_l Z hw tw cw donor dd small triangle id seq₀ fam₀ seq fam
  have ii := (id δ δ).mpr ⟨du,rfl⟩
  obtain_dep ⟨X₀,J₀,j₀,B,σ,col₀,_,left,cu,motion,sq,map,comm⟩ :=
    raw₀.shift_to_l Z hw oa lu base₀ ident ii (fun _ h => h) inj push raw oa lu du base col diag
  -- 低名字全部按 g 求值，故 σ 的限制没有多余的点，也没有遗漏。
  have extend {x y} (xy : Rd_entry_d x y g) : Rd_entry_d x y σ := by
    obtain_dep ⟨p,px⟩ := (Ra_image_union_d.denote_l Z hw ob ll small step sample.agree.small low
      (donor.inject.1.input_mem_of_pairMember xy)).2
    have np : Ew_node_d ω δ d₀ L p := by
      obtain_dep ⟨n,a,f,tag,name,_⟩ := px
      exact ⟨n,a,f,tag,name⟩
    have at' := (raw₀.low_l Z hw ob ll sample.agree oa lu base₀ col₀ small step seed
      (fam₀.trace_l Z seq₀ L) np).mpr px
    obtain_dep ⟨q,qg,pq⟩ := motion.1.2.1 p (col₀.function.bound_l at').1
    have out := sample.move_low_l Z hw tw cw donor dd triangle id res inj px xy
      ((raw.node _).mp qg) (motion.2 pq)
    exact (sq _ _).mpr ⟨p,q,at',pq,(read _ _).mpr out⟩
  have rest : M.IsRestrictionOf I g σ V₀ := by
    refine ⟨donor.inject.1.1.1,fun x y => ⟨fun h => ⟨donor.inject.1.input_mem_of_pairMember h,extend h⟩,?_⟩⟩
    rintro ⟨xv,xy⟩
    obtain_dep ⟨z,_,xz⟩ := donor.inject.1.2.2 x xv
    exact map.inject.1.1.2 _ _ _ (extend xz) xy ▸ xz
  have factor x y : Rd_entry_d x y j ↔ ∃ u, Rd_entry_d x u j₀ ∧ Rd_entry_d u y σ := by
    constructor
    · intro xy
      have xu := sample.map.inject.1.input_mem_of_pairMember xy
      obtain_dep ⟨u,_,xu'⟩ := left.inject.1.2.2 x xu
      exact ⟨u,xu',comm x x u y ((id x x).mpr ⟨xu,rfl⟩) xu' xy⟩
    · rintro ⟨u,xu,uy⟩
      have xx := left.inject.1.input_mem_of_pairMember xu
      obtain_dep ⟨z,_,xz⟩ := sample.map.inject.1.2.2 x xx
      exact map.inject.1.1.2 _ _ _ (comm x x u z ((id _ _).mpr ⟨xx,rfl⟩) xu xz) uy ▸ xz
  have outer : Ra_cofinal_d X σ := by
    intro y yx
    obtain_dep ⟨x,z,xz,yz⟩ := sample.cofinal y yx
    obtain_dep ⟨u,_,uz⟩ := (factor _ _).mp xz
    exact ⟨u,z,uz,yz⟩
  have old : Ra_cofinal_d V g := by
    intro y yv
    obtain_dep ⟨x,z,xz,yz⟩ := sample.low_cofinal y yv
    obtain_dep ⟨u,uz⟩ := sub x z xz
    exact ⟨u,z,uz,yz⟩
  obtain_dep ⟨_,A₀,_,_,lev,_,fin⟩ := left.passive_l Z hw oa lu col₀.transitive cu ⟨δ,du⟩
  have pass := map.trace_square_l Z sample.level cl top fin cu sample.passive comm
  have enum := sample.agree.small.image_l Z small final step
  have same := agree.pull_l Z tw enum donor old dd map rest
  obtain_dep ⟨u,δu,ud⟩ := (factor _ _).mp high
  exact ⟨X₀,A₀,σ,j₀,⟨lev,map,pass,outer,rest,same⟩,left,fin,cu,
    map.inject.2 _ _ _ ud (extend dd) ▸ δu,factor⟩

end YesMetaZFC.SetTheory.LargeCardinal
