import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableWellFounded
import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedQuotient

/-! # 可数闭壳上的零次长商

壳图 σ 只需含有共同低层的元素，作用源 X 可以在壳外。
限制 σ 到 V 后得到实际测度族。由可数反射建立良基性，再形成传递商。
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

variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cl : Rd_closed_d N) (wn : M.mem ω N) (emb : Spred_s1_emb_d I N H W H' σ)
    (dz : Rd_entry_d d ζ σ)
include hw tn tw cl wn emb dz
variable (closed : ∀ f, Fn0_d ω N f → M.mem f N)
    (lines : ∀ f, Fn0_d ω ζ f → M.mem f W) (ne : ∃ x, M.mem x d)
include closed lines ne

/-- 只生成一次测度表。所有与 V 在 d 的子集上一致的作用源共用它。 -/
theoremₛ eg_closed_quotient_l (dc : Dc_d I ω) (ob : M.IsOrdinal b)
    (lv : InnerModel.Ja_value_d P b V) (vn : M.MemberSubset V N) (dv : M.mem d V)
    (small : Ra_enumerable_d d V) :
    ∃ π S F, M.IsRestrictionOf I π σ V ∧ Ra_delta_map_d k V W π ∧
      Fseq_space_d I ω ζ S ∧ Es_family_d I π d ζ S F ∧
      ∀ {A β X}, M.IsOrdinal β → InnerModel.Ja_value_d A β X → M.MemberSubset V X →
      (∀ T, M.mem T X → M.MemberSubset T d → M.mem T V) →
      ∃ G R Y J j, Ew_source_d k ω d ζ X F ∧ En_source_d ω d ζ X F ∧
        Ew_raw_d ω d ζ X F G R ∧ Wf_rel_d G R ∧ Wc_map_d G R Y J ∧ Ew_diag_d d ζ J j ∧
        Ra_delta_map_d k X Y j ∧ Ra_cofinal_d Y j ∧ Eg_hull_d ω X j d ζ Y ∧
        Eg_trace_d ω d ζ X j F ∧ Rd_entry_d d ζ j ∧
        ∀ x, M.mem x V → ∀ y, Rd_entry_d x y j ↔ Rd_entry_d x y σ := by
  have full := emb.bounded_l k tn tw
  obtainₛ π,res := ⟪σ ↾ V⟫ using I
  have map : Ra_delta_map_d k V W π := by
    refine ⟨⟨res.isSetFunctionFromTo full.inject.1 vn,?_⟩,?_⟩
    · exact fun x y z xz yz => full.inject.2 x y z ((res.2 x z).mp xz).2 ((res.2 y z).mp yz).2
    · exact fun hd hc ρ η h => full.delta hd hc ρ η fun i => ((res.2 _ _).mp (h i)).2
  have sub : M.MemberSubset π σ := by
    intro t tπ
    obtain_dep ⟨x,y,tag⟩ := res.1 t tπ
    obtain_dep ⟨_,s,code,mem⟩ := (res.2 x y).mp ⟨t,tag,tπ⟩
    exact I.unique code tag ▸ mem
  have high := (res.2 d ζ).mpr ⟨dv,dz⟩
  obtain_dep ⟨S,seq⟩ := ZF.fseq_space_exists_l I Z hw ζ
  obtain_dep ⟨F,fam⟩ := es_family_exists_l I Z hw seq π d
  refine ⟨π,S,F,res,map,seq,fam,?_⟩
  intro A β X oa lx vx power
  have agree : Ra_agree_d d V X := ⟨dv,vx,small,power⟩
  have cx := (ja_value_closed_l K oa lx).1
  obtain_dep ⟨G,R,raw⟩ := ew_raw_l Z hw d ζ X F
  have wf := raw.wf_l Z hw tn tw cl wn emb dz closed lines ne dc seq fam sub
  obtain_dep ⟨Y,J,col⟩ := wc_map_exists_l Z wf
  obtain_dep ⟨j,diag,im,co,hull,trace,move,low⟩ :=
    raw.derived_l Z hw ob lv agree oa lx map high ne seq fam col
  exact ⟨G,R,Y,J,j,fam.supports_l Z hw ob lv ne agree cx map high seq,
    fam.normal_l Z hw ob lv agree cx map high seq,raw,wf,col,diag,im,co,hull,trace,move,
    fun x xv y => (low x xv y).trans ((res.2 x y).trans (and_iff_right xv))⟩

end YesMetaZFC.SetTheory.LargeCardinal
