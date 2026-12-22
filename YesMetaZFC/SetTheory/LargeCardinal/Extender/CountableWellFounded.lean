import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableRealization
import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportNames
import YesMetaZFC.SetTheory.Collapse.RelationSequence

/-! # 可数闭壳导出的原始商良基

若有下降链，同时实现全部相邻边的测试。取链上名字在公共赋值下
的全部值，在其中取一个隶属极小元。下一条边使它还有更小的成员。
整个推理不使用商的坍塌图，也不假设代表函数属于壳。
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

set_predicate Ew_descend_d / ew_descend_m (d ζ L i e) in M using (Extensional M) :=
  ⟪∃ r p q, Formula.satisfies_isSuccessor_iff(r,i) ∧
    rd_entry0_sat_l(i,p,L) ∧ rd_entry0_sat_l(r,q,L) ∧
    ∀ x y, Ew_value_d(d,ζ,q,e,x) → Ew_value_d(d,ζ,p,e,y) → x ∈ y⟫

variable (hw : M.IsOmega ω) (tn : M.TransitiveSet N) (tw : M.TransitiveSet W)
    (cl : Rd_closed_d N) (wn : M.mem ω N) (emb : Spred_s1_emb_d I N H W H' σ)
    (dz : Rd_entry_d d ζ σ)
include hw tn tw cl wn emb dz
variable (closed : ∀ f, Fn0_d ω N f → M.mem f N)
    (lines : ∀ f, Fn0_d ω ζ f → M.mem f W) (ne : ∃ x, M.mem x d)
include closed lines ne

theoremₛ Ew_raw_d.wf_l (dc : Dc_d I ω) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) (sub : M.MemberSubset π σ)
    (raw : Ew_raw_d ω d ζ X F G R) : Wf_rel_d G R := by
  apply wf_of_no_desc_l Z dc
  intro L fl desc
  obtainₛ D,sp := ⟪ζ ⟶ d⟫ using I
  obtainₛ B,add := ⟪ω ∪ D⟫
  obtainₛ Q,rel,row := ⟪i,e ∈ B | Ew_descend_d(d,ζ,L,i,e)⟫ using I
  have big i (iw : M.mem i ω) : Ew_big_d ω d ζ F (fun e => Rd_entry_d i e Q) := by
    obtain_dep ⟨r,succ,rw⟩ := hw.1.2 i iw
    obtain_dep ⟨p,_,ip⟩ := fl.2.1 i iw
    obtain_dep ⟨q,_,rq⟩ := fl.2.1 r rw
    have cmp := ((raw.edge q p).mp (desc i r p q succ ip rq)).2.2
    exact ((ew_cmp_iff_l false).mp cmp).mono_l fun e fe h => (row i e).mpr
      ⟨(add i).mpr (.inl iw),(add e).mpr (.inr ((sp e).mpr (fn0_function_l k fe))),r,p,q,succ,ip,rq,h⟩
  obtain_dep ⟨e,fe,all⟩ := ew_realize_l Z hw tn tw cl wn emb dz closed lines ne dc seq fam sub
    (ZF.exists_inclusionInjection Z I (fun _ h => h)) big
  obtainₛ T,read := ⟪x ∈ X | ∃ i ∈ ω, ∃ p ∈ G, rd_entry0_sat_l(i,p,L) ∧ Ew_value_d(d,ζ,p,e,x)⟫
  have nonempty : ∃ x, M.mem x T := by
    obtain_dep ⟨z,_,zw⟩ := hw.1.1
    obtain_dep ⟨p,pg,zp⟩ := fl.2.1 z zw
    obtain_dep ⟨x,xx,px,_⟩ := ((raw.node p).mp pg).value_l k fe
    exact ⟨x,(read x).mpr ⟨xx,z,zw,p,pg,zp,px⟩⟩
  obtain_dep ⟨x,xt,min⟩ := KP.mem_minimal_exists_d k nonempty
  obtain_dep ⟨_,i,iw,p,_,ip,px⟩ := (read x).mp xt
  obtain_dep ⟨_,_,r,u,q,_,iu,rq,step⟩ := (row i e).mp (all i iw)
  obtain rfl := (fn0_function_l k fl).1.2 i p u ip iu
  obtain ⟨rw,qg⟩ := fl.bound_l rq
  obtain_dep ⟨y,yx,qy,_⟩ := ((raw.node q).mp qg).value_l k fe
  exact min y ((read y).mpr ⟨yx,r,rw,q,qg,rq,qy⟩)
    (step y x qy px)

end YesMetaZFC.SetTheory.LargeCardinal
