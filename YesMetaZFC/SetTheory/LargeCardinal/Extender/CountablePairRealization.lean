import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableLowNames
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableCommonAssignment
import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableRealization

/-! # 第一根初等图与第二根大集条件的共同实现

每个指定点都保留一份低名字。上方的值按低图解释，
下方的值则直接用实现全部测试的同一个赋值求出。
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable {ω X Y c e R S j d d' γ γ' f f' g g' P P' i x y a b r δ : M.Domain}
variable {A V n z t h H D D' F F' q p u v w : M.Domain}
variable {α β η χ μ m u' v' w' E E' B B' J L Q s T c' r : M.Domain}
variable {U W G N ξ ζ Q' Y' T' X' V' W' H' U' A' a' b' x' y' i' m' n' k' : M.Domain}
variable {ρ σ τ γ₀ Y₀ S₀ W₀ D₀ U₀ A₀ X₀ V₀ H₀ d₀ b₀ j₀ : M.Domain}
variable {L₀ D₁ B₀ B₁ T₁ I₀ I₁ σ₀ σ₁ F₀ F₁ j₁ π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

variable (hw : M.IsOmega ω) (reg : M.IsRegularCardinal I χ) (wc : M.mem ω χ)
    (hh : H_d I χ W) (tn : M.TransitiveSet N) (cl : Rd_closed_d N) (wn : M.mem ω N)
    (closed : ∀ f, Fn0_d ω N f → M.mem f N) (emb : Spred_s1_emb_d I N H W H' σ)
    (tv : M.TransitiveSet V) (vv : Rd_entry_d V V' σ)
include hw reg wc hh tn cl wn closed emb tv vv
variable (tu : M.TransitiveSet U) (size : M.CardinalLessOrEqual I U ω)
    (yy : Rd_entry_d Y Y' σ) (pp : Rd_entry_d P P' σ) (up : Spred_emb_d I ω U D Y' P' j)
include tu size yy pp up

theoremₛ Ew_low_rows_d.realize_l (ne : ∃ x, M.mem x d) (dc : Dc_d I ω)
    (map : Ra_delta_map_d k V W' π) (dz : Rd_entry_d d ζ π) (sub : M.MemberSubset π σ)
    (seq : Fseq_space_d I ω ζ S) (fam : Es_family_d I π d ζ S F)
    (fl : Fn0_d ω U L) (fa : Fn0_d ω S A) (fb : Fn0_d ω V B)
    (rows : Ew_low_rows_d ω d ζ V π j T L A B E)
    (small : M.CardinalLessOrEqual I X ω) (has : ∃ x, M.mem x X)
    (yes : ∀ x, M.mem x X → Ew_big_d ω d ζ F (fun e => Rd_entry_d x e R)) :
    ∃ j' e, Spred_emb_d I ω U D Y P j' ∧ Fn0_d ζ d e ∧ (∀ x, M.mem x X → Rd_entry_d x e R) ∧
      ∀ x, M.mem x T → ∃ p y z, M.mem p E ∧ Eg_denote_d ω V π d ζ V p y ∧
        Rd_entry_d x y j ∧ Ew_value_d d ζ p e z ∧ Rd_entry_d x z j' := by
  have part {x y} (xy : Rd_entry_d x y π) : Rd_entry_d x y σ := by
    obtain_dep ⟨p,tag,h⟩ := xy
    exact ⟨p,tag,sub p h⟩
  obtain_dep ⟨A',B',fa',fb',hit,meet⟩ := ew_test_columns_l Z hw dc seq fam
    (fun _ h => h) map.inject.1 small has yes
  obtain_dep ⟨j',e,low,fe,all,eq⟩ := ew_pair_assignment_l C hw reg wc hh tn cl wn closed emb
    (part dz) tv vv tu size yy pp up ne seq fa' fa fb' fb fl (by
      intro i a E ia ie
      obtain_dep ⟨u,eu,au⟩ := hit i a E ia ie
      exact ⟨u,part eu,au⟩) (by
      intro i a f x ia ifi ix
      obtain_dep ⟨_,_,y,_,_,_,⟨v,fv,ay⟩,xy⟩ := rows.row i a f x ia ifi ix
      exact ⟨y,⟨v,part fv,ay⟩,xy⟩)
  refine ⟨j',e,low,fe,meet e fe all,fun x xt => ?_⟩
  obtain_dep ⟨i,iw,ix⟩ := rows.cover _ xt
  obtain_dep ⟨a,_,ia⟩ := fa.2.1 i iw
  obtain_dep ⟨f,_,ifi⟩ := fb.2.1 i iw
  obtain_dep ⟨p,n,y,pe,tag,name,val,xy⟩ := rows.row i a f x ia ifi ix
  obtain_dep ⟨t,z,at',tz,xz⟩ := eq i a f x n ia ifi ix name.2.1.1
  exact ⟨p,y,z,pe,⟨n,a,f,tag,name,val⟩,xy,(Ew_value_d.read_l tag).mpr ⟨t,at',tz⟩,xz⟩

end YesMetaZFC.SetTheory.LargeCardinal
