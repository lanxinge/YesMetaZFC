import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportNames

/-! # 与旧测度分量逐项核对

把一个源内集合沿支撑拉回到完整赋值空间。拉回是大集当且仅当
原集合属于相应的超滤子。于是旧的共同支撑真值表可以直接判读原始商。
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

variable (hw : M.IsOmega ω) (base : Ew_source_d k ω d ζ X F)
include hw base

theoremₛ Ew_source_d.cylinder_l (cl : Rd_closed_d X) (nw : M.mem n ω)
    (inj : Co_inj0_d n ζ a) (dx : M.mem D X) (sp : Ep_space_d d n D)
    (tx : M.mem T X) (sub : M.MemberSubset T D) :
    Eg_hit_d F a T ↔ Ew_big_d ω d ζ F (fun e => ∀ t, Cp0_d n ζ d a e t → M.mem t T) := by
  constructor
  · rintro ⟨U,au,tu⟩
    exact ⟨n,a,U,T,nw,inj,au,tu,fun _ fe _ c h _ g => cp0_unique_l Z.1 inj.1 fe c g ▸ h⟩
  · intro large
    obtain_dep ⟨U,au⟩ := base.measures.total n a nw inj.1
    obtain_dep ⟨Q,qx,diff⟩ := cl.exists_l k .diff dx tx dx
    rcases (base.measures.at_l Z.1 au inj.1 sp).decides T Q tx sub qx diff with yes | no
    · exact ⟨U,au,yes⟩
    · have miss : Ew_big_d ω d ζ F (fun e => ∃ t, Cp0_d n ζ d a e t ∧ ¬ M.mem t T) :=
        ⟨n,a,U,Q,nw,inj,au,no,fun _ _ t c h => ⟨t,c,((diff t).mp h).2⟩⟩
      obtain_dep ⟨_,_,all,t,c,neg⟩ := large.compatible_l Z base hw miss
      exact (neg (all t c)).elim

theoremₛ Eg_check_d.raw_l {o : Bool} (cl : Rd_closed_d X) (ob : M.IsOrdinal β)
    (lv : InnerModel.Ja_value_d A β V) (dv : M.mem d V) (vx : M.MemberSubset V X)
    (left : Eg_name_d ω V d ζ C m a f) (right : Eg_name_d ω V d ζ C n b g)
    (p₀ : Rd_triple_d p m a f) (q₀ : Rd_triple_d q n b g) (tv : M.mem T V)
    (check : Eg_check_d o ω V d ζ C m a f n b g c T) :
    Eg_hit_d F c T ↔ Ew_cmp_d o ω d ζ F p q := by
  obtain_dep ⟨l,lw,inj,r,_,s,_,fr,fs,ca,cb,D,dv',hD,E,ev,hE,G,gv,hG,truth⟩ := check
  have sp := hD.space_l Z hw ob lv dv left.1 dv'
  have sq := hE.space_l Z hw ob lv dv right.1 ev
  have sc := hG.space_l Z hw ob lv dv lw gv
  have fn := left.2.2.2.at_l Z.1 sp
  have gn := right.2.2.2.at_l Z.1 sq
  rw [base.cylinder_l Z hw cl lw inj (vx _ gv) sc (vx _ tv) truth.1,ew_cmp_iff_l]
  constructor
  · refine fun yes => yes.mono_l fun e fe h x y px qy => ?_
    obtain_dep ⟨t,ct⟩ := cp0_exists_l k inj.1 fe
    obtain_dep ⟨u,ru⟩ := cp0_exists_l k fr ct.1
    obtain_dep ⟨v,sv⟩ := cp0_exists_l k fs ct.1
    obtain_dep ⟨u',cu,ux⟩ := (Ew_value_d.read_l p₀).mp px
    obtain_dep ⟨v',cv,vy⟩ := (Ew_value_d.read_l q₀).mp qy
    obtain rfl := cp0_unique_l Z.1 ca.1 fe (Cp0_d.assoc_l inj.1 fr ca fe ct ru) cu
    obtain rfl := cp0_unique_l Z.1 cb.1 fe (Cp0_d.assoc_l inj.1 fs cb fe ct sv) cv
    exact (truth.read_l k sp sq sc fn gn ct.1 fr fs ru sv ux vy).mp (h t ct)
  · refine fun yes => yes.mono_l fun e fe h t ct => ?_
    obtain_dep ⟨u,ru⟩ := cp0_exists_l k fr ct.1
    obtain_dep ⟨v,sv⟩ := cp0_exists_l k fs ct.1
    obtain_dep ⟨x,_,ux⟩ := fn.2.1 u ((sp u).mpr ru.1)
    obtain_dep ⟨y,_,vy⟩ := gn.2.1 v ((sq v).mpr sv.1)
    exact (truth.read_l k sp sq sc fn gn ct.1 fr fs ru sv ux vy).mpr
      (h x y ((Ew_value_d.read_l p₀).mpr ⟨u,Cp0_d.assoc_l inj.1 fr ca fe ct ru,ux⟩)
        ((Ew_value_d.read_l q₀).mpr ⟨v,Cp0_d.assoc_l inj.1 fs cb fe ct sv,vy⟩))

end YesMetaZFC.SetTheory.LargeCardinal
