import YesMetaZFC.SetTheory.LargeCardinal.Extender.SupportFilter

/-! # 可数批支撑共用一张位置表

先将出现过的坐标无重复地编入 ω，再将编号延拓到所有坐标。
两张延拓图只在实际使用过的坐标上互逆，故也容许有限个坐标。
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

def Ew_coords_d (A C : M.Domain) : Prop :=
  ∀ i a u x, Rd_entry_d i a A → Rd_entry_d u x a → M.mem x C

def Ew_positions_d (ω ζ A Q h f : M.Domain) : Prop :=
  ∀ i a q, Rd_entry_d i a A → Rd_entry_d i q Q →
    ∃ n, M.mem n ω ∧ Cp0_d n ζ ω a h q ∧ Cp0_d n ω ζ q f a

theoremₛ ew_used_l (hw : M.IsOmega ω) (seq : Fseq_space_d I ω ζ S) (fa : Fn0_d ω S A) :
    ∃ C, M.MemberSubset C ζ ∧ M.CardinalLessOrEqual I C ω ∧ Ew_coords_d A C := by
  obtain_dep ⟨C,size,ran⟩ := ec_coordinates_l Z hw seq fa
  refine ⟨C,?_,size,fun i a u x ia ux => (ran x).mpr ⟨i,a,u,ia,ux⟩⟩
  intro x xc
  obtain_dep ⟨_,a,_,ia,ux⟩ := (ran x).mp xc
  obtain_dep ⟨_,_,fn⟩ := (seq a).mp (fa.bound_l ia).2
  exact fn.output_mem_of_pairMember ux

theoremₛ ew_number_l (hw : M.IsOmega ω) (ne : ∃ x, M.mem x ζ)
    (sub : M.MemberSubset C ζ) (size : M.CardinalLessOrEqual I C ω) :
    ∃ h f, Fn0_d ζ ω h ∧ Fn0_d ω ζ f ∧
      ∀ x t, M.mem x C → Rd_entry_d x t h → Rd_entry_d t x f := by
  obtain_dep ⟨r,inj⟩ := size
  obtain_dep ⟨b,fb,id⟩ := fn0_identity_l k C
  have inc : Co_inj0_d C ζ b := ⟨fb.mono_target_l sub,fun _ _ _ _ _ _ ix jx =>
    ((id _ _).mp ix).2.trans ((id _ _).mp jx).2.symm⟩
  have fr := (co_inj0_iff_l k).mpr inj
  obtain_dep ⟨z,_,zw⟩ := hw.1.1
  obtain_dep ⟨h,fh,br⟩ := ew_extend_l Z ⟨z,zw⟩ inc fr.1
  obtain_dep ⟨f,ff,rb⟩ := ew_extend_l Z ne fr inc.1
  refine ⟨h,f,fh,ff,fun x t xc xt => ?_⟩
  have xx := (id x x).mpr ⟨xc,rfl⟩
  exact (rb.value_l fr.1 ff ((br.value_l inc.1 fh xx).mpr xt)).mp xx

theoremₛ ew_positions_l (seq : Fseq_space_d I ω ζ S) (fa : Fn0_d ω S A)
    (space : Fseq_space_d I ω ω T) (cover : Ew_coords_d A C)
    (fh : Fn0_d ζ ω h)
    (back : ∀ x t, M.mem x C → Rd_entry_d x t h → Rd_entry_d t x f) :
    ∃ Q, Fn0_d ω T Q ∧ Ew_positions_d ω ζ A Q h f := by
  obtainₛ Q,fn,read := ⟪i ∈ ω ↦ q ∈ T | ∃ a, rd_entry0_sat_l(i,a,A) ∧
    ∃ n ∈ ω, Fn0_d(n,ζ,a) ∧ Cp0_d(n,ζ,ω,a,h,q)⟫ using I
  case total =>
    intro i iw
    obtain_dep ⟨a,as',ia⟩ := fa.2.1 i iw
    obtain_dep ⟨n,nw,fun'⟩ := (seq a).mp as'
    have an := fn0_of_function_l k fun'
    obtain_dep ⟨q,c⟩ := cp0_exists_l k an fh
    exact ⟨q,a,ia,n,nw,an,c⟩
  case bound =>
    rintro _ q _ ⟨_,_,n,nw,_,c⟩
    exact (space q).mpr ⟨n,nw,fn0_function_l k c.1⟩
  case unique =>
    rintro i _ _ _ ⟨a,ia,n,_,an,c⟩ ⟨b,ib,m,_,bm,g⟩
    obtain rfl := (fn0_function_l k fa).1.2 i a b ia ib
    obtain rfl := an.domain_eq_l Z.1 bm
    exact cp0_unique_l Z.1 an fh c g
  refine ⟨Q,fn0_of_function_l k fn,?_⟩
  intro i a q ia iq
  obtain_dep ⟨_,b,ib,n,nw,an,comp⟩ := (read i q).mp iq
  obtain rfl := (fn0_function_l k fa).1.2 i a b ia ib
  refine ⟨n,nw,comp,an,fun u un => ?_⟩
  obtain_dep ⟨x,xz,ux⟩ := an.2.1 u un
  obtain_dep ⟨t,tw,xt⟩ := fh.2.1 x xz
  exact ⟨t,tw,x,xz,(comp.value_l an fh ux).mpr xt,back x t (cover i a u x ia ux) xt,ux⟩

include Z in
theoremₛ Ew_positions_d.evaluate_l (read : Ew_positions_d ω ζ A Q h f)
    (fh : Fn0_d ζ ω h) (fg : Fn0_d ω d g) (he : Cp0_d ζ ω d h g e)
    (ia : Rd_entry_d i a A) (iq : Rd_entry_d i q Q)
    (an : Fn0_d n ζ a) (ql : Fn0_d m ω q) (qu : Cp0_d m ω d q g u) :
    Cp0_d n ζ d a e u := by
  obtain_dep ⟨r,_,aq,qa⟩ := read i a q ia iq
  obtain rfl := an.domain_eq_l Z.1 qa.1
  obtain rfl := aq.1.domain_eq_l Z.1 ql
  obtain_dep ⟨t,at'⟩ := cp0_exists_l k an he.1
  exact (cp0_unique_l Z.1 aq.1 fg (Cp0_d.assoc_l fh an aq fg he at') qu) ▸ at'

end YesMetaZFC.SetTheory.LargeCardinal
