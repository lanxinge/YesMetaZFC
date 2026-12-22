import YesMetaZFC.SetTheory.LargeCardinal.Extender.DerivedFactor
import YesMetaZFC.SetTheory.LargeCardinal.Extender.ShiftNames

/-! # 移位所需的正测试

每个旧测度一集合的像只需包含一个新测度一集合。这里不要求整个像
都落在缩小后的输入域内。先对低图的交换三角形给出这一条件的实例。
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
variable {r' ζ' π κ ν θ τ' h' L' N' ι G' T₀ α' δ' C' R' p' q' : M.Domain}
variable {E₀ q₀ r₀ t₀ t₁ y₀ y₁ z₀ z₁ x₀ x₁ p₀ p₁ q₁ C₀ C₁ r₁ e₀ e₁ G₀ G₁ J₀ J₁ : M.Domain}

def Ew_push_d (ω ζ ζ' F F' π s : M.Domain) : Prop :=
  ∀ ⦃n a b T U⦄, M.mem n ω → Co_inj0_d n ζ a → Cp0_d n ζ ζ' a s b →
    Rd_entry_d T U π → Eg_hit_d F a T → ∃ P, Eg_hit_d F' b P ∧ M.MemberSubset P U

include Z in
theoremₛ ew_fixed_push_l
    (test : ∀ n, M.mem n ω → ∀ a, Co_inj0_d n ζ a → ∀ x y, Rd_entry_d x y π →
      Eg_hit_d F a x → ∃ P, Eg_hit_d F' a P ∧ M.MemberSubset P y) :
    ∃ s, Co_inj0_d ζ ζ s ∧ (∀ i, M.mem i ζ → Rd_entry_d i i s) ∧ Ew_push_d ω ζ ζ F F' π s := by
  obtain_dep ⟨s,fs,read⟩ := fn0_identity_l k ζ
  have inj : Co_inj0_d ζ ζ s := ⟨fs,fun x _ y _ _ _ a b =>
    ((read _ _).mp a).2.trans ((read _ _).mp b).2.symm⟩
  refine ⟨s,inj,fun _ h => (read _ _).mpr ⟨h,rfl⟩,?_⟩
  intro n a b T U nw ha ab tu hit
  have eq : a = b := by
    apply ha.1.ext_l Z.1 ab.1
    intro i ni
    obtain_dep ⟨x,xz,ix⟩ := ha.1.2.1 i ni
    exact ⟨x,ix,(ab.value_l ha.1 fs ix).mpr ((read x x).mpr ⟨xz,rfl⟩)⟩
  exact eq ▸ test n nw a ha T U tu hit

theoremₛ Es_family_d.shift_l (hw : M.IsOmega ω) (tu : M.TransitiveSet U) (wu : M.MemberSubset ω U)
    (g₀ : Ra_delta_map_d k U V g) (map : Ra_delta_map_d k V W π)
    (kd : Rd_entry_d κ d g) (dz : Rd_entry_d d ζ π) (seq : Fseq_space_d I ω ζ S)
    (fam : Es_family_d I π d ζ S F) :
    ∃ j G s, Ra_delta_map_d k U W j ∧ Rd_entry_d κ ζ j ∧ Es_family_d I j κ ζ S G ∧
      Co_inj0_d ζ ζ s ∧ (∀ i, M.mem i ζ → Rd_entry_d i i s) ∧ Ew_push_d ω ζ ζ G F g s := by
  obtain_dep ⟨j,G,im,kz,_,old,test⟩ := fam.factor_l Z g₀ map hw tu wu kd dz seq
  obtain_dep ⟨s,inj,fixed,push⟩ := ew_fixed_push_l Z fun n nw a ha x y xy h =>
    ⟨y,(test n nw a ha x y xy).mp h,fun _ e => e⟩
  exact ⟨j,G,s,im,kz,old,inj,fixed,push⟩

/-- 扩大作用源而仍取原输入上界。小元组逐点不变，故测试集包含于自身的像。 -/
theoremₛ Wd_crit_d.push_l (hw : M.IsOmega ω) (tx : M.TransitiveSet X)
    (emb : Ra_delta_map_d k X Y π) (crit : Wd_crit_d I X π d d')
    (meas : Em_source_d ω d ζ X F) :
    ∃ s, Co_inj0_d ζ ζ s ∧ (∀ i, M.mem i ζ → Rd_entry_d i i s) ∧ Ew_push_d ω ζ ζ F F π s := by
  apply ew_fixed_push_l Z
  intro n nw a ha T U tu hit
  obtain_dep ⟨V,av,tv⟩ := hit
  obtain_dep ⟨m,D,_,fn,sp,ultra⟩ := meas.measure a V av
  obtain rfl := ha.1.domain_eq_l Z.1 fn
  have nd := hw.subset_limitOrdinal k (crit.limit_l Z emb) n nw
  refine ⟨T,⟨V,av,tv⟩,fun t ht => ?_⟩
  have ft := (sp t).mp (ultra.base.bounds _ tv _ ht)
  have tt := crit.fixed_seq_l Z emb nd (tx _ (emb.inject.1.input_mem_of_pairMember tu) _ ht) ft
  transferₛ from ht via emb.delta using [tt,tu] reading Formula.satisfies_mem_iff

/-- 所有正测试都在低层，故载体变大时同一张测试表仍然适用。 -/
theoremₛ Ew_push_d.extend_l (l : M.Models KP) (low : Ew_push_d ω ζ ζ' F F' g s)
    (src : ∀ {a U P}, Rd_entry_d a U F → M.mem P U → M.mem P V)
    (res : M.IsRestrictionOf (kp_pair_l l) g π V) :
    Ew_push_d ω ζ ζ' F F' π s := by
  intro n a b T U nw ha ab tu hit
  obtain_dep ⟨Q,aq,tq⟩ := hit
  exact low nw ha ab ((res.2 T U).mpr ⟨src aq tq,tu⟩) ⟨Q,aq,tq⟩

end YesMetaZFC.SetTheory.LargeCardinal
