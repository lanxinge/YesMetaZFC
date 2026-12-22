import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableReflection

/-! # 可数多个导出测试的公共赋值

同一批支撑先编号，再只反射编号表和源内测试集表。反射后同一编号
始终读到同一个值。复合回原坐标即得完整赋值，允许重叠及重复坐标。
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

theoremₛ ew_assignment_l (seq : Fseq_space_d I ω ζ S) (fa : Fn0_d ω S A)
    (fb : Fn0_d ω V B)
    (hit : ∀ i a E, Rd_entry_d i a A → Rd_entry_d i E B → Eg_test_d σ a E) :
    ∃ e, Fn0_d ζ d e ∧ ∀ i a E n t, Rd_entry_d i a A → Rd_entry_d i E B →
      Cp0_d n ζ d a e t → Fn0_d n ζ a → M.mem t E := by
  have map := emb.bounded_l k tn tw
  obtain_dep ⟨x,xd⟩ := ne
  obtain_dep ⟨y,_,xy⟩ := map.inject.1.2.2 x (tn _ (map.inject.1.input_mem_of_pairMember dz) x xd)
  have yz : M.mem y ζ := by
    transferₛ from xd via map.delta using [xy,dz] reading Formula.satisfies_mem_iff
  obtain_dep ⟨C,sub,size,cover⟩ := ew_used_l Z hw seq fa
  obtain_dep ⟨h,f,fh,ff,back⟩ := ew_number_l Z hw ⟨y,yz⟩ sub size
  obtain_dep ⟨T,space⟩ := ZF.fseq_space_exists_l I Z hw ω
  obtain_dep ⟨Q,fq,read⟩ := ew_positions_l Z seq fa space cover fh back
  have bn := closed B (fb.retarget_l (by
    intro i E ie
    obtain_dep ⟨a,_,ia⟩ := fa.2.1 i (fb.bound_l ie).1
    obtain_dep ⟨_,eu,_⟩ := hit i a E ia ie
    exact map.inject.1.input_mem_of_pairMember eu))
  have qn := closed Q (fq.retarget_l (by
    intro i q iq
    obtain_dep ⟨n,nw,fn⟩ := (space q).mp (fq.bound_l iq).2
    exact rd_finite_seq_mem_l Z hw cl wn nw (fn.mono_target_l I (tn _ wn))))
  obtain_dep ⟨g,_,fg,found⟩ := ew_reflect_l Z hw tn tw cl wn emb dz bn qn fb fq (lines f ff) ff (by
    intro i E q ie iq
    obtain_dep ⟨a,_,ia⟩ := fa.2.1 i (fb.bound_l ie).1
    obtain_dep ⟨E',ee,ae⟩ := hit i a E ia ie
    obtain_dep ⟨n,nw,aq,qa⟩ := read i a q ia iq
    exact ⟨n,E',nw,aq.1,ee,a,ae,qa⟩)
  obtain_dep ⟨e,he⟩ := cp0_exists_l k fh fg
  refine ⟨e,he.1,?_⟩
  intro i a E n t ia ie at' an
  obtain_dep ⟨q,_,iq⟩ := fq.2.1 i (fa.bound_l ia).1
  obtain_dep ⟨l,ql,u,ue,qu⟩ := found i E q ie iq
  exact cp0_unique_l Z.1 an he.1 (read.evaluate_l Z fh fg he ia iq an ql qu) at' ▸ ue

end YesMetaZFC.SetTheory.LargeCardinal
