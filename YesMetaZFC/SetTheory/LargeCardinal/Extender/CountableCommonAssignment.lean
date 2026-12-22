import YesMetaZFC.SetTheory.LargeCardinal.Extender.CountableEquations

/-! # 两列支撑上的共同赋值

把大集测试与共同值的支撑合并编号。一次反射后，按同一张编号图
把位置赋值延拓到全部坐标，因而重叠的支撑不需要再做相容性选择。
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
    (dz : Rd_entry_d d ζ σ) (tv : M.TransitiveSet V) (vv : Rd_entry_d V V' σ)
include hw reg wc hh tn cl wn closed emb dz tv vv
variable (tu : M.TransitiveSet U) (size : M.CardinalLessOrEqual I U ω)
    (yy : Rd_entry_d Y Y' σ) (pp : Rd_entry_d P P' σ) (up : Spred_emb_d I ω U D Y' P' j)
include tu size yy pp up

theoremₛ ew_pair_assignment_l (ne : ∃ x, M.mem x d)
    (seq : Fseq_space_d I ω ζ S) (fa : Fn0_d ω S A) (fa' : Fn0_d ω S A')
    (fb : Fn0_d ω V B) (ff : Fn0_d ω V F) (fl : Fn0_d ω U L)
    (hit : ∀ i a E, Rd_entry_d i a A → Rd_entry_d i E B → Eg_test_d σ a E)
    (same : ∀ i a f x, Rd_entry_d i a A' → Rd_entry_d i f F → Rd_entry_d i x L →
      ∃ y, Ee_value_d σ a f y ∧ Rd_entry_d x y j) :
    ∃ j' e, Spred_emb_d I ω U D Y P j' ∧ Fn0_d ζ d e ∧
      (∀ i a E n t, Rd_entry_d i a A → Rd_entry_d i E B →
        Cp0_d n ζ d a e t → Fn0_d n ζ a → M.mem t E) ∧
      ∀ i a f x n, Rd_entry_d i a A' → Rd_entry_d i f F → Rd_entry_d i x L →
        Fn0_d n ζ a → ∃ t y, Cp0_d n ζ d a e t ∧ Rd_entry_d t y f ∧ Rd_entry_d x y j' := by
  have map := emb.bounded_l k tn (ZF.h_transitive_l I Z hh)
  obtain_dep ⟨x,xd⟩ := ne
  obtain_dep ⟨y,_,xy⟩ := map.inject.1.2.2 x (tn _ (map.inject.1.input_mem_of_pairMember dz) _ xd)
  have yz : M.mem y ζ := by
    transferₛ from xd via map.delta using [xy,dz] reading Formula.satisfies_mem_iff
  obtain_dep ⟨E,ez,ew,used⟩ := ew_used_l Z hw seq fa
  obtain_dep ⟨E',ez',ew',used'⟩ := ew_used_l Z hw seq fa'
  obtainₛ R,join := ⟪E ∪ E'⟫
  have rz : M.MemberSubset R ζ := fun x h => ((join x).mp h).elim (ez x) (ez' x)
  obtain_dep ⟨h,g,fh,fg,back⟩ := ew_number_l Z hw ⟨y,yz⟩ rz (ZF.countable_union_two_l I Z hw ew ew' join)
  obtain_dep ⟨T,space⟩ := ZF.fseq_space_exists_l I Z hw ω
  obtain_dep ⟨Q,fq,pos⟩ := ew_positions_l Z seq fa space (fun i a u x ia ux =>
    (join x).mpr (.inl (used i a u x ia ux))) fh back
  obtain_dep ⟨Q',fq',pos'⟩ := ew_positions_l Z seq fa' space (fun i a u x ia ux =>
    (join x).mpr (.inr (used' i a u x ia ux))) fh back
  obtain_dep ⟨j',v,low,⟨fv,tests⟩,equal⟩ := ew_pair_reflect_l C hw reg wc hh tn cl wn closed emb
    dz tv vv tu size yy pp up space fq fq' fl fb ff fg (by
      intro i E q ie iq
      obtain_dep ⟨a,_,ia⟩ := fa.2.1 i (fb.bound_l ie).1
      obtain_dep ⟨E',ee,ae⟩ := hit i a E ia ie
      obtain_dep ⟨n,nw,aq,qa⟩ := pos i a q ia iq
      exact ⟨n,E',nw,aq.1,ee,a,ae,qa⟩) (by
      intro i f q x ifi iq ix
      obtain_dep ⟨a,_,ia⟩ := fa'.2.1 i (ff.bound_l ifi).1
      obtain_dep ⟨y,ay,xy⟩ := same i a f x ia ifi ix
      obtain_dep ⟨n,nw,aq,qa⟩ := pos' i a q ia iq
      exact ⟨n,a,y,nw,aq.1,qa,ay,xy⟩)
  obtain_dep ⟨e,he⟩ := cp0_exists_l k fh fv
  refine ⟨j',e,low,he.1,?_,?_⟩
  · intro i a E n t ia ie at' an
    obtain_dep ⟨B,_,q,_,ib,iq,m,_,qm,u,ub,qu⟩ := tests i (fa.bound_l ia).1
    obtain rfl := (fn0_function_l k fb).1.2 _ _ _ ib ie
    exact cp0_unique_l Z.1 an he.1 (pos.evaluate_l Z fh fv he ia iq an qm qu) at' ▸ ub
  · intro i a f x n ia ifi ix an
    obtain_dep ⟨r,_,q,_,z,_,ir,iq,iz,m,_,qm,t,_,y,_,qt,ty,zy⟩ := equal i (fa'.bound_l ia).1
    obtain rfl := (fn0_function_l k ff).1.2 _ _ _ ir ifi
    obtain rfl := (fn0_function_l k fl).1.2 _ _ _ iz ix
    exact ⟨t,y,pos'.evaluate_l Z fh fv he ia iq an qm qt,ty,zy⟩

end YesMetaZFC.SetTheory.LargeCardinal
