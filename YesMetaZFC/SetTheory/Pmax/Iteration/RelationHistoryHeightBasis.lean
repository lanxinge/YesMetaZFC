import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightCollapse
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightFrame

/-! # §12.1 实际小坍缩中的两份数字副本和共用检查参数 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

structure Il_height_basis_d {E : Structure.{u}} (V : E.Models ZFC) (d : Nat)
    (ω A θ D S k I₀ J₀ h P L : E.Domain) (X Y : Nat → E.Domain) : Prop where
  omega : E.IsOmega ω
  omega_mem : E.mem ω A
  anchor_numbers : E.MemberSubset D ω
  anchor : Wc_iso_d D S A k
  rank_numbers : E.MemberSubset I₀ ω
  rank : Wc_iso_d I₀ J₀ θ h
  product : E.IsCartesianProduct (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) P A ω
  words : Fseq_space_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω L
  grid : Nr_grid_d ω X Y
  rows : ∀ n, n ≤ d → E.MemberSubset (X n) A
  keys : ∀ n, n ≤ d → ∀ t p r, E.mem t ω → E.mem p (X n) → KPair_d E r t p → E.mem r A

variable (Z : M.Models ZF)
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 在背景中实现实际小扩张。所选秩均为地模型序数，整个外层历史档案使用其真实累积秩层。
    两份数字副本从同一个泛型满射取最小原像；检查域仍由原有限框架给出。 -/
theorem il_height_basis_l (d : Nat) {ω D c R : M.Domain}
    (hw : M.IsOmega ω) (dc : Dc_d I ω) (wf : WellFounded M.mem)
    (tr : M.TransitiveSet D) (src : Smem_d I c D R)
    (native : (smdl_structure_l I (R := R) src.1.2.1).Models ZFC)
    (small : M.CardinalLessOrEqual I D ω)
    {n : Nat} (v : Fin n → (smdl_structure_l I (R := R) src.1.2.1).Domain) :
    ∃ (E : Structure.{u}) (V : E.Models ZFC) (e : E.Domain → M.Domain)
      (w A θ D' S k I₀ J₀ h P L : E.Domain) (X Y : Nat → E.Domain)
      (s : Fin n → E.Domain) (N ν μ V₀ V₁ V₂ : M.Domain),
      Function.Injective e ∧ (∀ x y, M.mem y (e x) ↔ ∃ t, E.mem t x ∧ e t = y) ∧
      M.TransitiveSet N ∧ (∀ y, M.mem y N ↔ ∃ x, e x = y) ∧
      (∀ y, M.IsOrdinal y → (M.mem y N ↔ M.mem y D)) ∧
      e w = ω ∧ (∀ i, e (s i) = (v i).val) ∧ (∀ i, E.mem (s i) A) ∧
      Il_height_basis_d V d w A θ D' S k I₀ J₀ h P L X Y ∧
      M.IsLimitOrdinal ν ∧ V_d I ν V₀ ∧ M.mem (e A) V₀ ∧
      M.mem ν μ ∧ M.IsLimitOrdinal μ ∧ V_d I μ V₁ ∧
      M.mem μ (e θ) ∧ M.IsLimitOrdinal (e θ) ∧ V_d I (e θ) V₂ ∧ M.MemberSubset (e A) V₂ := by
  let N := smdl_structure_l I (R := R) src.1.2.1
  let W := ZFC.models_zf_l native
  let M₀ := ZF.modelsKP W
  let a : N.Domain → M.Domain := Subtype.val
  have ai : Function.Injective a := fun _ _ h => Subtype.ext h
  have af := smem_full_l I src tr
  have aw : WellFounded N.mem := Subrelation.wf (fun {x y} h => (image_member_l a ai af (a := x) (b := y)).mpr h)
    (InvImage.wf a wf)
  obtain ⟨w,nw⟩ := ZF.exists_omega W
  have wo : M.IsOmega w.val := image_omega_l (hEN := Z.1) a ai af W
    (fun _ => KP.mem_minimal_exists_d K) nw (fun t => KP.difference_exists_d K t w.val)
  have ew := Z.1.eq_of_same_members w.val ω (fun t => ⟨wo.2 ω hw.1 t,hw.2 _ wo.1 t⟩)
  obtain ⟨A,ν,μ,θ,C,frame⟩ := il_height_frame_l W d nw v
  have inh : ∃ x, N.mem x C := ⟨w,(frame.target w).mpr (.inr frame.omega_mem)⟩
  obtain ⟨B,T,G,N',ord,_,V,e,j,f,trN,ei,ran,ef,fix,ji,jf,jw,ff,sur,height⟩ :=
    il_height_collapse_l Z hw dc tr src native small w C nw inh
  let E := extension_l N W B T B (fun p => M.mem p.val G)
  let Z' := ZFC.models_zf_l V
  let K' := ZF.modelsKP Z'
  let J := kp_pair_l K'
  have jm {x y : N.Domain} := image_member_l j ji jf (a := x) (b := y)
  have jsub {x y : N.Domain} (sub : N.MemberSubset x y) : E.MemberSubset (j x) (j y) := by
    intro t ht
    obtain ⟨b,hb,rfl⟩ := (jf x t).mp ht
    exact jm.mpr (sub b hb)
  obtain ⟨V₀,V₁,V₂,ranks⟩ := il_archive_budget_image_l M₀ Z aw a ai af frame.budget
  have oθ := image_ordinal_l j ji jf W.1 (fun _ => KP.mem_minimal_exists_d K') frame.budget.2.2.2.2.2.1
  have trA := image_transitive_l j jf frame.transitive
  have tC : N.MemberSubset θ C := fun x hx => (frame.target x).mpr (.inl hx)
  have aC : N.MemberSubset A C := fun x hx => (frame.target x).mpr (.inr hx)
  obtain ⟨Q,square⟩ := KP.kprod_exists_l K' (j w) (j w)
  obtain ⟨I₀,J₀,h,iw,rank,_,_⟩ := wc_numeric_from_surj_l Z'.1 (ZF.separates_l Z') (J).total
    (jw.isOrdinal K') oθ.transitive (jsub tC) square (fn0_of_function_l K' ff) sur
  obtain ⟨D',S,k,dw,ref,_,_⟩ := wc_numeric_from_surj_l Z'.1 (ZF.separates_l Z') (J).total
    (jw.isOrdinal K') trA (jsub aC) square (fn0_of_function_l K' ff) sur
  obtain ⟨P,prod⟩ := KP.kprod_exists_l K' (j A) (j w)
  obtain ⟨L,words⟩ := ZF.fseq_space_exists_l J Z' jw (j w)
  obtain ⟨X,Y,grid⟩ := nr_grid_exists_l M₀ w
  obtain ⟨_,bounds⟩ := grid.key_bound_l frame.tower
  have grid' := grid.image_l W.1 Z'.1 (KP.exists_pair M₀) (KP.exists_pair K') j ji jf
  have keys n (nd : n ≤ d) t p r (tw : E.mem t (j w)) (hp : E.mem p (j (X n))) (tag : KPair_d E r t p) :
      E.mem r (j A) := by
    obtain ⟨a,ha,rfl⟩ := (jf w t).mp tw
    obtain ⟨b,hb,rfl⟩ := (jf (X n) p).mp hp
    obtain ⟨q,c⟩ := (kp_pair_l M₀).total a b
    exact (kpair_unique_l E Z'.1 (image_kpair_l j jf c) tag) ▸ jm.mpr ((bounds n nd).2.2 a b q ha (.inl hb) c)
  have base : Il_height_basis_d V d (j w) (j A) (j θ) D' S k I₀ J₀ h P L (j ∘ X) (j ∘ Y) :=
    ⟨jw,jm.mpr frame.omega_mem,dw,ref,iw,rank,prod,words,grid',fun n nd => jsub (bounds n nd).1,keys⟩
  refine ⟨E,V,e,j w,j A,j θ,D',S,k,I₀,J₀,h,P,L,j ∘ X,j ∘ Y,j ∘ v,N',ν.val,μ.val,V₀,V₁,V₂,ei,ef,trN,ran,
    height,(fix w).trans ew,fun i => fix (v i),fun i => jm.mpr (frame.params i),base,?_⟩
  simpa only [fix] using ranks

end YesMetaZFC.SetTheory.Pmax
