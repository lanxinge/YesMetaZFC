import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightProgram
import YesMetaZFC.SetTheory.Pmax.Iteration.AuxiliaryRankBudget
import YesMetaZFC.Model.SetTheory.Relations.NumericKeyBound
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightCollapse
import YesMetaZFC.SetTheory.Pmax.Iteration.RelationHistoryHeightImage
import YesMetaZFC.SetTheory.Pmax.Closure.NativeTruthImage
import YesMetaZFC.SetTheory.Pmax.Condition.HistoryTransitive

section _merged_0_RelationHistoryHeightFrame
/-! # 对固定语法和原参数选择实际小坍缩框架 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

noncomputable def il_height_depth_m : Nat := 23 + il_height_query_m.height_l

theorem il_height_depth_l : 23 + il_height_query_m.height_l ≤ il_height_depth_m :=
  Nat.le_refl il_height_depth_m

attribute [irreducible] il_height_depth_m

structure Il_height_frame_d {n : Nat} (d : Nat) (ω : M.Domain) (v : Fin n → M.Domain)
    (A ν μ θ X : M.Domain) : Prop where
  transitive : M.TransitiveSet A
  omega_mem : M.mem ω A
  params : ∀ i, M.mem (v i) A
  tower : Nr_pair_tower_d ω (d + 2) A
  budget : Il_archive_budget_d A ν μ θ
  target : M.IsUnionOfTwo X θ A

/-- 有限参数先取传递闭包，再加上查读所需的有限层有序对。
    三个秩界从该锚的实际秩图选出，坍缩只作用于最高秩指标与传递锚的并。 -/
theorem il_height_frame_l (Z : M.Models ZF) (d : Nat) {ω : M.Domain} (hw : M.IsOmega ω)
    {n : Nat} (v : Fin n → M.Domain) : ∃ A ν μ θ X, Il_height_frame_d d ω v A ν μ θ X := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l K
  obtain_dep ⟨F,_,hf⟩ := ZF.finite_params_l I Z hw (Fin.cases ω v)
  obtain_dep ⟨B,hB⟩ := ZF.tc_exists_l I Z F
  obtain_dep ⟨A,tr,inc,tower⟩ := nr_pair_tower_exists_l K (ZF.exists_powerSet Z) hB.1
    (hw.isOrdinal K).transitive (d + 2)
  have wp := inc ω (hB.1 F hB.2.1 ω ((hf ω).mpr ⟨0,rfl⟩))
  have vp i := inc (v i) (hB.1 F hB.2.1 (v i) ((hf (v i)).mpr ⟨i.succ,rfl⟩))
  obtain_dep ⟨ν,μ,θ,budget⟩ := il_archive_budget_exists_l K (ZF.separates_l Z) (fun a => by
    obtain_dep ⟨S,hS⟩ := ZF.tc_exists_l I Z a
    obtain_dep ⟨β,f,oβ,fn,_,read⟩ := ZF.rk_image_l I Z hS.1
    refine_pack ⟨S,β,f,hS.2.1,hS.1,oβ,fn0_of_function_l K fn,?_⟩
    intro x _ y _ i _ j _ xy xi yj
    exact ZF.rk_member_l I Z ((read x i).mp xi).2 ((read y j).mp yj).2 xy) hw A
  obtain_dep ⟨X,union⟩ := KP.exists_unionOfTwo K θ A
  exact_pack ⟨A,ν,μ,θ,X,tr,wp,vp,tower,budget,union⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_0_RelationHistoryHeightFrame

section _merged_1_RelationHistoryHeightBasis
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
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨w,nw⟩ := ZF.exists_omega W
  have wo : M.IsOmega w.val := image_omega_l (hEN := Z.1) a ai af W
    (fun _ => KP.mem_minimal_exists_d K) nw (fun t => KP.difference_exists_d K t w.val)
  have ew := Z.1.eq_of_same_members w.val ω (fun t => ⟨wo.2 ω hw.1 t,hw.2 _ wo.1 t⟩)
  obtain_dep ⟨A,ν,μ,θ,C,frame⟩ := il_height_frame_l W d nw v
  have inh : ∃ x, N.mem x C := ⟨w,(frame.target w).mpr (.inr frame.omega_mem)⟩
  obtain_dep ⟨B,T,G,N',ord,_,V,e,j,f,trN,ei,ran,ef,fix,ji,jf,jw,ff,sur,height⟩ :=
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
  obtain_dep ⟨V₀,V₁,V₂,ranks⟩ := il_archive_budget_image_l M₀ Z aw a ai af frame.budget
  have oθ := image_ordinal_l j ji jf W.1 (fun _ => KP.mem_minimal_exists_d K') frame.budget.2.2.2.2.2.1
  have trA := image_transitive_l j jf frame.transitive
  have tC : N.MemberSubset θ C := fun x hx => (frame.target x).mpr (.inl hx)
  have aC : N.MemberSubset A C := fun x hx => (frame.target x).mpr (.inr hx)
  obtain_dep ⟨Q,square⟩ := KP.kprod_exists_l K' (j w) (j w)
  obtain_dep ⟨I₀,J₀,h,iw,rank,_,_⟩ := wc_numeric_from_surj_l Z'.1 (ZF.separates_l Z') (J).total
    (jw.isOrdinal K') oθ.transitive (jsub tC) square (fn0_of_function_l K' ff) sur
  obtain_dep ⟨D',S,k,dw,ref,_,_⟩ := wc_numeric_from_surj_l Z'.1 (ZF.separates_l Z') (J).total
    (jw.isOrdinal K') trA (jsub aC) square (fn0_of_function_l K' ff) sur
  obtain_dep ⟨P,prod⟩ := KP.kprod_exists_l K' (j A) (j w)
  obtain_dep ⟨L,words⟩ := ZF.fseq_space_exists_l J Z' jw (j w)
  obtain_dep ⟨X,Y,grid⟩ := nr_grid_exists_l M₀ w
  obtain_dep ⟨_,bounds⟩ := grid.key_bound_l frame.tower
  have grid' := grid.image_l W.1 Z'.1 (KP.exists_pair M₀) (KP.exists_pair K') j ji jf
  have keys n (nd : n ≤ d) t p r (tw : E.mem t (j w)) (hp : E.mem p (j (X n))) (tag : KPair_d E r t p) :
      E.mem r (j A) := by
    obtain ⟨a,ha,rfl⟩ := (jf w t).mp tw
    obtain ⟨b,hb,rfl⟩ := (jf (X n) p).mp hp
    obtain_dep ⟨q,c⟩ := (kp_pair_l M₀).total a b
    exact (kpair_unique_l E Z'.1 (image_kpair_l j jf c) tag) ▸ jm.mpr ((bounds n nd).2.2 a b q ha (.inl hb) c)
  have base : Il_height_basis_d V d (j w) (j A) (j θ) D' S k I₀ J₀ h P L (j ∘ X) (j ∘ Y) :=
    ⟨jw,jm.mpr frame.omega_mem,dw,ref,iw,rank,prod,words,grid',fun n nd => jsub (bounds n nd).1,keys⟩
  refine_pack ⟨E,V,e,j w,j A,j θ,D',S,k,I₀,J₀,h,P,L,j ∘ X,j ∘ Y,j ∘ v,N',ν.val,μ.val,V₀,V₁,V₂,ei,ef,trN,ran,
    height,(fix w).trans ew,fun i => fix (v i),fun i => jm.mpr (frame.params i),base,?_⟩
  simpa only [fix] using ranks

end YesMetaZFC.SetTheory.Pmax
end _merged_1_RelationHistoryHeightBasis

section _merged_2_RelationHistoryHeightStage
/-! # 实际小坍缩中的共同秩控制固定阶段的所有末行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP (ZFC.models_zf_l CM)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))

attribute [local irreducible] il_height_query_m

/-- 固定原根与阶段长后选择一次实际小坍缩。在同一个地模型序数之下，
    一并界定外层所有原始历史在该阶段的全部真实序数初段。 -/
theorem il_height_stage_l {ω Ω z c X R κ J P α i D c₀ R₀ : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_row_d Z ω c X R κ J P) (iterable : Co_iterable_d Z ω Ω z c κ J)
    (tr : M.TransitiveSet D) (src : Smem_d I c₀ D R₀)
    (native : (smdl_structure_l I (R := R₀) src.1.2.1).Models ZFC) (small : M.CardinalLessOrEqual I D ω)
    (cD : M.mem c D) (αD : M.mem α D) (end' : M.SuccessorOf α i)
    (bound : ∀ j, M.mem j α → j = Ω ∨ M.mem j Ω) :
    ∃ δ, M.IsOrdinal δ ∧ M.mem δ D ∧
      ∀ T Q G H a Y S, Co_trans_history_d Z ω z c κ J α T Q G H → Rd_entry_d i a Q →
      Smem_d I a Y S → M.TransitiveSet Y →
      ∀ β, M.IsOrdinal β → M.MemberSubset β Y → M.mem β δ := by
  let N := smdl_structure_l I (R := R₀) src.1.2.1
  let W := ZFC.models_zf_l native
  let K₀ := ZF.modelsKP W
  let J₀ := kp_pair_l K₀
  let ι : N.Domain → M.Domain := Subtype.val
  have ii : Function.Injective ι := fun _ _ h => Subtype.ext h
  have fi := smem_full_l I src tr
  have wm : WellFounded N.mem := Subrelation.wf (fun {x y} h => (image_member_l ι ii fi (a := x) (b := y)).mpr h)
    (InvImage.wf ι wf)
  obtain ⟨w₀,hw₀⟩ := ZF.exists_omega W
  have wo : M.IsOmega w₀.val := image_omega_l (hEN := Z.1) ι ii fi W
    (fun _ => KP.mem_minimal_exists_d K) hw₀ (fun t => KP.difference_exists_d K t w₀.val)
  have ew₀ := Z.1.eq_of_same_members w₀.val ω (fun t => ⟨wo.2 ω hw.1 t,hw.2 _ wo.1 t⟩)
  obtain_dep ⟨z₀,empty,zω₀⟩ := hw₀.1.1
  have e0 : z₀.val = z := Z.1.eq_of_same_members _ _ fun x =>
    iff_of_false (fun h => ((fi z₀ x).mp h).elim fun t ht => empty t ht.1) (zero x)
  have zw : M.mem z ω := ew₀ ▸ e0 ▸ (image_member_l ι ii fi).mpr zω₀
  have XD := (root.model.1.1.mem_l M tr cD).1
  have κD := tr X XD κ root.kappa_mem
  have jD := tr X XD J root.ideal_mem
  have iD := tr α αD i end'.predecessor_mem
  obtain ⟨P₀,p₀⟩ := KP.kprod_exists_l K₀ w₀ w₀
  obtain ⟨L₀,l₀⟩ := KP.kprod_exists_l K₀ w₀ P₀
  obtain ⟨C₀,codes₀⟩ := scode_exists_l J₀ W hw₀
  have outer (A B C : N.Domain) (prod : N.IsCartesianProduct J₀ C A B) : M.IsCartesianProduct I C.val A.val B.val :=
    image_product_l (hEM := W.1) (hPM := KP.exists_pair K₀) (hEN := Z.1) (hPN := KP.exists_pair K) ι ii fi prod
  have p₁ : M.IsCartesianProduct I P₀.val ω ω := by simpa only [ew₀] using outer w₀ w₀ P₀ p₀
  have l₁ : M.IsCartesianProduct I L₀.val ω P₀.val := by simpa only [ew₀] using outer w₀ P₀ L₀ l₀
  have codes₁ : Scode_d I ω C₀.val := ew₀ ▸ cl_scode_image_l K₀ K ι ii fi wm hw₀ wo codes₀
  let v : Fin 8 → N.Domain := fun j => [L₀,C₀,⟨α,αD⟩,z₀,⟨κ,κD⟩,⟨J,jD⟩,⟨i,iD⟩,⟨c,cD⟩].get j
  obtain_dep ⟨E,V,e,w,A,θ,F,S,k,I₀,J₁,h,B,L,U,Y,s,D',ν,μ,V₀,V₁,V₂,ei,ef,_,range,height,ew,es,inside,base,
    lν,rν,aV,lνμ,lμ,rμ,lμθ,lθ,rθ,aW⟩ :=
    il_height_basis_l Z il_height_depth_m hw (ZFC.dc_l I CM hw) wf tr src native small v
  let Z' := ZFC.models_zf_l V
  let K' := ZF.modelsKP Z'
  let I' := kp_pair_l K'
  have em {a b : E.Domain} := image_member_l e ei ef (a := a) (b := b)
  have eL : e (s 0) = L₀.val := es 0
  have eC : e (s 1) = C₀.val := es 1
  have ea : e (s 2) = α := es 2
  have ez : e (s 3) = z := (es 3).trans e0
  have ek : e (s 4) = κ := es 4
  have eJ : e (s 5) = J := es 5
  have ej : e (s 6) = i := es 6
  have ec : e (s 7) = c := es 7
  have ow : M.IsOmega (e w) := ew.symm ▸ hw
  have zw' : E.mem (s 3) w := em.mp (ew.symm ▸ ez.symm ▸ zw)
  obtain_dep ⟨one,sone,onew⟩ := base.omega.1.2 (s 3) zw'
  have ne : s 3 ≠ one := fun eq => zero z (ez ▸ em.mpr (eq.symm ▸ sone.predecessor_mem))
  have ωA := base.anchor.transitive w base.omega_mem
  have prodE : E.IsCartesianProduct I' (U 1) w w := base.grid.square_l
  have prod : M.IsCartesianProduct I (e (U 1)) (e w) (e w) := image_product_l
    (hEM := Z'.1) (hPM := KP.exists_pair K') (hEN := Z.1) (hPN := KP.exists_pair K) e ei ef prodE
  have ep : e (U 1) = P₀.val := Z.1.eq_of_same_members _ _ (fun p =>
    ((show M.IsCartesianProduct I (e (U 1)) ω ω from ew ▸ prod) p).trans (p₁ p).symm)
  have ops : M.IsCartesianProduct I (e (s 0)) (e w) (e (U 1)) := by simpa only [eL,ew,ep] using l₁
  have codes : Scode_d I (e w) (e (s 1)) := by simpa only [eC,ew] using codes₁
  let want := il_height_slots_m w (s 0) (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) (s 7)
  have inA : ∀ q ∈ want, E.mem q.2 A := by
    simp only [want,il_height_slots_m,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
    exact_pack ⟨base.omega_mem,inside 0,inside 1,inside 2,inside 3,inside 4,inside 5,inside 6,inside 7⟩
  obtain_dep ⟨fixed,hit,fix⟩ := il_height_fixed_l base.anchor want inA
  obtain_dep ⟨b,t,W',distinct,tags,spec⟩ := il_height_forbidden_l Z' (A := A) (k := k) (I₀ := I₀) (J₀ := J₁)
    (S := S) (X := U) (z := s 3) (one := one) base.omega base.words fixed
  have root' : Smdl_d I (e (s 7)) X R := ec.symm ▸ root.model.1
  obtain_dep ⟨l,T,δ,q,code,address,ab,_⟩ := il_height_rank_l Z' Z e ei ef base.omega ow zw' onew ne
    (ZFC.dc_l I' V base.omega) base.words base.anchor_numbers base.anchor ωA base.rank_numbers base.rank
    base.product base.grid il_height_depth_l base.rows base.keys fixed b distinct tags spec hit root' root.kp prod ops codes
    (by simpa only [ea] using bound) (by simpa only [ew,ez,ec,ek,eJ] using iterable)
  have oδ := image_ord_l Z' Z e ei ef ab.ordinal
  exact_pack ⟨e δ,oδ,(height (e δ) oδ).mp ((range (e δ)).mpr ⟨δ,rfl⟩),fun T Q G H a Y S₁ hist last dst trY β oβ sub => by
    have ims {a b : E.Domain} (h : E.MemberSubset a b) : M.MemberSubset (e a) (e b) := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := (ef a x).mp hx
      exact em.mpr (h y hy)
    let fix' := fixed.map (il_fixed_image_m e ef)
    have efixed : ∀ q ∈ fix', ∃ a, (q.1,a) ∈ il_height_slots_m (e w) (e (s 0)) (e (s 1)) (e (s 2))
        (e (s 3)) (e (s 4)) (e (s 5)) (e (s 6)) (e (s 7)) ∧ Rd_entry_d q.2.val a (e k) := by
      intro q hq
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
      obtain_dep ⟨a,ha,pa⟩ := fix p hp
      have img : (p.1,e a) ∈ want.map (fun q => (q.1,e q.2)) := List.mem_map.mpr ⟨_,ha,rfl⟩
      exact ⟨e a,img,(image_entry_iff_l e ei ef (KP.exists_pair K') Z.1 ..).mp pa⟩
    obtain_dep ⟨n,nj⟩ := small
    have count {F : M.Domain} (sub : M.MemberSubset F D) : M.CardinalLessOrEqual I F (e w) := by
      obtain_dep ⟨m,inc⟩ := ZF.exists_inclusionInjection Z I sub
      exact ew.symm ▸ ZF.exists_compositionInjection Z I inc nj
    have len : M.SuccessorOf (e (s 2)) (e (s 6)) := by simpa only [ea,ej] using end'
    have eωV := v_transitive_l I rν (e A) aV (e w) (em.mpr base.omega_mem)
    have param j := v_transitive_l I rν (e A) aV (e (s j)) (em.mpr (inside j))
    have diag : It_diagram_d I (e w) (e (s 2)) T Q G := by simpa only [ew,ea] using hist.diagram
    have initial : Rd_entry_d (e (s 3)) (e (s 7)) Q := by simpa only [ez,ec] using hist.first
    obtain_dep ⟨A',D₁,R₁,F₁,H₁,O,f,η,data,iso,cp,slot,num,values⟩ := il_height_archived_l CM ow diag
      (by simpa only [ea] using hist.linear) ((diag.model_domain _).mpr ⟨_,initial⟩)
      (by simpa only [ez] using zero) initial root' (by simpa only [ek] using root.kappa_mem)
      (by simpa only [eJ] using root.ideal_mem) root.kp (by simpa only [ew] using root.theory)
      (by simpa only [ew,ek] using root.uniform) (by simpa only [ew,ea,ez,ek,eJ] using hist.steps)
      (by simpa only [ea] using hist.limits) (ea.symm ▸ count (tr.memberSubset αD)) (count (tr.memberSubset XD))
      prod ops codes len (by simpa only [ej] using last) dst trY oβ sub lν rν eωV (param 0) (param 1) (param 2)
      (param 7) lνμ lμ rμ lμθ lθ rθ aW (ims base.anchor_numbers) (il_height_iso_image_l Z' Z e ei ef base.anchor)
      (il_height_iso_image_l Z' Z e ei ef base.rank) (ims (base.rows 1 (Nat.le_trans (by omega) il_height_depth_l)))
      (em.mpr base.omega_mem) fix' efixed
    exact il_height_outer_archive_l Z' Z e ei ef base.omega ow wf zw' onew ne base.words base.anchor_numbers
      base.anchor ωA base.rank_numbers base.rank base.product base.grid il_height_depth_l base.rows base.keys
      fixed b distinct tags spec code address ab data iso cp slot oβ num values⟩

end YesMetaZFC.SetTheory.Pmax
end _merged_2_RelationHistoryHeightStage
