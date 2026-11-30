import YesMetaZFC.SetTheory.Stationary.CountableTower
import YesMetaZFC.SetTheory.Stationary.FullSeedGeneric
import YesMetaZFC.SetTheory.Stationary.FullSeedCollapse
import YesMetaZFC.SetTheory.Notation

/-! # 独立可数塔的支撑、像种子与传递副本 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

private set_predicate Ct_nat_step_d / ct_nat_step_m (ω o s y) in M :=
  ⟪(∃ n ∈ ω, rd_entry0_sat_l(o, n, s) ∧ KP.succ0_sat_l(y, n)) ∨
    (¬ (∃ n ∈ ω, rd_entry0_sat_l(o, n, s))) ∧ Formula.satisfies_extensionalEq_iff_eq(y, o)⟫

/-- 在含 ω 的支撑上要求点包含整个内部 ω，仍是原点集的平稳部分。 -/
theorem ct_omega_fine_l (z : M.Models ZF) {ω X S A : M.Domain} (hw : M.IsOmega ω)
    (stat : Fs_stationary_d (kp_pair_l (ZF.modelsKP z)) ω X S A) (wX : M.MemberSubset ω X) :
    ∃ T, Fs_stationary_d (kp_pair_l (ZF.modelsKP z)) ω X S T ∧
      ∀ a, M.mem a T ↔ M.mem a A ∧ M.MemberSubset ω a := by
  classical
  let K := ZF.modelsKP z
  let I := kp_pair_l K
  obtain ⟨o,empty,ow⟩ := hw.1.1
  obtain ⟨i,oi,iw⟩ := hw.1.2 o ow
  let ρ : Env M 2 := ⟨fun i => [ω,o].get i,fun _ => ω⟩
  let φ : BinarySchema 2 := { code := closedₛ ct_nat_step_m (.bound 2) (.bound 3) (.bound 1) .newest }
  have read s y : φ.denote ρ s y ↔
      (∃ n, M.mem n ω ∧ Rd_entry_d o n s ∧ M.SuccessorOf y n) ∨
      (¬ ∃ n, M.mem n ω ∧ Rd_entry_d o n s) ∧ y = o := by
    simp only [φ,ct_nat_step_m,schema_eval,Formula.satisfies_existsMem_iff,
      Formula.satisfies_disj_iff,Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq z.1,
      Formula.satisfies_conj_iff,KP.succ0_sat_l z.1,rd_entry0_sat_l z.1,Definitional.Term.eval_weaken]
    rfl
  obtain ⟨D,fn,step⟩ := ZF.exists_setFunctionFromTo_of_denote z I φ ρ (source := S) (target := X) (by
    intro s _
    by_cases h : ∃ n, M.mem n ω ∧ Rd_entry_d o n s
    · obtain ⟨n,hn,edge⟩ := h
      obtain ⟨y,ny,_⟩ := hw.1.2 n hn
      exact ⟨y,(read s y).mpr (Or.inl ⟨n,hn,edge,ny⟩)⟩
    · exact ⟨o,(read s o).mpr (Or.inr ⟨h,rfl⟩)⟩) (by
      intro s hs y y' h h'
      rcases (read s y).mp h with ⟨n,hn,edge,ny⟩ | ⟨no,rfl⟩ <;>
        rcases (read s y').mp h' with ⟨n',hn',edge',ny'⟩ | ⟨no',rfl⟩
      · obtain ⟨m,_,fs⟩ := (stat.1 s).mp hs
        obtain rfl := fs.1.2 o n n' edge edge'
        exact z.1.eq_of_same_members y y' (fun x => (ny x).trans (ny' x).symm)
      · exact (no' ⟨n,hn,edge⟩).elim
      · exact (no ⟨n',hn',edge'⟩).elim
      · rfl) (by
        intro s y _ hy
        rcases (read s y).mp hy with ⟨n,hn,_,ny⟩ | ⟨_,eq⟩
        · obtain ⟨v,nv,hw⟩ := hw.1.2 n hn
          have eq := z.1.eq_of_same_members y v (fun x => (ny x).trans (nv x).symm)
          exact eq.symm ▸ wX v hw
        · exact eq.symm ▸ wX o ow)
  have all {a} (sub : M.MemberSubset a X) (closed : Fs_closed_d I ω D a) : M.MemberSubset ω a := by
    have f0 (Y : M.Domain) : M.IsSetFunctionFromTo I o o Y :=
      ⟨(Structure.IsSequenceOfLength.empty I empty).2.1,
        (Structure.IsSequenceOfLength.empty I empty).2.2,fun n hn => (empty n hn).elim⟩
    have has0 := closed o o o ow (f0 a) ((step o o).mpr ⟨(stat.1 o).mpr ⟨o,ow,f0 X⟩,
      (read o o).mpr (Or.inr ⟨fun ⟨_,_,_,_,h⟩ => empty _ h,rfl⟩)⟩)
    obtain ⟨W,cut⟩ := KP.intersection_exists_d K ω a
    refine fun n hn => ((cut n).mp (hw.2 W ⟨⟨o,empty,(cut o).mpr ⟨ow,has0⟩⟩,?_⟩ n hn)).2
    intro n hn
    have nw := ((cut n).mp hn).1
    have na := ((cut n).mp hn).2
    obtain ⟨p,np,pw⟩ := hw.1.2 n nw
    obtain ⟨s,fs,edge⟩ := ZF.exists_constantFunction z I (source := i) na
    have fx : M.IsSetFunctionFromTo I s i X := ⟨fs.1,fs.2.1,
      fun k hk => (fs.2.2 k hk).imp fun v hv => ⟨sub v hv.1,hv.2⟩⟩
    have os : Rd_entry_d o n s := (edge o n).mpr ⟨(oi o).mpr (Or.inr fun _ => Iff.rfl),rfl⟩
    have ps := (step s p).mpr ⟨(stat.1 s).mpr ⟨i,iw,fx⟩,(read s p).mpr (Or.inl ⟨n,nw,os,np⟩)⟩
    exact ⟨p,np,(cut p).mpr ⟨pw,closed i s p iw fs ps⟩⟩
  let ψ : UnarySchema 1 := { code := closedₛ Formula.subset (.bound 1) .newest }
  obtain ⟨T,sep⟩ := ZF.separation_exists_d z ψ ⟨fun _ => ω,fun _ => X⟩ A
  have law a : M.mem a T ↔ M.mem a A ∧ M.MemberSubset ω a :=
    (sep a).trans (and_congr_right fun _ => readₛ Formula.satisfies_subset_iff ..)
  have joint F (hF : M.IsSetFunctionFromTo I F S X) : ∃ a, M.mem a T ∧ Fs_closed_d I ω F a := by
    obtain ⟨a,ha,cF,cD⟩ := fs_joint_closed_l I z hw stat hF fn
    exact ⟨a,(law a).mpr ⟨ha,all (stat.2.1 a ha) cD⟩,cF⟩
  exact ⟨T,⟨stat.1,fun a ha => stat.2.1 a ((law a).mp ha).1,
    (joint D fn).imp (fun _ h => h.1),joint⟩,law⟩

variable (hZFC : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l hZFC
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))

theorem ct_support_refine_l {ω δ V X a : M.Domain} (hω : M.IsOmega ω)
    (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V) (hx : M.mem X V) (ha : Ct_cond_d I ω V a) :
    ∃ b Y, Ct_cond_d I ω V b ∧ Ft_le_d (M := M) b a ∧ M.IsUnionOf Y b ∧ M.MemberSubset X Y := by
  obtain ⟨⟨haV,S,T,union,stationary⟩,small⟩ := ha
  have hs := ft_support_mem_l I Z rank haV union
  obtain ⟨W,hW,sw,xw⟩ := v_joint_bound_l I rank hs hx
  obtain ⟨Y,join⟩ := KP.exists_unionOfTwo (ZF.modelsKP Z) S X
  have hy := v_subset_mem_l I rank hW (fun x hx => ((join x).mp hx).elim (sw x) (xw x))
  have sy : M.MemberSubset S Y := fun x hx => (join x).mpr (Or.inl hx)
  have xy : M.MemberSubset X Y := fun x hx => (join x).mpr (Or.inr hx)
  obtain ⟨T',Q,b,count,lift,stat⟩ := cs_lift_exists_l I hZFC hω ⟨stationary,small⟩ sy
  obtain ⟨B,power⟩ := ZF.exists_powerSet Z Y
  have hb := v_subset_mem_l I rank (v_power_mem_l I rank limit hy power)
    (fun z hz => (power z).mpr ((count z).mp ((lift z).mp hz).1).1)
  have uy := stat.1.union_l I Z hω
  exact ⟨b,Y,⟨⟨hb,Y,T',uy,stat.1⟩,stat.2⟩,
    ⟨Y,S,uy,union,sy,fun z hz => ((lift z).mp hz).2⟩,uy,xy⟩

/-- 低塔泛型命中实际支撑覆盖稠密集。 -/
theorem ct_generic_support_l {ω δ V Q S X : M.Domain} {G : M.Domain → Prop}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I ω V Q)
    (order : ∀ a b, Entry_d M a b S ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M Q S Q G) (hx : M.mem X V) :
    ∃ b Y, G b ∧ M.IsUnionOf Y b ∧ M.MemberSubset X Y := by
  obtain ⟨D,read⟩ := ft_support_set_l Z Q X
  obtain ⟨a,ga⟩ := generic.inhabited
  obtain ⟨b,gb,hb⟩ := generic.meets a ga D (by
    intro c hc
    obtain ⟨b,Y,cond,bc,uy,xy⟩ := ct_support_refine_l hZFC hω limit rank hx ((carrier c).mp hc.1)
    have h := (carrier b).mpr cond
    exact ⟨b,⟨h,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ h),
      (order b c).mpr ⟨h,hc.1,bc⟩⟩,(read b).mpr ⟨h,Y,uy,xy⟩⟩)
  obtain ⟨_,Y,uy,xy⟩ := (read b).mp hb
  exact ⟨b,Y,gb,uy,xy⟩

/-- 独立可数塔的原始商中，实际种子逐个包含且只包含旧支撑点的常值像。
    它对该支撑上的所有条件精确判别原泛型，不借用上方全塔。 -/
theorem ct_generic_seed_l {ω δ V Q S X : M.Domain} {G : M.Domain → Prop}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I ω V Q)
    (order : ∀ a b, Entry_d M a b S ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M Q S Q G) (hx : M.mem X V) :
    let N := ft_structure_l Z order generic
    let ZN := ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ct_carrier_d.refines_l I carrier) order generic)
    ∃ (s : Ft_rep_m I G) (u : N.Domain), Ft_seed_d I X s ∧ Ft_image_d Z order generic ω u ∧
      N.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZN)) (ft_class_l Z order generic s) u ∧
      (∀ q, ft_member_d Z order generic q (ft_class_l Z order generic s) ↔
        ∃ x, M.mem x X ∧ Ft_image_d Z order generic x q) ∧
      ∀ a, M.mem a Q → M.IsUnionOf X a → ∀ p, Ft_image_d Z order generic a p →
        (ft_member_d Z order generic (ft_class_l Z order generic s) p ↔ G a) := by
  obtain ⟨b,Y,gb,uy,xy⟩ := ct_generic_support_l hZFC hω limit rank carrier order generic hx
  obtain ⟨s,sb,_,seed⟩ := ft_seed_rep_l I Z gb uy xy
  obtain ⟨t,tb,constant⟩ := ft_const_on_rep_l Z gb uy ω
  have bs : Ft_le_d b s.condition := sb.symm ▸ ft_le_refl_l uy
  have bt : Ft_le_d b t.condition := tb.symm ▸ ft_le_refl_l uy
  let N := ft_structure_l Z order generic
  let ZN := ZFC.models_zf_l (ft_models_zfc_l hZFC hω rank (Ct_carrier_d.refines_l I carrier) order generic)
  let r : Fin 2 → Ft_rep_m I G := Fin.cases s (Fin.cases t Fin.elim0)
  let ρ : Env N 2 := ⟨fun i => ft_class_l Z order generic (r i),fun _ => ft_class_l Z order generic t⟩
  let φ := Formula.cardinalLessOrEqual kpair_convention_l (.bound (0 : Fin 2)) (.bound 1)
  have hc : φ.FreeClosed := by simp -implicitDefEqProofs [φ]
  have holds : Ft_holds_d Z (source_core_l φ) r ω := by
    refine ⟨b,gb,Fin.cases bs (Fin.cases bt (fun i => Fin.elim0 i)),fun z hz => ?_⟩
    obtain ⟨x,ev⟩ := s.eval_total_l I Z.1 bs hz
    have cap := (seed.eval_l I Z.1 bs hz x).mp ev
    obtain ⟨f,inj⟩ := ((carrier b).mp (generic.proper b gb).1).2 z hz
    obtain ⟨g,sub⟩ := ZF.exists_inclusionInjection Z I (fun a ha => ((cap a).mp ha).1)
    let v : Fin 2 → M.Domain := Fin.cases x (Fin.cases ω Fin.elim0)
    refine ⟨v,Fin.cases ev (Fin.cases (constant.eval_l Z bt hz) (fun i => Fin.elim0 i)),?_⟩
    apply (source_core_sat_l φ _).mpr
    exact (Formula.satisfies_cardinalLessOrEqual_iff I Z.1 _ _ _).mpr (ZF.exists_compositionInjection Z I sub inj)
  have formula := (ft_los_l hZFC hω rank (Ct_carrier_d.refines_l I carrier) order generic (source_core_l φ)
    (source_core_closed_l φ hc) r ρ (fun _ => rfl) ω).mpr holds
  have small := (Formula.satisfies_cardinalLessOrEqual_iff (kp_pair_l (ZF.modelsKP ZN)) ZN.1 ρ _ _).mp
    ((source_core_sat_l φ ρ).mp formula)
  exact ⟨s,ft_class_l Z order generic t,seed,⟨t,constant,rfl⟩,small,
    ft_seed_refine_exact_l hZFC hω rank order generic (Ct_carrier_d.refines_l I carrier) seed,
    fun a ha union p image => ft_seed_generic_l Z order generic ha union seed image⟩

/-- 独立可数塔已经能在原始商内部坍塌地面的传递小集合，
    同一个像种子保留条件的接受判据。 -/
theorem ct_generic_copy_l {ω δ V Q S X : M.Domain} {G : M.Domain → Prop}
    (hω : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I ω V Q)
    (order : ∀ a b, Entry_d M a b S ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M Q S Q G) (hx : M.mem X V) (transitive : M.TransitiveSet X) :
    let N := ft_structure_l Z order generic
    ∃ s B F : N.Domain, N.TransitiveSet B ∧ Mc_iso_d s B F ∧
      (∀ x, M.mem x X → ∃ q, N.mem q B ∧ Ft_copy_d hZFC order generic F x q) ∧
      (∀ q, N.mem q B → ∃ x, M.mem x X ∧ Ft_copy_d hZFC order generic F x q) ∧
      (∀ x q, Ft_copy_d hZFC order generic F x q → ∀ v,
        N.mem v q ↔ ∃ y, M.mem y x ∧ Ft_copy_d hZFC order generic F y v) ∧
      ∀ a, M.mem a Q → M.IsUnionOf X a → ∀ p, Ft_image_d Z order generic a p → (N.mem s p ↔ G a) := by
  obtain ⟨s,_,seed,_,_,_,select⟩ := ct_generic_seed_l hZFC hω limit rank carrier order generic hx
  obtain ⟨B,F,hB,iso,total,onto,read⟩ :=
    ft_seed_copy_l hZFC hω rank order generic (Ct_carrier_d.refines_l I carrier) seed transitive
  exact ⟨ft_class_l Z order generic s,B,F,hB,iso,total,onto,read,select⟩

/-- 独立可数塔的原始 ω 只含地面自然数的常值像。
    命中的细锥在一个条件上同时包含整个地面内部 ω。 -/
theorem ct_generic_omega_l {ω δ V Q S : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I ω V Q)
    (order : ∀ a b, Entry_d M a b S ↔ M.mem a Q ∧ M.mem b Q ∧ Ft_le_d (M := M) a b)
    (generic : Generic_d M Q S Q G) (hwV : M.mem ω V) :
    let N := ft_structure_l Z order generic
    ∃ u : N.Domain, Ft_image_d Z order generic ω u ∧ N.IsOmega u ∧
      ∀ q, N.mem q u ↔ ∃ n, M.mem n ω ∧ Ft_image_d Z order generic n q := by
  obtain ⟨s,u,seed,iu,_,exactSeed,_⟩ := ct_generic_seed_l hZFC hw limit rank carrier order generic hwV
  obtain ⟨v,constant,rfl⟩ := iu
  let φ : UnarySchema 2 := {
    code := closedₛ .conj (ft_le_m .newest (.bound 1)) (Formula.forallMem .newest (Formula.subset (.bound 3) .newest)) }
  let ρ : Env M 2 := ⟨Fin.cases s.condition (fun _ => ω),fun _ => ω⟩
  obtain ⟨D,sep⟩ := ZF.separation_exists_d Z φ ρ Q
  have read T : M.mem T D ↔ M.mem T Q ∧ Ft_le_d T s.condition ∧ ∀ z, M.mem z T → M.MemberSubset ω z := by
    refine (sep T).trans (and_congr_right fun _ => ?_)
    simp only [schema_read, φ,Formula.satisfies_conj_iff,ft_le_sat_l,Formula.satisfies_forallMem_iff,Formula.satisfies_subset_iff]
    rfl
  obtain ⟨b,gb,bd⟩ := generic.meets s.condition s.generic D (by
    intro a ha
    have ac := ((order a s.condition).mp ha.2.2).2.2
    obtain ⟨⟨av,X,B,ux,stat⟩,count⟩ := (carrier a).mp ha.1
    have wX : M.MemberSubset ω X := fun x hx => (ft_le_read_l Z.1 ux s.union ac).1 x (seed.1 x hx)
    obtain ⟨T,stationary,fine⟩ := ct_omega_fine_l Z hw stat wX
    have sub : M.MemberSubset T a := fun z hz => ((fine z).mp hz).1
    obtain ⟨valid,below⟩ := ft_stationary_refine_l I Z hw rank ⟨av,X,B,ux,stat⟩ ux sub stationary
    have hT := (carrier T).mpr ⟨valid,fun z hz => count z (sub z hz)⟩
    exact ⟨T,⟨hT,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) Q (eq ▸ hT),(order T a).mpr ⟨hT,ha.1,below⟩⟩,
      (read T).mpr ⟨hT,ft_le_trans_l Z.1 below ac,fun z hz => ((fine z).mp hz).2⟩⟩)
  obtain ⟨a,ga,ab,av⟩ := ft_generic_common_l order generic gb v.generic
  obtain ⟨Y,uy⟩ := KP.exists_union (ZF.modelsKP Z) a
  obtain ⟨X,ux⟩ := KP.exists_union (ZF.modelsKP Z) b
  have as := ft_le_trans_l Z.1 ab ((read b).mp bd).2.1
  have eq : Ft_eq_d I s v := ⟨a,ga,as,av,fun z hz => by
    obtain ⟨t,ht,cap⟩ := (ft_le_read_l Z.1 uy ux ab).2 z hz
    have wz : M.MemberSubset ω z := fun n hn => ((cap n).mp (((read b).mp bd).2.2 t ht n hn)).1
    have value := (seed.eval_l I Z.1 as hz ω).mpr (fun n => ⟨fun hn => ⟨wz n hn,hn⟩,And.right⟩)
    exact ⟨ω,ω,value,constant.eval_l Z av hz,rfl⟩⟩
  let N := ft_structure_l Z order generic
  let φ₀ : Formula 1 1 := Formula.isOmega .newest
  have hc : φ₀.FreeClosed := by simp -implicitDefEqProofs [φ₀]
  let σ : Env M 1 := ⟨fun _ => ω,fun _ => ω⟩
  let ν : Env N 1 := ⟨fun _ => ft_class_l Z order generic v,fun _ => ft_class_l Z order generic v⟩
  have iv : Ft_image_d Z order generic ω (ft_class_l Z order generic v) := ⟨v,constant,rfl⟩
  have sat := (ft_project_elementary_l hZFC hw rank (Ct_carrier_d.refines_l I carrier) order generic
    φ₀ hc σ ν (fun _ => iv)).mpr ((Formula.satisfies_isOmega_iff σ .newest).mpr hw)
  have equal := (ft_class_eq_l Z order generic s v).mpr eq
  exact ⟨_,iv,(Formula.satisfies_isOmega_iff ν .newest).mp sat,fun q => equal ▸ exactSeed q⟩

end YesMetaZFC.SetTheory.Stationary
