import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaComposition
import YesMetaZFC.SetTheory.Collapse.OrdinalParameter
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateLocalTruth

/-! # 初等图的实际值域与逆坍塌

逆图在实际值域上定义。它把目标层的有限序数参数送回源层，并沿同一张图比较
原生 Σ₁ 真值。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theorem Spred_s0map_d.pred_l (k : M.Models KP) {c X A R d Y B S j a b : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (ab : Rd_entry_d a b j) :
    M.mem a A ↔ M.mem b B := by
  let I := kp_pair_l k
  let x : {u // M.mem u X} := ⟨a,f.inject.1.input_mem_of_pairMember ab⟩
  let y : {u // M.mem u Y} := ⟨b,f.inject.1.output_mem_of_pairMember ab⟩
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 1 := ⟨fun _ => x,fun _ => x⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 1 := ⟨fun _ => y,fun _ => y⟩
  let p : Formula 1 1 := .mem .newest .newest
  have h := f.source p ⟨rfl,rfl⟩ (.predicate _) ρ η (fun _ => ab)
  simp only [p,Formula.satisfies_mem_iff] at h
  exact (spred_read_l I k sx a a).1.symm.trans (h.trans (spred_read_l I k sy b b).1)

theorem Spred_s0map_d.mem_l (k : M.Models KP) {c X A R d Y B S j a b x y : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1)
    (ax : Rd_entry_d a x j) (by' : Rd_entry_d b y j) : M.mem a b ↔ M.mem x y := by
  let I := kp_pair_l k
  let a' : {u // M.mem u X} := ⟨a,f.inject.1.input_mem_of_pairMember ax⟩
  let b' : {u // M.mem u X} := ⟨b,f.inject.1.input_mem_of_pairMember by'⟩
  let x' : {u // M.mem u Y} := ⟨x,f.inject.1.output_mem_of_pairMember ax⟩
  let y' : {u // M.mem u Y} := ⟨y,f.inject.1.output_mem_of_pairMember by'⟩
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 2 := ⟨Fin.cases a' (fun _ => b'),fun _ => a'⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 2 := ⟨Fin.cases x' (fun _ => y'),fun _ => x'⟩
  exact (pr_mem_sat_l I k sx ρ (.bound 0) (.bound 1)).symm.trans ((f.source _
    (pr_mem_closed_l _ _ rfl rfl) (.member ..) ρ η (Fin.cases ax (fun _ => by'))).trans
      (pr_mem_sat_l I k sy η (.bound 0) (.bound 1)))

theorem Spred_s0map_d.kpair_l (k : M.Models KP) {c X A R d Y B S j a b p a' b' p' : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (aa : Rd_entry_d a a' j) (bb : Rd_entry_d b b' j) (pp : Rd_entry_d p p' j) :
    KPair_d M p a b ↔ KPair_d M p' a' b' := by
  let ρ (a b p : M.Domain) : Env M 3 := ⟨fun i => [a,b,p].get i,fun _ => p⟩
  let φ := kpair0_m (.bound 2 : Term 3) (.bound 0) (.bound 1)
  have read a b p : Formula.satisfies (ρ a b p) φ ↔ KPair_d M p a b := kpair0_sat_l k.1 ..
  have same : ∀ i, Rd_entry_d ((ρ a b p).bound i) ((ρ a' b' p').bound i) j :=
    Fin.cases aa (Fin.cases bb (Fin.cases pp (fun i => i.elim0)))
  exact (read a b p).symm.trans ((f.base_l _ k sx sy tx ty (kpair0_delta_l ..)
    (kpair0_m_freeClosed _ _ _ rfl rfl rfl) _ _ same).trans (read a' b' p'))

theorem Spred_s0map_d.kpair_preimage_l (k : M.Models KP) {c X A R d Y B S j p p' a b : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (pp : Rd_entry_d p p' j) (ab : KPair_d M p' a b) :
    ∃ x y, Rd_entry_d x a j ∧ Rd_entry_d y b j ∧ KPair_d M p x y := by
  let ρ (p : M.Domain) : Env M 1 := ⟨fun _ => p,fun _ => p⟩
  let φ := Formula.existsMem (.newest : Term 1) (Formula.existsMem .newest (Formula.existsMem (.bound 2)
    (Formula.existsMem .newest (kpair0_m (.bound 4) (.bound 2) .newest))))
  have read p : Formula.satisfies (ρ p) φ ↔ ∃ s, M.mem s p ∧ ∃ x, M.mem x s ∧ ∃ t, M.mem t p ∧ ∃ y, M.mem y t ∧ KPair_d M p x y := by
    simp only [φ,Formula.satisfies_existsMem_iff,kpair0_sat_l k.1]
    rfl
  have dφ : φ.IsDelta0 := .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
  have cφ : φ.FreeClosed := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩,kpair0_m_freeClosed _ _ _ rfl rfl rfl⟩
  obtain_dep ⟨s,sp,as⟩ := (kpair_union_l M ab a).mpr (.inl rfl)
  obtain_dep ⟨t,tp,bt⟩ := (kpair_union_l M ab b).mpr (.inr rfl)
  have law := f.base_l _ k sx sy tx ty dφ cφ (ρ p) (ρ p') (fun _ => pp)
  obtain_dep ⟨s₀,s₀p,x,xs,t₀,t₀p,y,yt,pair⟩ := (read p).mp (law.mpr ((read p').mpr ⟨s,sp,a,as,t,tp,b,bt,ab⟩))
  have mem := pair.mem_l M tx (f.inject.1.input_mem_of_pairMember pp)
  obtain_dep ⟨x',_,xx⟩ := f.inject.1.2.2 x mem.1
  obtain_dep ⟨y',_,yy⟩ := f.inject.1.2.2 y mem.2
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M ((f.kpair_l k sx sy tx ty xx yy pp).mp pair) ab
  exact ⟨x,y,xx,yy,pair⟩

theorem Spred_s0map_d.ordinal_l (k : M.Models KP) {c X A R d Y B S j a b : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (ab : Rd_entry_d a b j) : M.IsOrdinal a ↔ M.IsOrdinal b := by
  let ρ (x : M.Domain) : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let φ := KP.ord0_m (.newest : Term 1)
  have read x : Formula.satisfies (ρ x) φ ↔ M.IsOrdinal x := KP.ord0_sat_l k (ρ x) .newest
  exact (read a).symm.trans ((f.base_l _ k sx sy tx ty (KP.ord0_delta_l _) (KP.ord0_m_freeClosed .newest rfl)
    (ρ a) (ρ b) (fun _ => ab)).trans (read b))

theorem Spred_s0map_d.entry_l (k : M.Models KP) {c X A R d Y B S j a b F a' b' F' : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (aa : Rd_entry_d a a' j) (bb : Rd_entry_d b b' j) (ff : Rd_entry_d F F' j) :
    Rd_entry_d a b F ↔ Rd_entry_d a' b' F' := by
  let ρ (a b F : M.Domain) : Env M 3 := ⟨fun i => [a,b,F].get i,fun _ => F⟩
  let φ := rd_entry0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have read a b F : Formula.satisfies (ρ a b F) φ ↔ Rd_entry_d a b F := rd_entry0_sat_l k.1 ..
  have same : ∀ i, Rd_entry_d ((ρ a b F).bound i) ((ρ a' b' F').bound i) j :=
    Fin.cases aa (Fin.cases bb (Fin.cases ff (fun i => i.elim0)))
  exact (read a b F).symm.trans ((f.base_l _ k sx sy tx ty (rd_entry0_delta_l ..)
    (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl) _ _ same).trans (read a' b' F'))

/-- 图的值域用实际集合表示，逆图正是成员关系的坍塌。 -/
theorem Spred_s0map_d.range_collapse_l (Z : M.Models ZF) {c X A R d Y B S j : M.Domain}
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1) :
    ∃ D F, (∀ y, M.mem y D ↔ ∃ u, Rd_entry_d u y j) ∧ Mc_iso_d D X F ∧
      (∀ x y, Rd_entry_d y x F ↔ Rd_entry_d x y j) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨D,ran⟩ := ZF.exists_range_of_setFunction Z I f.inject.1.1 f.inject.1.2.1
  have bij : M.IsSetBijectionFromTo I j X D :=
    ⟨⟨⟨f.inject.1.1,f.inject.1.2.1,fun x hx => (f.inject.1.2.2 x hx).imp fun y hy => ⟨(ran y).mpr ⟨x,hy.2⟩,hy.2⟩⟩,
      f.inject.2⟩,fun y hy => ((ran y).mp hy).imp fun x xy => ⟨f.inject.1.input_mem_of_pairMember xy,xy⟩⟩
  obtain_dep ⟨F,inv,graph⟩ := ZF.exists_inverseBijectionWithPairs Z I bij
  refine ⟨D,F,ran,⟨⟨fn0_of_function_l k inv.1.1,fun y hy => (inv.2 y hy).imp fun _ => And.right,?_⟩,inv.1.2⟩,
    fun x y => graph y x⟩
  exact fun a b x y ax by' => (f.mem_l k sx sy ((graph a x).mp ax) ((graph b y).mp by')).symm

/-- 固定的原生公式在变量赋值沿实际 Σ₁ 图取像后保持真值。 -/
theorem Spred_s1map_d.native_truth_l (Z : M.Models ZF)
    {ω c X A R α d Y B S β j x y p q a i s t n F r : M.Domain}
    (hw : M.IsOmega ω) (ox : M.IsOrdinal α) (oy : M.IsOrdinal β) (hX : Ja_value_d A α X) (hY : Ja_value_d B β Y)
    (sx : Spred_d (kp_pair_l (ZF.modelsKP Z)) c X A R) (sy : Spred_d (kp_pair_l (ZF.modelsKP Z)) d Y B S)
    (f : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) c R d S j sx.1 sy.1)
    (xy : Rd_entry_d x y j) (pq : Rd_entry_d p q j) (aa : Rd_entry_d a a j) (ii : Rd_entry_d i i j) (st : Rd_entry_d s t j)
    (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r) (iw : M.mem i ω) :
    let I := kp_pair_l (ZF.modelsKP Z)
    Ssk_wit_d I ω c X p a i s x ↔ Ssk_wit_d I ω d Y q a i t y := by
  let I := kp_pair_l (ZF.modelsKP Z)
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 5 :=
    ⟨fun u => [⟨x,f.inject.1.input_mem_of_pairMember xy⟩,⟨p,f.inject.1.input_mem_of_pairMember pq⟩,
      ⟨a,f.inject.1.input_mem_of_pairMember aa⟩,⟨i,f.inject.1.input_mem_of_pairMember ii⟩,
      ⟨s,f.inject.1.input_mem_of_pairMember st⟩].get u,fun _ => ⟨x,f.inject.1.input_mem_of_pairMember xy⟩⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 5 :=
    ⟨fun u => [⟨y,f.inject.1.output_mem_of_pairMember xy⟩,⟨q,f.inject.1.output_mem_of_pairMember pq⟩,
      ⟨a,f.inject.1.output_mem_of_pairMember aa⟩,⟨i,f.inject.1.output_mem_of_pairMember ii⟩,
      ⟨t,f.inject.1.output_mem_of_pairMember st⟩].get u,fun _ => ⟨y,f.inject.1.output_mem_of_pairMember xy⟩⟩
  have same : ∀ u, Rd_entry_d (ρ.bound u).val (η.bound u).val j :=
    Fin.cases xy (Fin.cases pq (Fin.cases aa (Fin.cases ii (Fin.cases st (fun j => j.elim0)))))
  exact (pr_swt_read_l Z hw ox hX sx (fun _ _ => Iff.rfl) ρ ha iw).symm.trans
    ((f.source _ pr_swt_closed_l pr_swt_sigma1_l ρ η same).trans (pr_swt_read_l Z hw oy hY sy (fun _ _ => Iff.rfl) η ha iw))

end YesMetaZFC.SetTheory.InnerModel
