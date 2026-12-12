import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportTransfer
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaRange
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportWitness
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportEvaluation

/-! # 回拉中合法主码行的读回 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

/-- 合法低层查询在原图与延拓图下的实际对应。 -/
def Ra_r1_read_d (k : M.Models KP) (ω ρ₀ Q₀ e Y p j j' : M.Domain) : Prop :=
  ∀ {u x s m a n F r i z l t q : M.Domain}, Rd_entry_d u p j' → M.mem x ρ₀ → M.mem m ω →
    M.IsSetFunctionFromTo (kp_pair_l k) s m ρ₀ → M.mem i ω → Oc_pair_d (kp_pair_l k) z i l →
    Sc_num_d (kp_pair_l k) ω a z → Ss1_formula_d (kp_pair_l k) ω a n F r → KPair_d M t l s → KPair_d M q x t →
    ∃ x' s', Rd_entry_d x x' j ∧ Rd_entry_d s s' j ∧ Rd_entry_d x x' j' ∧ Rd_entry_d s s' j' ∧
      (M.mem q Q₀ ↔ Ssk_wit_d (kp_pair_l k) ω e Y u a i s x)

/-- 每个元素都是以给定标准参数和有限低序数列作实参的唯一 Σ₁ 取值。 -/
def Ra_r1_gen_d (k : M.Models KP) (ω e Y ρ u : M.Domain) : Prop :=
  ∀ y, M.mem y Y → ∃ a n F r i m s, Ss1_formula_d (kp_pair_l k) ω a n F r ∧ M.mem i ω ∧ M.mem m ω ∧
    M.IsSetFunctionFromTo (kp_pair_l k) s m ρ ∧
    ∀ z, M.mem z Y → (Ssk_wit_d (kp_pair_l k) ω e Y u a i s z ↔ z = y)

/-- 唯一生成的元素有一份可在原层核验的有限序数名字。 -/
theorem Ra_r1_gen_d.name_l (Z : M.Models ZF) {ω A α e Y R ρ u y γ L : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hY : Ja_value_d A α Y)
    (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y A R) (og : M.IsOrdinal γ)
    (hL : Ra_order_value_d A γ Y L) (lim : M.IsLimitOrdinal ρ) (low : M.MemberSubset ρ Y)
    (uY : M.mem u Y) (yY : M.mem y Y) (gen : Ra_r1_gen_d (ZF.modelsKP Z) ω e Y ρ u) :
    ∃ P, M.mem P Y ∧ Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P ρ ∧
      Ra_nv_val_d (ZF.modelsKP Z) A Y L u P y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr := ja_value_trans_l (ZF.models_kpi_l Z) hY
  obtain_dep ⟨a,m,D,r,i,n,s,ha,iw,nw,fn,uniq⟩ := gen y yY
  obtain_dep ⟨W,P,wY,pY,fin,small,name⟩ := ja_ns_exists_l Z hw oa hY lim (ra_limit_omega_l Z hw lim) low iw nw ha fn
  let ξ : Env (smdl_structure_l I (R := R) hs.1.2.1) 4 :=
    ⟨fun j => [⟨u,uY⟩,⟨a,tr W wY a name.1⟩,⟨i,tr W wY i name.2.1⟩,⟨s,tr W wY s name.2.2.1⟩].get j,fun _ => ⟨u,uY⟩⟩
  have sk := ja_skw_l Z hw oa hY hs (fun _ _ => Iff.rfl) ξ ha iw
  obtain_dep ⟨z,sz,_⟩ := sk.2 ⟨⟨y,yY⟩,(uniq y yY).mpr rfl⟩
  have eq := (uniq z.val z.property).mp (sk.1 z sz)
  have val := (pr_skw_read_l Z oa hY og hL hs (fun _ _ => Iff.rfl) (ξ.push z)).mp sz
  exact ⟨P,pY,fin,small,W,wY,a,i,s,name,eq ▸ val⟩

/-- 有界图搬运自然数编号和有限赋值所在的有序对；原主码谓词读回该行的真值。 -/
theorem Ra_r1_d.pullback_section_l (Z : M.Models ZF)
    {ω A α c C ρ p β B Q d S A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ j x y s s' m a n F r i z l t q : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀) (low₀ : M.MemberSubset ρ₀ B₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    (xy : Rd_entry_d x y j) (ss : Rd_entry_d s s' j) (yr : M.mem y ρ) (mw : M.mem m ω)
    (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' m ρ)
    (iw : M.mem i ω) (idx : Oc_pair_d (kp_pair_l (ZF.modelsKP Z)) z i l)
    (num : Sc_num_d (kp_pair_l (ZF.modelsKP Z)) ω a z) (ha : Ss1_formula_d (kp_pair_l (ZF.modelsKP Z)) ω a n F r)
    (key : KPair_d M t l s) (tag : KPair_d M q x t) :
    M.mem q Q₀ ↔ Ssk_wit_d (kp_pair_l (ZF.modelsKP Z)) ω c C p a i s' y := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr₀ := ja_value_trans_l K h₀
  have tr := ja_value_trans_l K h.level
  have cl := (ja_value_closed_l K ob₀ h₀).1
  have nat₀ u (hu : M.mem u ω) := low₀ u (ra_limit_omega_l Z hw lim₀ u hu)
  have lw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
  have ll := f.nat_fixed_l Z hw s₀ h.model tr₀ tr nat₀ l lw
  have xB := f.inject.1.input_mem_of_pairMember xy
  have sB := f.inject.1.input_mem_of_pairMember ss
  have tB := cl .opair l s l (nat₀ l lw) sB (nat₀ l lw) t (rd_opair_value_l Z.1 key)
  have qB := cl .opair x t x xB tB xB q (rd_opair_value_l Z.1 tag)
  obtain_dep ⟨t',_,tt⟩ := f.inject.1.2.2 t tB
  obtain_dep ⟨q',_,qq⟩ := f.inject.1.2.2 q qB
  have key' := (f.kpair_l k s₀ h.model tr₀ tr ll ss tt).mp key
  have tag' := (f.kpair_l k s₀ h.model tr₀ tr xy tt qq).mp tag
  have read := (h.query_l Z hw yr key' tag' mw fn iw idx num ha).2
  exact (f.mark_l k s₀ h.model qq).trans (((spred_read_l I k h.model q' q').1).symm.trans read)

private theorem ra_r1_pullback_sequence_l (Z : M.Models ZF)
    {ω A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ B Q ρ c₁ R₁ j s s' m : M.Domain}
    (hw : M.IsOmega ω) (h₀ : Ja_value_d A₀ β₀ B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (hρ : M.IsOrdinal ρ) (tr : M.TransitiveSet B)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀) (s₁ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₁ B Q R₁)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ c₁ R₁ j s₀.1 s₁.1)
    (ss : Rd_entry_d s s' j) (mw : M.mem m ω) (fn : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s' m ρ) :
    M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m ρ₀ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have tr₀ := ja_value_trans_l (ZF.models_kpi_l Z) h₀
  have nat₀ a (aw : M.mem a ω) := ((ht₀ a).mp (ra_limit_omega_l Z hw lim₀ a aw)).1
  have nat := f.nat_fixed_l Z hw s₀ s₁ tr₀ tr nat₀
  obtain_dep ⟨U,uB,tu,sU⟩ := ja_transitive_enclosure_l Z h₀ (f.inject.1.input_mem_of_pairMember ss)
  obtain_dep ⟨U',_,uu⟩ := f.inject.1.2.2 U uB
  let η (s U : M.Domain) : Env M 2 := ⟨Fin.cases s (fun _ => U),fun _ => U⟩
  let φ : Formula 1 2 := .conj (.mem (.bound 0) (.bound 1)) (Formula.isTransitive (.bound 1))
  have read s U : Formula.satisfies (η s U) φ ↔ M.mem s U ∧ M.TransitiveSet U := by
    simp only [φ,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,Formula.satisfies_isTransitive_iff]
    rfl
  have dφ : φ.IsDelta0 := .conj (.mem ..) (Formula.isTransitive_delta0 _)
  have cφ : φ.FreeClosed := by simp -implicitDefEqProofs [φ,Definitional.Formula.FreeClosed]
  have bound := f.base_l I k s₀ s₁ tr₀ tr dφ cφ (η s U) (η s' U') (Fin.cases ss (fun _ => uu))
  obtain ⟨s'U,tu'⟩ := (read s' U').mp (bound.mp ((read s U).mpr ⟨sU,tu⟩))
  let ξ (s U : M.Domain) : Env M 3 := ⟨fun i => [m,U,s].get i,fun _ => U⟩
  let ψ := fn0_m (.bound 0 : Term 3) (.bound 1) (.bound 2)
  have check s U : Formula.satisfies (ξ s U) ψ ↔ Fn0_d m U s := fn0_sat_l k.1 ..
  have dp : ψ.IsDelta0 := fn0_delta_l ..
  have cp : ψ.FreeClosed := fn0_m_freeClosed (.bound 0) (.bound 1) (.bound 2) rfl rfl rfl
  have law := f.base_l I k s₀ s₁ tr₀ tr dp cp (ξ s U) (ξ s' U')
    (Fin.cases (nat m mw) (Fin.cases uu (Fin.cases ss (fun i => i.elim0))))
  have cert := (check s U).mp (law.mpr ((check s' U').mpr
    ((fn0_of_function_l k fn).retarget_l (fun _ _ h => (rd_entry_transitive_l tu' s'U h).2))))
  refine fn0_function_l k (cert.retarget_l (fun i x ix => ?_))
  have iw := (hw.isOrdinal k).transitive m mw i (cert.bound_l ix).1
  obtain_dep ⟨x',x'B,xx⟩ := f.inject.1.2.2 x (tr₀ U uB x (cert.bound_l ix).2)
  have ix' := (f.entry_l k s₀ s₁ tr₀ tr (nat i iw) xx ss).mp ix
  exact (ht₀ x).mpr ⟨tr₀ U uB x (cert.bound_l ix).2,
    (f.ordinal_l k s₀ s₁ tr₀ tr xx).mpr (hρ.mem (fn.output_mem_of_pairMember ix'))⟩

/-- 回拉谓词与坍塌层在源投影高度上、用参数原像解释的整张原生 Σ₁ 主码相等。 -/
theorem Ra_r1_d.pullback_master_l (Z : M.Models ZF)
    {ω A α c C ρ p β B Q d S A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ j e Y j' u : M.Domain}
    (hw : M.IsOmega ω) (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S)
    (h₀ : Ja_value_d A₀ β₀ B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    (read : Ra_r1_read_d (ZF.modelsKP Z) ω ρ₀ Q₀ e Y p j j') (up : Rd_entry_d u p j') :
    Ra_mc_d (ZF.modelsKP Z) ω e Y ρ₀ u Q₀ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  have tr := ja_value_trans_l K h.level
  have tr₀ := ja_value_trans_l K h₀
  have ρo := ZF.ordinalMultiplication_isOrdinal Z I (hw.isOrdinal k) h.index.1 h.index.2.2
  have nat₀ a (aw : M.mem a ω) := ((ht₀ a).mp (ra_limit_omega_l Z hw lim₀ a aw)).1
  intro q
  constructor
  · intro hq
    obtain_dep ⟨q',_,qq⟩ := f.inject.1.2.2 q (s₀.2.1 q hq)
    obtain_dep ⟨x',t',l,s',tag',key',x'r,⟨m,mw,fs'⟩,z,i,a,n,F,r,iw,idx,num,ha,_⟩ :=
      (h.code q').mp ((f.mark_l k s₀ h.model qq).mp hq)
    obtain_dep ⟨x,t,xx,tt,tag⟩ := f.kpair_preimage_l k s₀ h.model tr₀ tr qq tag'
    obtain_dep ⟨l₀,s,ll,ss,key⟩ := f.kpair_preimage_l k s₀ h.model tr₀ tr tt key'
    have lw := oc_pair_natural_l I Z hw (sc_num_natural_l I Z hw num) iw idx
    have le := f.inject.2 l₀ l l ll (f.nat_fixed_l Z hw s₀ h.model tr₀ tr nat₀ l lw)
    subst l₀
    have xr := (ht₀ x).mpr ⟨f.inject.1.input_mem_of_pairMember xx,(f.ordinal_l k s₀ h.model tr₀ tr xx).mpr (ρo.mem x'r)⟩
    have fs := ra_r1_pullback_sequence_l Z hw h₀ ht₀ lim₀ ρo tr s₀ h.model f ss mw fs'
    obtain_dep ⟨_,_,_,_,_,_,truth⟩ := read up xr mw fs iw idx num ha key tag
    exact ⟨x,t,l,s,tag,key,xr,⟨m,mw,fs⟩,z,i,a,n,F,r,iw,idx,num,ha,truth.mp hq⟩
  · rintro ⟨x,t,l,s,tag,key,xr,⟨m,mw,fs⟩,z,i,a,n,F,r,iw,idx,num,ha,truth⟩
    obtain_dep ⟨_,_,_,_,_,_,read⟩ := read up xr mw fs iw idx num ha key tag
    exact read.mpr truth

/-- 源序数与参数原像足以唯一地生成坍塌层的每个元素。 -/
theorem Ra_r1_d.pullback_generate_l (Z : M.Models ZF)
    {ω A α c C R ρ p β B Q d S L γ A₀ β₀ B₀ Q₀ ρ₀ c₀ R₀ j A' b e Y R' j' u : M.Domain}
    (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (hC : Ja_value_d A α C) (hs : Spred_d (kp_pair_l (ZF.modelsKP Z)) c C A R)
    (og : M.IsOrdinal γ) (hL : Ra_order_value_d A γ C L)
    (h : Ra_r1_d (ZF.modelsKP Z) ω A α c C ρ p β B Q d S) (pc : M.mem p C)
    (ob₀ : M.IsOrdinal β₀) (h₀ : Ja_value_d A₀ β₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀) (low₀ : M.MemberSubset ρ₀ B₀)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ d S j s₀.1 h.model.1)
    (ob : M.IsOrdinal b) (hY : Ja_value_d A' b Y) (hs' : Spred_d (kp_pair_l (ZF.modelsKP Z)) e Y A' R')
    (lift : Spred_s1map_d (kp_pair_l (ZF.modelsKP Z)) e R' c R j' hs'.1 hs.1)
    (inc : M.MemberSubset ρ₀ Y) (up : Rd_entry_d u p j')
    (names : ∀ {y x}, Rd_entry_d y x j' → ∃ P P', Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P ∧ M.MemberSubset P ρ₀ ∧
      Rd_entry_d P P' j ∧ Ra_nv_val_d (ZF.modelsKP Z) A C L p P' x)
    (sequence : ∀ {s m}, M.mem m ω → M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP Z)) s m ρ₀ →
      ∃ s', Rd_entry_d s s' j ∧ Rd_entry_d s s' j') : Ra_r1_gen_d (ZF.modelsKP Z) ω e Y ρ₀ u := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K := ZF.models_kpi_l Z
  let N := smdl_structure_l I (R := R) hs.1.2.1
  have trY := ja_value_trans_l K hY
  have trC := ja_value_trans_l K hC
  have natY x (hx : M.mem x ω) := inc x (ra_limit_omega_l Z hw lim₀ x hx)
  have nat := (lift.s0_l I).nat_fixed_l Z hw hs' hs trY trC natY
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z (hw.isOrdinal k)
  have natV x (hx : M.mem x ω) := ZF.v_ordinal_mem_l I Z rank hx
  have hf := (lift.s0_l I).hf_fixed_l Z hw rank hs' hs trY trC (ja_value_closed_l K ob hY).1 natY
  intro y yY
  obtain_dep ⟨x,_,yx⟩ := lift.inject.1.2.2 y yY
  obtain_dep ⟨P,P',pf,pr,pp,val⟩ := names yx
  obtain_dep ⟨a,n,D,r,i,m,s,s',ha,iw,mw,fs,_,ss,_,_,read⟩ :=
    h.pullback_program_l Z hw hC hs pc ob₀ h₀ lim₀ low₀ s₀ f pp pf pr pr_nv_point_sigma1_l pr_nv_point_closed_l
  obtain_dep ⟨s'',ss',ss''⟩ := sequence mw fs
  have eq := f.inject.1.1.2 s s'' s' ss' ss
  have back : Rd_entry_d s s' j' := eq ▸ ss''
  have aa := hf a (rd_sformula_mem_l Z hw (rd_v_limit_closed_l Z (hw.isLimitOrdinal k) rank) natV ha.1)
  let P'' : N.Domain := ⟨P',h.initial _ (f.inject.1.output_mem_of_pairMember pp)⟩
  have test z t (zt : Rd_entry_d z t j') : Ssk_wit_d I ω e Y u a i s z ↔ Ra_nv_val_d k A C L p P' t := by
    let x : N.Domain := ⟨t,lift.inject.1.output_mem_of_pairMember zt⟩
    let η : Env N 3 := ⟨fun i => [x,P'',⟨p,pc⟩].get i,fun _ => ⟨p,pc⟩⟩
    have native := lift.native_truth_l Z hw ob oa hY hC hs' hs zt up aa (nat i iw) back ha iw
    have run : Ssk_wit_d I ω c C p a i s' t ↔ Formula.satisfies η pr_nv_point_m := read x
    have value : Formula.satisfies η pr_nv_point_m ↔ Ra_nv_val_d k A C L p P' t := by balance [pr_nv_point_read_l]
    exact native.trans (run.trans value)
  refine ⟨a,n,D,r,i,m,s,ha,iw,mw,fs,fun z zY => ⟨?_,fun eq => eq.symm ▸ (test y x yx).mpr val⟩⟩
  intro hz
  obtain_dep ⟨t,_,zt⟩ := lift.inject.1.2.2 z zY
  have eq := ((test z t zt).mp hz).unique_l Z hw (ra_order_coherence_l K og hL).2.1 val
  exact lift.inject.2 z y x (eq ▸ zt) yx

end YesMetaZFC.SetTheory.InnerModel
