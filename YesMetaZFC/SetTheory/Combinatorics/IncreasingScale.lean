import YesMetaZFC.SetTheory.Combinatorics.IntervalGrowth
import YesMetaZFC.SetTheory.Card.SmallBound
import YesMetaZFC.Model.SetTheory.TransfiniteChoice

/-! # 无界数长度的最终递增无界列 -/

namespace YesMetaZFC.SetTheory.Combinatorics
open Definitional.Project

universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

private set_predicate Ev_scale_next_d / ev_scale_next_m (ω N S R g) in M using I :=
  ⟪g ∈ N ∧ Ev_incr_d(g) ∧
    (∀ i f, Formula.satisfies_orderedPairMem_iff(i,f,R) → Ev_le_d(ω,f,g)) ∧
    ∀ i f, Formula.satisfies_isDomain_iff(i,R) → Formula.satisfies_orderedPairMem_iff(i,f,S) →
      Ev_le_d(ω,f,g)⟫

/-- 取严格递增的自然数函数。新行同时最终支配此前所有行与给定无界族的当前项。 -/
theorem ev_incr_scale_l (Z : M.Models ZFC) {ω N κ} (hw : M.IsOmega ω)
    (kc : M.IsOrdinal κ) (hN : M.IsFunctionSpace I N ω ω) (hb : Ev_b_d I ω N κ) :
    ∃ F, M.IsSetFunctionFromTo I F κ N ∧
      (∀ i f, M.PairMember I i f F → Ev_incr_d I f) ∧
      (∀ i j f g, M.mem i j → M.PairMember I i f F → M.PairMember I j g F → Ev_le_d I ω f g) ∧
      ∀ g, M.mem g N → ∃ i f, M.PairMember I i f F ∧ ¬ Ev_le_d I ω f g := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  obtain ⟨H,hN',unb,U,ui⟩ := hb.1
  obtain ⟨p,hp⟩ : ∃ p, M.mem p H := Classical.byContradiction (fun empty => by
    obtain ⟨e,ee⟩ := ZF.exists_identityBijection h I ω
    exact unb ⟨e,(hN e).mpr ee.1.1,fun f hf => (empty ⟨f,hf⟩).elim⟩)
  obtain ⟨S,ss,back⟩ := ZF.injection_retract_l I h ui (fun _ => id) hp
  have wk := ev_b_gt_omega_l I h hw hN kc hb
  let φ : BinarySchema 3 := {code := closedₛ (ev_scale_next_m (𝒞 := 𝒞)
    (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest)}
  let ρ : Env M 3 := (⟨fun _ => ω,fun _ => ω⟩ : Env M 1).push N |>.push S
  have sat r g : φ.denote ρ r g ↔ Ev_scale_next_d I ω N S r g := readₛ ev_scale_next_sat_l I h.1 ..
  obtain ⟨F,seq⟩ := ZFC.transfinite_dependent_choice_l I Z hw kc φ ρ (by
    intro i R ik rs
    obtain ⟨p,ph,ip⟩ := ss.2.2 i ik
    have rf : M.IsSetFunctionFromTo I R i N := ⟨rs.1.2.1,rs.1.2.2,fun j hj =>
      ((rs.1.2.2 j).mp hj).imp (fun f jf => ⟨(rs.2 j hj f jf).elim fun r hf => ((sat r f).mp hf.2).1,jf⟩)⟩
    obtain ⟨A,a⟩ := ZF.exists_range_of_setFunction h I rf.1 rf.2.1
    have ar : M.IsSetFunctionFromTo I R i A := ⟨rf.1,rf.2.1,fun j hj =>
      (rf.2.2 j hj).imp fun f jf => ⟨(a f).mpr ⟨j,jf.2⟩,jf.2⟩⟩
    have size := ZF.ordinal_image_bound_l I h (kc.mem ik)
      (ZF.exists_inclusionInjection h I (fun _ => id)) ar (fun f fa =>
        ((a f).mp fa).imp fun j jf => ⟨rf.input_mem_of_pairMember jf,jf⟩)
    obtain ⟨ℓ,lk,inf,_,il⟩ := ZF.common_cardinal_l I h kc wk wk ik
    obtain ⟨V,v⟩ := KP.exists_singleton kp p
    obtain ⟨B,b⟩ := KP.exists_unionOfTwo kp A V
    have bs : M.CardinalLessOrEqual I B ℓ := by
      obtain ⟨f,fi⟩ := size
      obtain ⟨g,gi⟩ := il
      exact ZF.infinite_insert_l I h hw inf (ZF.exists_compositionInjection h I fi gi)
        (fun x => (b x).trans (or_congr_right (v x)))
    have bn : M.MemberSubset B N := fun f hf => ((b f).mp hf).elim
      (fun fa => ((a f).mp fa).elim fun _ jf => rf.output_mem_of_pairMember jf)
      (fun fv => ((v f).mp fv).symm ▸ hN' p ph)
    obtain ⟨g,gn,upper⟩ := ev_small_bound_l I hb lk bn bs
    obtain ⟨q,qf,qinc,major⟩ := ev_major_l I Z hw ((hN g).mp gn)
    obtain ⟨z,_,zw⟩ := hw.1.1
    have gq : Ev_le_d I ω g q := ⟨z,zw,fun j _ _ a b ja jb => major j a b ja jb⟩
    have bound f (fb : M.mem f B) := ev_le_trans_l I kp hw ((hN g).mp gn) qf (upper f fb) gq
    refine ⟨q,(sat R q).mpr ⟨(hN q).mpr qf,qinc,?_,?_⟩⟩
    · exact fun j f jf => bound f ((b f).mpr (Or.inl ((a f).mpr ⟨j,jf⟩)))
    · intro j f jd jf
      have e := rf.2.1.eq h.1 jd
      have eq := ss.1.2 i p f ip (e.symm ▸ jf)
      exact bound f ((b f).mpr (Or.inr ((v f).mpr eq.symm))))
  have ff : M.IsSetFunctionFromTo I F κ N :=
    ⟨seq.1.2.1,seq.1.2.2,fun j hj => ((seq.1.2.2 j).mp hj).imp fun f jf =>
      ⟨(seq.2 j hj f jf).elim fun r hf => ((sat r f).mp hf.2).1,jf⟩⟩
  have read j g (jg : M.PairMember I j g F) :
      ∃ R, M.IsRestrictionOf I R F j ∧ Ev_scale_next_d I ω N S R g := by
    obtain ⟨R,rr,rg⟩ := seq.2 j (ff.input_mem_of_pairMember jg) g jg
    exact ⟨R,rr,(sat R g).mp rg⟩
  refine ⟨F,ff,fun i f fi => (read i f fi).elim fun _ h => h.2.2.1,?_,?_⟩
  · intro i j f g ij fi jg
    obtain ⟨R,rr,r⟩ := read j g jg
    exact r.2.2.1 i f ((rr.2 i f).mpr ⟨ij,fi⟩)
  · intro g gn
    apply Classical.byContradiction
    intro no
    apply unb
    refine ⟨g,gn,fun p ph => ?_⟩
    obtain ⟨j,jk,pj⟩ := ui.1.2.2 p ph
    obtain ⟨q,qn,jq⟩ := ff.2.2 j jk
    have qg : Ev_le_d I ω q g := Classical.byContradiction fun qg => no ⟨j,q,jq,qg⟩
    obtain ⟨R,rr,r⟩ := read j q jq
    have pq := r.2.2.2 j p (fun i => ⟨fun ij => (ff.2.2 i (kc.transitive j jk i ij)).imp
      fun f hf => (rr.2 i f).mpr ⟨ij,hf.2⟩,fun ⟨f,hf⟩ => ((rr.2 i f).mp hf).1⟩) (back p j pj)
    exact ev_le_trans_l I kp hw ((hN q).mp qn) ((hN g).mp gn) pq qg

private set_predicate Ev_later_index_d / ev_later_index_m (i j) in M := ⟪i ∈ j⟫

/-- 严格递增无界列在任意给定无限指标集上仍有一行共尾地超过给定界。 -/
theorem ev_scale_on_l (Z : M.Models ZFC) {ω N κ F R h₀} (hw : M.IsOmega ω)
    (hN : M.IsFunctionSpace I N ω ω) (ff : M.IsSetFunctionFromTo I F κ N)
    (inc : ∀ ξ f, M.PairMember I ξ f F → Ev_incr_d I f)
    (unb : ∀ g, M.mem g N → ∃ ξ f, M.PairMember I ξ f F ∧ ¬ Ev_le_d I ω f g)
    (rw : M.MemberSubset R ω) (ri : ¬ Finite_d I ω R) (hf : M.IsSetFunctionFromTo I h₀ R ω) :
    ∃ ξ f, M.PairMember I ξ f F ∧ ∀ k, M.mem k ω → ∃ i a b, M.mem i R ∧ ¬ M.mem i k ∧
      M.PairMember I i a h₀ ∧ M.PairMember I i b f ∧ M.mem a b := by
  let h := ZFC.models_zf_l Z
  let kp := ZF.modelsKP h
  have wo := hw.isOrdinal kp
  let φ : BinarySchema 0 := {code := closedₛ ev_later_index_m (.bound 1) .newest}
  let ρ : Env M 0 := ⟨Fin.elim0,fun _ => ω⟩
  have sat i j : φ.denote ρ i j ↔ M.mem i j := readₛ ev_later_index_sat_l ..
  obtain ⟨T,tf,tr⟩ := ZFC.uniformize_formula_l I Z φ ρ (X := ω) (Y := R) (by
    intro i iw
    obtain ⟨k,ki,kw⟩ := hw.1.2 i iw
    have nk : ¬ M.MemberSubset R k := fun b => ri ((fe_fin_iff_bound_l I h hw rw).mpr ⟨k,kw,b⟩)
    apply Classical.byContradiction
    intro no
    exact nk (fun j jr => (wo.compare_eq_l h.1 iw (rw j jr)).elim
      (fun e => e ▸ ki.predecessor_mem) (fun a => a.elim
        (fun ij => (no ⟨j,jr,(sat i j).mpr ij⟩).elim) (fun ji => (ki j).mpr (Or.inl ji)))))
  obtain ⟨g,gf,gr⟩ := ZF.exists_compositionFunction h I tf hf
  obtain ⟨ξ,f,ξf,ng⟩ := unb g ((hN g).mpr gf)
  have fω := (hN f).mp (ff.output_mem_of_pairMember ξf)
  refine ⟨ξ,f,ξf,fun k kw => ?_⟩
  apply Classical.byContradiction
  intro no
  apply ng
  refine ⟨k,kw,fun n nw nk a b na nb => ?_⟩
  obtain ⟨_,j,nj,jb⟩ := (gr n b).mp nb
  have jr := tf.output_mem_of_pairMember nj
  have jw := rw j jr
  have nj' := (sat n j).mp (tr n j nj)
  have jnk : ¬ M.mem j k := fun h => nk ((wo.mem kw).transitive j h n nj')
  obtain ⟨c,cw,jc⟩ := fω.2.2 j jw
  have cb : M.mem c b ∨ c = b :=
    (wo.compare_eq_l h.1 cw (hf.output_mem_of_pairMember jb)).elim Or.inr
      (fun z => Or.inl (z.resolve_right (fun bc => no ⟨j,b,c,jr,jnk,jb,jc,bc⟩)))
  have ac := inc ξ f ξf n j a c nj' na jc
  exact Or.inl (cb.elim ((wo.mem (hf.output_mem_of_pairMember jb)).transitive c · a ac) (fun e => e ▸ ac))

end YesMetaZFC.SetTheory.Combinatorics

