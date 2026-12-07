import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportOrder
import YesMetaZFC.Model.SetTheory.Internal.Quotient

/-! # 正规有限支撑项的等价类与成员关系 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_cmp_d / nm_cmp_m (U L t u) in M using Z :=
  ⟪∃ H ∈ U, Nm_compare_d(H,t,u,L)⟫

/-- 任一测度一集内均有正色赋值，等价于该比较在某个测度一集上处处成立。 -/
theorem nm_cmp_of_samples_l {ω κ ℓ U S G X L t u : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (ht : Nm_term_d Z ω ℓ G t) (hu : Nm_term_d Z ω ℓ G u)
    (sample : ∀ H, M.mem H U → ∃ p x y, Bl_place_d Z H p ∧
      (∀ f s, KPair_d M t f s → Nm_cover_d p s) ∧ (∀ f s, KPair_d M u f s → Nm_cover_d p s) ∧
      Nm_eval_d p t x ∧ Nm_eval_d p u y ∧ Rd_entry_d x y L) : Nm_cmp_d Z U L t u := by
  obtain_dep ⟨H,f,s,g,v,hH,ts,uv,pos | neg⟩ := nm_support_decide_l Z hw hκ hℓ measure space funs ht hu
  · exact ⟨H,hH,pos⟩
  · obtain_dep ⟨p,x,y,place,ct,cu,ex,ey,xy⟩ := sample H hH
    exact (neg p place (ct f s ts) (cu g v uv) x y ex ey xy).elim

/-- 两个相邻原子比较可沿同一个递增赋值复合。 -/
theorem nm_cmp_comp_l {ω κ ℓ U S G X L K B t u v : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (ht : Nm_term_d Z ω ℓ G t) (hu : Nm_term_d Z ω ℓ G u) (hv : Nm_term_d Z ω ℓ G v)
    (left : Nm_cmp_d Z U L t u) (right : Nm_cmp_d Z U K u v)
    (comp : ∀ x y z, Rd_entry_d x y L → Rd_entry_d y z K → Rd_entry_d x z B) : Nm_cmp_d Z U B t v := by
  obtain_dep ⟨H,hH,pr⟩ := left
  obtain_dep ⟨J,hJ,qr⟩ := right
  obtain_dep ⟨C,hC,ch,cj⟩ := measure.ultra.1.2.2.2 H J hH hJ
  apply nm_cmp_of_samples_l Z hw hκ hℓ measure space funs ht hv
  intro A hA
  obtain_dep ⟨D,hD,dc,da⟩ := measure.ultra.1.2.2.2 C A hC hA
  let row : Fin 3 → M.Domain := fun i => [t,u,v].get i
  have valid : ∀ i, Nm_term_d Z ω ℓ G (row i) := Fin.cases ht (Fin.cases hu (Fin.cases hv (fun i => i.elim0)))
  obtain_dep ⟨p,pl,cov,x,val⟩ := nm_joint_eval_l Z hw wκ hκ hℓ measure space funs hD row valid
  have xy := pr.eval_l Z (Bl_place_d.mono_l Z pl (fun z hz => ch z (dc z hz))) (cov 0) (cov 1) (val 0).2 (val 1).2
  have yz := qr.eval_l Z (Bl_place_d.mono_l Z pl (fun z hz => cj z (dc z hz))) (cov 1) (cov 2) (val 1).2 (val 2).2
  exact_pack ⟨p,x 0,x 2,Bl_place_d.mono_l Z pl da,cov 0,cov 2,(val 0).2,(val 2).2,comp _ _ _ xy yz⟩

theorem nm_eval_mem_l {ω ℓ G S X p t x : M.Domain} (funs : M.IsFunctionSpace I G S X)
    (term : Nm_term_d Z ω ℓ G t) (eval : Nm_eval_d p t x) : M.mem x X := by
  obtain_dep ⟨f,s,_,ts,hf,_⟩ := term
  obtain_dep ⟨g,v,b,tv,bx,_⟩ := eval
  have e := (kpair_injective_l M tv ts).1
  exact ((funs g).mp (e.symm ▸ hf)).output_mem_of_pairMember bx

structure Nm_quotient_d (A R E q C T : M.Domain) : Prop where
  equal : Qt_equiv_d A E
  projection : Qt_map_d A E q C
  relation : M.IsSetRelationOn I T C
  membership : ∀ s t a b, Rd_entry_d s a q → Rd_entry_d t b q → (Rd_entry_d a b T ↔ Rd_entry_d s t R)
  wf : Wf_rel_d C T

/-- 取真实等价类的商，无需选代表。商上的成员关系沿原投影双向保持，
所以有限支撑关系的良基性随同一投影下降到商。 -/
theorem nm_quotient_l {ω κ ℓ U S G X A R : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (wf : Wf_rel_d A R) :
    ∃ D E q C T, (∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y) ∧
      (∀ s t, Rd_entry_d s t E ↔ M.mem s A ∧ M.mem t A ∧ Nm_cmp_d Z U D s t) ∧ Nm_quotient_d Z A R E q C T := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨D,_,ids⟩ := fn0_identity_l kp X
  obtain_dep ⟨L,_,mem⟩ := wf_membership_l Z X
  let ρ : Env M 2 := ⟨Fin.cases U (fun _ => D),fun _ => U⟩
  let φ : BinarySchema 2 := {code := closedₛ nm_cmp_m (.bound 2) (.bound 3) (.bound 1) .newest}
  obtain_dep ⟨E,_,graph⟩ := ZF.exists_setRelationOn_of_denote Z I φ ρ A
  have eqv s t : Rd_entry_d s t E ↔ M.mem s A ∧ M.mem t A ∧ Nm_cmp_d Z U D s t :=
    (graph s t).trans (and_congr_right fun _ => and_congr_right fun _ => readₛ nm_cmp_sat_l Z Z.1 ..)
  have comp {L K B t u v : M.Domain} (ht : M.mem t A) (hu : M.mem u A) (hv : M.mem v A) :=
    nm_cmp_comp_l Z hw hκ wκ hℓ measure space funs ((terms _).mp ht) ((terms _).mp hu) ((terms _).mp hv)
      (L := L) (K := K) (B := B)
  have eq : Qt_equiv_d A E := by
    refine ⟨?_,?_,?_⟩
    · intro t ht
      have term := (terms t).mp ht
      have ⟨f,s,_,ts,_⟩ := term
      refine (eqv t t).mpr ⟨ht,ht,κ,measure.ultra.1.2.1,f,s,f,s,ts,ts,fun p _ _ _ x y ex ey => ?_⟩
      exact (ids x y).mpr ⟨nm_eval_mem_l Z funs term ex,nm_eval_unique_l Z space funs term ex ey⟩
    · intro s t st
      obtain_dep ⟨hs,ht,H,hH,f,v,g,w,sv,tw,read⟩ := (eqv s t).mp st
      refine (eqv t s).mpr ⟨ht,hs,H,hH,g,w,f,v,tw,sv,fun p pl ct cs x y ex ey => ?_⟩
      exact (ids x y).mpr ⟨nm_eval_mem_l Z funs ((terms t).mp ht) ex,
        ((ids y x).mp (read p pl cs ct y x ey ex)).2.symm⟩
    · intro s t u st tu
      obtain_dep ⟨hs,ht,st⟩ := (eqv s t).mp st
      obtain_dep ⟨_,hu,tu⟩ := (eqv t u).mp tu
      exact (eqv s u).mpr ⟨hs,hu,comp hs ht hu st tu (fun x y z xy yz =>
        (ids x z).mpr ⟨((ids x y).mp xy).1,((ids x y).mp xy).2.trans ((ids y z).mp yz).2⟩)⟩
  have rel s t : Rd_entry_d s t R ↔ M.mem s A ∧ M.mem t A ∧ Nm_cmp_d Z U L s t := by
    refine (edge s t).trans (and_congr_right fun hs => and_congr_right fun ht => ?_)
    refine exists_congr fun H => and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨f,v,g,w,sv,tw,read⟩
      exact_pack ⟨f,v,g,w,sv,tw,fun p pl cs ct x y ex ey => (mem x y).mpr
        ⟨nm_eval_mem_l Z funs ((terms s).mp hs) ex,nm_eval_mem_l Z funs ((terms t).mp ht) ey,
          read p pl cs ct x y ex ey⟩⟩
    · rintro ⟨f,v,g,w,sv,tw,read⟩
      exact_pack ⟨f,v,g,w,sv,tw,fun p pl cs ct x y ex ey => ((mem x y).mp (read p pl cs ct x y ex ey)).2.2⟩
  have changeEdge {s t u v : M.Domain} (su : Rd_entry_d s u E) (tv : Rd_entry_d t v E)
      (st : Rd_entry_d s t R) : Rd_entry_d u v R := by
    obtain_dep ⟨hu,hs,us⟩ := (eqv u s).mp (eq.symm s u su)
    obtain_dep ⟨ht,hv,tv⟩ := (eqv t v).mp tv
    have ut := comp hu hs ht us ((rel s t).mp st).2.2
      (fun x y z xy yz => ((ids x y).mp xy).2.symm ▸ yz)
    exact (rel u v).mpr ⟨hu,hv,comp hu ht hv ut tv (fun x y z xy yz => ((ids y z).mp yz).2 ▸ xy)⟩
  obtain_dep ⟨q,C,proj⟩ := qt_map_exists_l Z A E
  let η : Env M 2 := ⟨Fin.cases q (fun _ => R),fun _ => q⟩
  let ψ : BinarySchema 2 := {code := closedₛ (.existsE (.existsE (.conj
    (rd_entry0_m (.bound 1) (.bound 3) (.bound 4)) (.conj (rd_entry0_m .newest (.bound 2) (.bound 4))
      (rd_entry0_m (.bound 1) .newest (.bound 5))))))}
  obtain_dep ⟨T,rr,edges⟩ := ZF.exists_setRelationOn_of_denote Z I ψ η C
  have sat a b : ψ.denote η a b ↔ ∃ s t, Rd_entry_d s a q ∧ Rd_entry_d t b q ∧ Rd_entry_d s t R := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  have atoms s t a b (sa : Rd_entry_d s a q) (tb : Rd_entry_d t b q) : Rd_entry_d a b T ↔ Rd_entry_d s t R := by
    refine (edges a b).trans ⟨?_,fun st => ⟨(proj.function.bound_l sa).2,(proj.function.bound_l tb).2,(sat a b).mpr ⟨s,t,sa,tb,st⟩⟩⟩
    rintro ⟨_,_,h⟩
    obtain_dep ⟨u,v,ua,vb,uv⟩ := (sat a b).mp h
    exact changeEdge ((proj.kernel_l Z.1 eq ua sa).mp rfl) ((proj.kernel_l Z.1 eq vb tb).mp rfl) uv
  exact_pack ⟨D,E,q,C,T,ids,eqv,eq,proj,rr,atoms,
    (wf_quotient_l Z proj.function (fun a ha => (proj.range a).mp ha) atoms).mpr wf⟩

end YesMetaZFC.SetTheory.LargeCardinal
