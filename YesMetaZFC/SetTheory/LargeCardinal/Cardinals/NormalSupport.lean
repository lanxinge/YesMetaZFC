import YesMetaZFC.Model.SetTheory.EM.BlueprintLong
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.WoodinExtender
import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure

/-! # 正规测度的任意序数支撑成员关系 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate Nm_term_d / nm_term_m (ω ℓ G t) in M using I :=
  ⟪∃ f s n, kpair0_sat_l(t,f,s) ∧ f ∈ G ∧ n ∈ ω ∧ esp_fn(n,ℓ,s) ∧
    Formula.satisfies_isIncreasingOrdinalSequence_iff(s,n)⟫

set_predicate Nm_eval_d / nm_eval_m (p t x) in M :=
  ⟪∃ f s b, kpair0_sat_l(t,f,s) ∧ esp_entry(b,x,f) ∧
    (∀ i y, esp_entry(i,y,b) ↔ ∃ a, esp_entry(i,a,s) ∧ esp_entry(a,y,p))⟫

set_predicate Nm_cover_d / nm_cover_m (p s) in M :=
  ⟪∀ i a, esp_entry(i,a,s) → ∃ x, esp_entry(a,x,p)⟫

set_predicate Nm_edge_d / nm_edge_m (H t u) in M using Z :=
  ⟪∃ f s g v, kpair0_sat_l(t,f,s) ∧ kpair0_sat_l(u,g,v) ∧ ∀ p,
    Bl_place_d(H,p) → Nm_cover_d(p,s) → Nm_cover_d(p,v) →
    ∀ x y, Nm_eval_d(p,t,x) → Nm_eval_d(p,u,y) → x ∈ y⟫

private set_predicate Nm_seen_d / nm_seen_m (h i a) in M :=
  ⟪∃ t f s j, esp_entry(i,t,h) ∧ kpair0_sat_l(t,f,s) ∧ esp_entry(j,a,s)⟫

private set_predicate Nm_witness_d / nm_witness_m (h i H) in M using Z :=
  ⟪∃ j t u, Formula.satisfies_isSuccessor_iff(j,i) ∧ esp_entry(i,t,h) ∧ esp_entry(j,u,h) ∧ Nm_edge_d(H,u,t)⟫

private set_predicate Nm_label_d / nm_label_m (n ℓ f a t) in M :=
  ⟪∃ s, kpair0_sat_l(t,f,s) ∧ esp_fn(n,ℓ,s) ∧ rs_const_sat_l(n,a,s)⟫

/-- 每个代表只需在自身支撑的元数上有值。 -/
def Nm_arity_d (ω κ ℓ X t : M.Domain) : Prop :=
  ∃ f s n, KPair_d M t f s ∧ M.mem n ω ∧ Fn0_d n ℓ s ∧
    ∀ b, Fn0_d n κ b → ∃ x, M.mem x X ∧ Rd_entry_d b x f

theorem Nm_term_d.arity_l {ω κ ℓ G S X t : M.Domain} (term : Nm_term_d Z ω ℓ G t)
    (space : Fseq_space_d I ω κ S) (funs : ∀ f, M.mem f G → M.IsSetFunctionFromTo I f S X) :
    Nm_arity_d ω κ ℓ X t := by
  obtain_dep ⟨f,s,n,ts,hf,hn,fs,_⟩ := term
  exact ⟨f,s,n,ts,hn,fs,fun b fb => (funs f hf).2.2 b
    ((space b).mpr ⟨n,hn,fn0_function_l (ZF.modelsKP Z) fb⟩)⟩

private theorem nm_eval_arity_l {ω κ ℓ X A H p t : M.Domain}
    (term : Nm_arity_d ω κ ℓ X t) (hκ : M.MemberSubset H κ)
    (fp : M.IsSetFunctionFromTo I p A H) (cover : ∀ f s, KPair_d M t f s → Nm_cover_d p s) :
    ∃ x, M.mem x X ∧ Nm_eval_d p t x := by
  obtain_dep ⟨f,s,n,ts,_,fs,total⟩ := term
  have fs := fn0_function_l (ZF.modelsKP Z) fs
  have cov := cover f s ts
  have fs' : M.IsSetFunctionFromTo I s n A := ⟨fs.1,fs.2.1,fun i hi => by
    obtain_dep ⟨a,_,ia⟩ := fs.2.2 i hi
    obtain_dep ⟨y,ay⟩ := cov i a ia
    exact ⟨a,fp.input_mem_of_pairMember ay,ia⟩⟩
  obtain_dep ⟨b,fb,eq⟩ := ZF.exists_compositionFunction Z I fs' (fp.mono_target_l I hκ)
  obtain_dep ⟨x,hx,bx⟩ := total b (fn0_of_function_l (ZF.modelsKP Z) fb)
  exact_pack ⟨x,hx,f,s,b,ts,bx,fun i y => (eq i y).trans
    ⟨And.right,fun h => ⟨fs.input_mem_of_pairMember h.choose_spec.1,h⟩⟩⟩

theorem nm_eval_l {ω κ ℓ G S X A H p t : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (term : Nm_term_d Z ω ℓ G t) (hκ : M.MemberSubset H κ)
    (fp : M.IsSetFunctionFromTo I p A H) (cover : ∀ f s, KPair_d M t f s → Nm_cover_d p s) :
    ∃ x, M.mem x X ∧ Nm_eval_d p t x :=
  nm_eval_arity_l Z (term.arity_l Z space (fun f => (funs f).mp)) hκ fp cover

/-- 同一支撑上的两个赋值给出同一函数自变量。 -/
theorem Nm_eval_d.change_l {p q t f s x : M.Domain} (h : Nm_eval_d p t x)
    (ts : KPair_d M t f s)
    (agree : ∀ i a, Rd_entry_d i a s → ∀ b, Rd_entry_d a b p ↔ Rd_entry_d a b q) :
    Nm_eval_d q t x := by
  obtain_dep ⟨g,v,c,tv,cx,eq⟩ := h
  obtain ⟨rfl,rfl⟩ := kpair_injective_l M tv ts
  exact_pack ⟨g,v,c,tv,cx,fun i b => (eq i b).trans
    (exists_congr fun a => and_congr_right fun ia => agree i a ia b)⟩

theorem nm_eval_unique_l {ω κ ℓ G S X p t x y : M.Domain}
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (term : Nm_term_d Z ω ℓ G t) (hx : Nm_eval_d p t x) (hy : Nm_eval_d p t y) : x = y := by
  obtain_dep ⟨f,s,_,ts,hf,_⟩ := term
  obtain_dep ⟨g,v,b,tv,bx,eq⟩ := hx
  obtain_dep ⟨g',v',c,tv',cy,eq'⟩ := hy
  obtain_dep ⟨ef,es⟩ := kpair_injective_l M tv ts
  obtain_dep ⟨ef',es'⟩ := kpair_injective_l M tv' ts
  subst g v g' v'
  have h := (funs f).mp hf
  obtain_dep ⟨_,_,fb⟩ := (space b).mp (h.input_mem_of_pairMember bx)
  obtain_dep ⟨_,_,fc⟩ := (space c).mp (h.input_mem_of_pairMember cy)
  have e := fb.1.1.eq_of_pairMember_iff Z.1 fc.1.1 (fun i a => (eq i a).trans (eq' i a).symm)
  exact h.1.2 b x y bx (e.symm ▸ cy)

/-- 第一个坐标的实际投影，空列的取值用同一个已给定点补齐。 -/
theorem nm_first_coordinate_l {ω κ S X o : M.Domain}
    (space : Fseq_space_d I ω κ S) (subX : M.MemberSubset κ X) (oκ : M.mem o κ) :
    ∃ f, M.IsSetFunctionFromTo I f S X ∧ ∀ b x, Rd_entry_d b x f ↔
      M.mem b S ∧ (Rd_entry_d o x b ∨ ((¬ ∃ y, Rd_entry_d o y b) ∧ x = o)) := by
  let ρ : Env M 1 := ⟨fun _ => o,fun _ => o⟩
  let φ : BinarySchema 1 := {code := closedₛ (.disj (rd_entry0_m (.bound 2) .newest (.bound 1))
    (.conj (.neg (.existsE (rd_entry0_m (.bound 3) .newest (.bound 2)))) (Formula.extensionalEq .newest (.bound 2))))}
  have read b x : φ.denote ρ b x ↔ Rd_entry_d o x b ∨ ((¬ ∃ y, Rd_entry_d o y b) ∧ x = o) := by
    simp only [φ,schema_eval,Formula.satisfies_disj_iff,Formula.satisfies_conj_iff,Formula.satisfies_neg_iff,
      Formula.satisfies_exists_iff,rd_entry0_sat_l Z.1,Formula.satisfies_extensionalEq_iff_eq Z.1]
    rfl
  have seq b (hb : M.mem b S) := (space b).mp hb
  obtain_dep ⟨f,ff,graph⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := S) (target := X) (by
    intro b _
    classical
    by_cases h : ∃ x, Rd_entry_d o x b
    · exact h.imp fun x ox => (read b x).mpr (Or.inl ox)
    · exact ⟨o,(read b o).mpr (Or.inr ⟨h,rfl⟩)⟩) (by
    intro b hb x y hx hy
    obtain_dep ⟨_,_,fn⟩ := seq b hb
    rcases (read b x).mp hx with hx | hx <;> rcases (read b y).mp hy with hy | hy
    · exact fn.1.2 o x y hx hy
    · exact (hy.1 ⟨x,hx⟩).elim
    · exact (hx.1 ⟨y,hy⟩).elim
    · exact hx.2.trans hy.2.symm) (by
    intro b x hb hx
    obtain_dep ⟨_,_,fn⟩ := seq b hb
    rcases (read b x).mp hx with hx | hx
    · exact subX x (fn.output_mem_of_pairMember hx)
    · exact hx.2.symm ▸ subX o oκ)
  exact ⟨f,ff,fun b x => (graph b x).trans (and_congr_right fun _ => read b x)⟩

theorem nm_edge_relation_l {U A : M.Domain} :
    ∃ R, ∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u := by
  let ξ : Env M 1 := ⟨fun _ => U,fun _ => U⟩
  let ψ : BinarySchema 1 := {code := closedₛ Formula.existsMem (.bound 2) (nm_edge_m .newest (.bound 2) (.bound 1))}
  obtain_dep ⟨R,_,raw⟩ := ZF.exists_setRelationOn_of_denote Z I ψ ξ A
  refine ⟨R,fun t u => (raw t u).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)⟩
  simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff]
  exact exists_congr fun H => and_congr_right fun _ => (nm_edge_sat_l Z Z.1 _ _ _ _)

/-- 以给定函数族与大集族形成有限支撑项和实际的背景成员关系。 -/
theorem nm_support_edges_l {ω ℓ U G : M.Domain} (hw : M.IsOmega ω) :
    ∃ A R, (∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t) ∧
      ∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨W,words⟩ := ZF.fseq_space_exists_l I Z hw ℓ
  obtain ⟨A₀,pool⟩ := ZF.exists_cartesianProduct Z I G W
  let ρ : Env M 3 := ⟨fun i => [ω,ℓ,G].get i,fun _ => ω⟩
  let φ : UnarySchema 3 := {code := closedₛ nm_term_m (.bound 1) (.bound 2) (.bound 3) .newest}
  have read t : φ.denote ρ t ↔ Nm_term_d Z ω ℓ G t := readₛ nm_term_sat_l Z Z.1 ..
  obtain_dep ⟨A,set⟩ := ZF.separation_exists_d Z φ ρ A₀
  have terms t : M.mem t A ↔ Nm_term_d Z ω ℓ G t := by
    refine (set t).trans ⟨fun h => (read t).mp h.2,fun h => ⟨?_,(read t).mpr h⟩⟩
    obtain_dep ⟨f,s,n,ts,hf,hn,fs,_⟩ := h
    exact (pool t).mpr ⟨f,hf,s,(words s).mpr ⟨n,hn,fn0_function_l kp fs⟩,ts⟩
  obtain_dep ⟨R,edge⟩ := nm_edge_relation_l Z (A := A) (U := U)
  exact ⟨A,R,terms,edge⟩

end YesMetaZFC.SetTheory.LargeCardinal

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {𝒞 : OrderedPairConvention} (J : 𝒞.Interpretation M) in
/-- 只需可数多个大集的公共部分容纳一条不可数的递增序列。
    临界点本身在背景中可以不是基数。 -/
def Nm_sample_d (ω κ U : M.Domain) : Prop :=
  ∀ F, Fn0_d ω U F → ∃ H τ e, M.MemberSubset H κ ∧ M.IsCardinal J τ ∧ M.mem ω τ ∧
    M.IsSetFunctionFromTo J e τ H ∧ M.IsIncreasingOrdinalSequence J e τ ∧
    ∀ i B, Rd_entry_d i B F → M.MemberSubset H B

/-- 边的共同大集能安放可数支撑时，整条下降列可同时送回背景成员关系。 -/
theorem nm_support_relation_wf_l {ω κ ℓ U X A R : M.Domain}
    (hw : M.IsOmega ω) (oℓ : M.IsOrdinal ℓ)
    (terms : ∀ t, M.mem t A → Nm_arity_d ω κ ℓ X t)
    (edge : ∀ t u, Rd_entry_d t u R → ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (sample : Nm_sample_d I ω κ U) : Wf_rel_d A R := by
  let kp := ZF.modelsKP Z
  apply wf_of_no_desc_l Z (ZFC.dc_l I hZFC hw)
  intro h hh down
  let η : Env M 1 := ⟨fun _ => h,fun _ => h⟩
  let χ : BinarySchema 1 := {code := closedₛ nm_witness_m (.bound 2) (.bound 1) .newest}
  have wit i H : χ.denote η i H ↔ Nm_witness_d Z h i H := readₛ nm_witness_sat_l Z Z.1 ..
  obtain_dep ⟨F,fn,select⟩ := ZFC.uniformize_formula_l I hZFC χ η (X := ω) (Y := U) (by
    intro i hi
    obtain_dep ⟨j,ij,hj⟩ := hw.1.2 i hi
    obtain_dep ⟨t,_,it⟩ := hh.2.1 i hi
    obtain_dep ⟨u,_,ju⟩ := hh.2.1 j hj
    obtain_dep ⟨H,hH,edge⟩ := edge u t (down i j t u ij it ju)
    exact ⟨H,hH,(wit i H).mpr ⟨j,t,u,ij,it,ju,edge⟩⟩)
  obtain_dep ⟨H,τ,e,hH,card,wκ,eH,inc,meet⟩ := sample F (fn0_of_function_l kp fn)
  let θ : Env M 2 := ⟨Fin.cases h (fun _ => ω),fun _ => h⟩
  let ζ : UnarySchema 2 := {code := closedₛ Formula.existsMem (.bound 2) (nm_seen_m (.bound 2) .newest (.bound 1))}
  obtain ⟨A₁,labels⟩ := ZF.separation_exists_d Z ζ θ ℓ
  have label a : M.mem a A₁ ↔ M.mem a ℓ ∧ ∃ i, M.mem i ω ∧ Nm_seen_d h i a := by
    refine (labels a).trans (and_congr_right fun _ => ?_)
    simp only [ζ,schema_eval,Formula.satisfies_existsMem_iff,nm_seen_sat_l Z.1]
    rfl
  let β : BinarySchema 1 := {code := closedₛ nm_seen_m (.bound 2) (.bound 1) .newest}
  have see i a : β.denote η i a ↔ Nm_seen_d h i a := readₛ nm_seen_sat_l Z.1 ..
  have cnt : M.CardinalLessOrEqual I A₁ ω := by
    apply ZFC.countable_cover_l I hZFC hw β η (ZF.exists_inclusionInjection Z I (fun _ h => h))
    · intro i hi D hD
      obtain_dep ⟨t,ht,it⟩ := hh.2.1 i hi
      obtain_dep ⟨f,s,n,ts,hn,fs,_⟩ := terms t ht
      have fs := fn0_function_l kp fs
      have range a : M.mem a D ↔ ∃ j, Rd_entry_d j a s := by
        constructor
        · intro ha
          obtain_dep ⟨u,g,v,j,iu,uv,ja⟩ := (see i a).mp ((hD a).mp ha).2
          have eu := (fn0_function_l kp hh).1.2 i u t iu it
          subst u
          exact ⟨j,(kpair_injective_l M uv ts).2 ▸ ja⟩
        · rintro ⟨j,ja⟩
          have h : Nm_seen_d h i a := ⟨t,f,s,j,it,ts,ja⟩
          exact (hD a).mpr ⟨(label a).mpr ⟨fs.output_mem_of_pairMember ja,i,hi,h⟩,(see i a).mpr h⟩
      have fd : M.IsSetFunctionFromTo I s n D := ⟨fs.1,fs.2.1,fun j hj =>
        (fs.2.2 j hj).imp fun a ha => ⟨(range a).mpr ⟨j,ha.2⟩,ha.2⟩⟩
      obtain ⟨g,gg⟩ := ZFC.surjection_bound_l I hZFC fd (fun a ha => by
        obtain_dep ⟨j,ja⟩ := (range a).mp ha
        exact ⟨j,fs.input_mem_of_pairMember ja,ja⟩)
      exact ⟨g,⟨gg.1.mono_target_l I (hw.transitive kp n hn),gg.2⟩⟩
    · intro a ha
      obtain_dep ⟨_,i,hi,seen⟩ := (label a).mp ha
      exact ⟨i,hi,(see i a).mpr seen⟩
  obtain_dep ⟨p,fp,place⟩ := bl_place_exists_l hZFC card.1 wκ card oℓ (fun a ha => ((label a).mp ha).1) cnt eH inc
  have cover {i t f s} (it : Rd_entry_d i t h) (ts : KPair_d M t f s) : Nm_cover_d p s := by
    obtain_dep ⟨g,v,n,tv,_,fs,_⟩ := terms t (hh.bound_l it).2
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tv ts
    intro j a ja
    obtain_dep ⟨x,_,ax⟩ := fp.2.2 a ((label a).mpr
      ⟨(fn0_function_l kp fs).output_mem_of_pairMember ja,i,(hh.bound_l it).1,t,g,v,j,it,tv,ja⟩)
    exact ⟨x,ax⟩
  let γ : Env M 2 := ⟨Fin.cases h (fun _ => p),fun _ => p⟩
  let ε : BinarySchema 2 := {code := closedₛ (.existsE (.conj (rd_entry0_m (.bound 2) .newest (.bound 3))
    (nm_eval_m (.bound 4) .newest (.bound 1))))}
  have ev i x : ε.denote γ i x ↔ ∃ t, Rd_entry_d i t h ∧ Nm_eval_d p t x := by
    simp only [ε,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1,nm_eval_sat_l Z.1]
    rfl
  have total i (hi : M.mem i ω) : ∃ x, M.mem x X ∧ ε.denote γ i x := by
    obtain_dep ⟨t,ht,it⟩ := hh.2.1 i hi
    obtain_dep ⟨x,hx,ex⟩ := nm_eval_arity_l Z (terms t ht) hH fp
      (fun _ _ ts => cover it ts)
    exact ⟨x,hx,(ev i x).mpr ⟨t,it,ex⟩⟩
  obtain_dep ⟨g,fg,vals⟩ := ZFC.uniformize_formula_l I hZFC ε γ total
  obtain_dep ⟨Q,wf,mem⟩ := wf_membership_l Z X
  apply wf_no_desc_l Z hw wf (fn0_of_function_l kp fg)
  intro i j x y ij ix jy
  obtain_dep ⟨t,it,ex⟩ := (ev i x).mp (vals i x ix)
  obtain_dep ⟨u,ju,ey⟩ := (ev j y).mp (vals j y jy)
  obtain_dep ⟨H',_,iH⟩ := fn.2.2 i (hh.bound_l it).1
  obtain_dep ⟨j',t',u',ij',it',ju',e⟩ := (wit i H').mp (select i H' iH)
  have ej := ij'.eq Z.1 ij
  subst j'
  have et := (fn0_function_l kp hh).1.2 i t' t it' it
  have eu := (fn0_function_l kp hh).1.2 j u' u ju' ju
  subst t' u'
  have sub := meet i H' iH
  obtain_dep ⟨_,v,_,s,uv,ts,eval⟩ := e
  exact (mem y x).mpr ⟨fg.output_mem_of_pairMember jy,fg.output_mem_of_pairMember ix,
    eval p ⟨⟨A₁,fp.mono_target_l I sub⟩,place.2⟩ (cover ju uv) (cover it ts) y x ey ex⟩

/-- 任意序数长的有限支撑成员关系是良基的。 -/
theorem nm_support_wf_l {ω κ ℓ U X : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal I κ) (wκ : M.mem ω κ) (oℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) :
    ∃ S G A R, Fseq_space_d I ω κ S ∧ M.IsFunctionSpace I G S X ∧
      (∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t) ∧
      (∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u) ∧
      Wf_rel_d A R := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw κ
  obtain_dep ⟨G,funs⟩ := ZF.exists_functionSpace Z I S X
  obtain_dep ⟨A,R,terms,edge⟩ := nm_support_edges_l Z (ℓ := ℓ) (U := U) (G := G) hw
  refine_pack ⟨S,G,A,R,space,funs,terms,edge,nm_support_relation_wf_l hZFC hw oℓ
    (fun t ht => ((terms t).mp ht).arity_l Z space (fun f => (funs f).mp))
    (fun t u h => ((edge t u).mp h).2.2) ?_⟩
  intro F fn
  obtain_dep ⟨H,hH,meet⟩ := measure.complete ω wκ F fn
  obtain_dep ⟨e,bj,inc⟩ := nm_large_enumeration_l I Z card.1 measure.ultra measure.nonprincipal measure.complete hH
  exact ⟨H,κ,e,measure.ultra.1.1 H hH,card,wκ,bj.1.1,inc,fun i B ib x hx =>
    ((meet x).mp hx).2 i (fn.bound_l ib).1 B (fn.bound_l ib).2 ib⟩

noncomputable def Nm_support_height_d (ω κ ℓ U X : M.Domain) : Prop :=
    ∃ S G A R e θ r, Fseq_space_d I ω κ S ∧ M.IsFunctionSpace I G S X ∧
      (∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t) ∧
      (∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u) ∧
      Wf_rel_d A R ∧ M.IsSetFunctionFromTo I e ℓ A ∧ M.IsOrdinal θ ∧ M.IsSetFunctionFromTo I r A θ ∧
      (∀ t u x y, Rd_entry_d t u R → Rd_entry_d t x r → Rd_entry_d u y r → M.mem x y) ∧
      (∀ a b x y, M.mem a b → Rd_entry_d a x e → Rd_entry_d b y e → Rd_entry_d x y R) ∧
      (∀ a t p x, Rd_entry_d a t e → Nm_eval_d p t x → M.IsOrdinal x) ∧ M.MemberSubset ℓ θ

/-- 单坐标投影项按支撑序数严格上升。对任意指定长度，返回实际项图、
良基成员关系及其秩图。 -/
theorem nm_support_height_l {ω κ ℓ U X : M.Domain}
    (hw : M.IsOmega ω) (card : M.IsCardinal I κ) (wκ : M.mem ω κ) (oℓ : M.IsOrdinal ℓ)
    (measure : Nm_measure_d κ U) (subX : M.MemberSubset κ X) : Nm_support_height_d hZFC ω κ ℓ U X := by
  let kp := ZF.modelsKP Z
  obtain_dep ⟨S,G,A,R,space,funs,terms,edge,wf⟩ := nm_support_wf_l hZFC hw card wκ oℓ measure
  obtain_dep ⟨o,zero,ho⟩ := hw.1.1
  obtain_dep ⟨n,succ,hn⟩ := hw.1.2 o ho
  have oκ := card.1.transitive ω wκ o ho
  obtain_dep ⟨f,ff,graph⟩ := nm_first_coordinate_l Z space subX oκ
  have seq b (hb : M.mem b S) := (space b).mp hb
  have fG := (funs f).mpr ff
  have one i (hi : M.mem i n) : i = o := by
    rcases (succ i).mp hi with h | h
    · exact (zero i h).elim
    · exact Z.1.eq_of_same_members i o h
  let η : Env M 3 := ⟨fun i => [n,ℓ,f].get i,fun _ => n⟩
  let ψ : BinarySchema 3 := {code := closedₛ nm_label_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest}
  have lab a t : ψ.denote η a t ↔ Nm_label_d n ℓ f a t := readₛ nm_label_sat_l Z.1 ..
  obtain_dep ⟨e,ef,labs⟩ := ZF.exists_setFunctionFromTo_of_denote Z I ψ η (source := ℓ) (target := A) (by
    intro a ha
    obtain_dep ⟨s,fs,rs⟩ := ZF.exists_constantFunction Z I (source := n) ha
    obtain_dep ⟨t,ts⟩ := (I).total f s
    exact ⟨t,(lab a t).mpr ⟨s,ts,fn0_of_function_l kp fs,fun i hi => (rs i a).mpr ⟨hi,rfl⟩⟩⟩) (by
    intro a _ t u ht hu
    obtain_dep ⟨s,ts,fs,as⟩ := (lab a t).mp ht
    obtain_dep ⟨v,uv,fv,av⟩ := (lab a u).mp hu
    have eq := rs_const_unique_l Z.1 fs fv as av
    subst v
    exact kpair_unique_l M Z.1 ts uv) (by
    intro a t _ ht
    obtain_dep ⟨s,ts,fs,_⟩ := (lab a t).mp ht
    refine (terms t).mpr ⟨f,s,n,ts,fG,hn,fs,⟨⟨⟨hw.members_areOrdinals kp n hn,
      (fn0_function_l kp fs).1,(fn0_function_l kp fs).2.1⟩,
      fun _ _ _ ib => oℓ.mem (fs.bound_l ib).2⟩,?_⟩⟩
    intro i hi j hj ij _ _ _ _
    simp only [one i hi,one j hj] at ij
    exact (zero o ij).elim)
  have inc a b t u (ab : M.mem a b) (at₀ : Rd_entry_d a t e) (bu : Rd_entry_d b u e) : Rd_entry_d t u R := by
    obtain_dep ⟨s,ts,fs,as⟩ := (lab a t).mp ((labs a t).mp at₀).2
    obtain_dep ⟨v,uv,fv,bv⟩ := (lab b u).mp ((labs b u).mp bu).2
    refine (edge t u).mpr ⟨ef.output_mem_of_pairMember at₀,ef.output_mem_of_pairMember bu,κ,
      measure.ultra.1.2.1,f,s,f,v,ts,uv,?_⟩
    intro p place sc vc x y ex ey
    obtain ⟨p₀,op⟩ := sc o a (as o succ.predecessor_mem)
    obtain ⟨p₁,oq⟩ := vc o b (bv o succ.predecessor_mem)
    have value {t s a x z} (ts : KPair_d M t f s) (sa : Rd_entry_d o a s) (az : Rd_entry_d a z p)
        (ev : Nm_eval_d p t x) : x = z := by
      obtain_dep ⟨f',s',r,tr,rx,spec⟩ := ev
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ts tr
      have rz := (spec o z).mpr ⟨a,sa,az⟩
      obtain_dep ⟨_,_,fr⟩ := seq r (ff.input_mem_of_pairMember rx)
      exact ((graph r x).mp rx).2.elim
        (fun ra => fr.1.2 o x z ra rz)
        (fun h => (h.1 ⟨z,rz⟩).elim)
    exact value ts (as o succ.predecessor_mem) op ex |>.symm ▸
      (value uv (bv o succ.predecessor_mem) oq ey).symm ▸ place.2 a b p₀ p₁ ab op oq
  obtain_dep ⟨Y,k,kf,kr,_,tr⟩ := wc_collapse_l kp (ZF.separates_l Z) wf
  obtain_dep ⟨θ,v,ord,vf,_,ranks⟩ := ZF.rk_image_l I Z tr
  obtain_dep ⟨r,rf,values⟩ := ZF.exists_compositionFunction Z I (fn0_function_l kp kf) vf
  have up t u x y (tu : Rd_entry_d t u R) (tx : Rd_entry_d t x r) (uy : Rd_entry_d u y r) : M.mem x y := by
    obtain_dep ⟨ht,b,tb,bx⟩ := (values t x).mp tx
    obtain_dep ⟨_,c,uc,cy⟩ := (values u y).mp uy
    exact ZF.rk_member_l I Z ((ranks b x).mp bx).2 ((ranks c y).mp cy).2
      (((kr.2 u c uc).2.2 b).mpr ⟨t,ht,tu,tb⟩)
  obtain_dep ⟨g,gf,rg⟩ := ZF.exists_compositionFunction Z I ef rf
  have below := nm_no_drop_l I Z oℓ gf (fun a b x y ab ax by₀ => by
    obtain_dep ⟨_,t,at₀,tx⟩ := (rg a x).mp ax
    obtain_dep ⟨_,u,bu,uy⟩ := (rg b y).mp by₀
    exact up t u x y (inc a b t u ab at₀ bu) tx uy)
  have value a t p x (at₀ : Rd_entry_d a t e) (ex : Nm_eval_d p t x) : M.IsOrdinal x := by
    obtain_dep ⟨s,ts,_,_⟩ := (lab a t).mp ((labs a t).mp at₀).2
    obtain_dep ⟨g,v,b,tv,bx,_⟩ := ex
    obtain_dep ⟨eq,_⟩ := kpair_injective_l M tv ts
    subst g
    rcases (graph b x).mp bx |>.2 with ox | he
    · obtain_dep ⟨_,_,fb⟩ := seq b (ff.input_mem_of_pairMember bx)
      exact card.1.mem (fb.output_mem_of_pairMember ox)
    · exact he.2.symm ▸ hw.members_areOrdinals kp o ho
  refine_pack ⟨S,G,A,R,e,θ,r,space,funs,terms,edge,wf,ef,ord,rf,up,inc,value,fun a ha => ?_⟩
  obtain_dep ⟨x,hx,ax⟩ := gf.2.2 a ha
  rcases (oℓ.mem ha).trichotomy Z.1 (ord.mem hx) (KP.difference_exists_d kp) (KP.intersection_exists_d kp a x) with eq | lt | gt
  · exact (Z.1.eq_of_same_members a x eq).symm ▸ hx
  · balance [ord.transitive]
  · exact (below a x ax gt).elim

end YesMetaZFC.SetTheory.LargeCardinal
