import YesMetaZFC.SetTheory.Stationary.CaptureStep
import YesMetaZFC.SetTheory.Stationary.CaptureUnion
import YesMetaZFC.SetTheory.RelationChain
import YesMetaZFC.Model.SetTheory.Internal.ClosureLetters

/-! # 同一秩界上的实际可数捕获链 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}}

variable (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l zC))

/-- 从固定秩窗的真实反射表逐轮读取任务，沿内部 ω 构造端延伸链。
    直到最终并壳，每轮已出现的低秩集合均保留原来的交迹。 -/
theorem ct_fixed_capture_l {ω κ K U T D E F χ H X c₀ R₀ u C Q L S G : M.Domain}
    (hw : M.IsOmega ω) (limit : M.IsLimitOrdinal κ) (rank : V_d I κ K) (pow : M.IsPowerSetOf U K)
    (low : Smem_d I c₀ U R₀) (skolem : Ssk_d I ω c₀ U u C Q L S G)
    (ed : M.IsSetFunctionFromTo I D ω U) (ff : M.IsSetFunctionFromTo I F ω E)
    (table : ∀ n e f, Rd_entry_d n e D → Rd_entry_d n f F →
      M.IsSetFunctionFromTo I f T U ∧ M.MemberSubset e K ∧
      ∀ Y, Bh_elem_d I ω U Y → M.CardinalLessOrEqual I Y ω → M.mem κ Y → M.mem e Y →
        Fs_closed_d I ω f Y → Bh_extension_d I ω κ K U e Y)
    (regular : M.IsRegularCardinal I χ) (above : M.mem ω χ) (hH : H_d I χ H)
    (elementary : Bh_elem_d I ω H X) (count : M.CardinalLessOrEqual I X ω)
    (inside : ∀ i : Fin 7, M.mem ([ω,κ,K,D,F,L,G].get i) X) :
    ∃ Y, Bh_elem_d I ω H Y ∧ M.CardinalLessOrEqual I Y ω ∧ Ch_keep_d K X Y ∧
      ∀ n e, Rd_entry_d n e D → Ch_capture_d e Y := by
  let p : Fin 7 → M.Domain := fun i => [ω,κ,K,D,F,L,G].get i
  obtain_dep ⟨B,_,memB⟩ := ZF.finite_params_l I Z hw p
  have bX : M.MemberSubset B X := fun x hx => by
    obtain ⟨i,rfl⟩ := (memB x).mp hx
    exact inside i
  obtain_dep ⟨P,hP⟩ := ZF.exists_powerSet Z H
  let σ : Env M 3 := ⟨fun i => [ω,H,B].get i,fun _ => H⟩
  let ψ : UnarySchema 3 := {
    code := closedₛ .conj (bh_elem_m (𝒞 := kpair_convention_l) (.bound 1) (.bound 2) .newest)
      (.conj (Formula.cardinalLessOrEqual kpair_convention_l .newest (.bound 1)) (Formula.subset (.bound 3) .newest)) }
  have sat y : ψ.denote σ y ↔ Bh_elem_d I ω H y ∧ M.CardinalLessOrEqual I y ω ∧ M.MemberSubset B y := by
    simp only [ψ,schema_eval,Formula.satisfies_conj_iff,bh_elem_sat_l I Z.1,
      Formula.satisfies_cardinalLessOrEqual_iff I Z.1,Formula.satisfies_subset_iff]
    rfl
  obtain_dep ⟨A,sep⟩ := ZF.separation_exists_d Z ψ σ P
  have state y : M.mem y A ↔ Bh_elem_d I ω H y ∧ M.CardinalLessOrEqual I y ω ∧ M.MemberSubset B y :=
    (sep y).trans ((and_congr_right fun _ => sat y).trans ⟨And.right,fun h => ⟨(hP y).mpr (h.1.subset_l I),h⟩⟩)
  have advance n x (hn : M.mem n ω) (hx : M.mem x A) : ∃ y e, M.mem y A ∧ Rd_entry_d n e D ∧
      Ch_keep_d K x y ∧ Ch_capture_d e y := by
    obtain_dep ⟨⟨c,R,d,S',model,sub,elem⟩,small,params⟩ := (state x).mp hx
    have inX i := params (p i) ((memB (p i)).mpr ⟨i,rfl⟩)
    have hnX := mh_natural_mem_l zC hw regular above hH model sub elem hn
    obtain_dep ⟨e,_,en⟩ := ed.2.2 n hn
    obtain_dep ⟨f,_,fn⟩ := ff.2.2 n hn
    have ht := ZF.h_transitive_l I Z hH
    have eX := mh_function_value_mem_l Z hw ht model sub elem (inX 3) hnX (fn0_of_function_l (ZF.modelsKP Z) ed) en
    have fX := mh_function_value_mem_l Z hw ht model sub elem (inX 4) hnX (fn0_of_function_l (ZF.modelsKP Z) ff) fn
    obtain_dep ⟨f₀,subE,good⟩ := table n e f en fn
    obtain_dep ⟨y,c',T',sy,ey,xy,small',capture,keep⟩ := cp_club_step_l zC hw regular above hH model sub elem
      limit rank pow low skolem f₀ subE good (inX 0) (inX 1) (inX 2) eX fX (inX 5) (inX 6) small
    exact_pack ⟨y,e,(state y).mpr ⟨⟨c,R,c',T',model,sy,ey⟩,small',fun a ha => xy a (params a ha)⟩,en,⟨xy,keep⟩,capture⟩
  obtain_dep ⟨J,prod⟩ := ZF.exists_cartesianProduct Z I ω A
  let step : BinarySchema 2 := { code := closedₛ set[4] ⟪∃ n j x y e,
    ⌜kpair0_m⌝ₚ(⌜(.bound 1 : Term 4)⌝ₛ,n,x) ∧ ⌜kpair0_m⌝ₚ(⌜(.newest : Term 4)⌝ₛ,j,y) ∧
    ⌜KP.succ0_m⌝ₚ(j,n) ∧ ⌜ch_keep_m⌝ₚ(⌜(.bound 2 : Term 4)⌝ₛ,x,y) ∧
    ⌜rd_entry0_m⌝ₚ(n,e,⌜(.bound 3 : Term 4)⌝ₛ) ∧ ⌜ch_capture_m⌝ₚ(e,y)⟫ }
  let τ : Env M 2 := ⟨Fin.cases K (fun _ => D),fun _ => H⟩
  have read r s : step.denote τ r s ↔ ∃ n j x y e, KPair_d M r n x ∧ KPair_d M s j y ∧
      M.SuccessorOf j n ∧ Ch_keep_d K x y ∧ Rd_entry_d n e D ∧ Ch_capture_d e y := by
    simp only [step,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l Z.1,KP.succ0_sat_l Z.1,ch_keep_sat_l,rd_entry0_sat_l Z.1,ch_capture_sat_l,
      Definitional.Term.eval_weaken]
    rfl
  obtain_dep ⟨N,hN,move⟩ := ZFC.uniformize_formula_l I zC step τ (X := J) (Y := J) (by
    intro r hr
    obtain_dep ⟨n,hn,x,hx,pair⟩ := (prod r).mp hr
    obtain_dep ⟨j,nj,hj⟩ := hw.1.2 n hn
    obtain_dep ⟨y,e,hy,ne,keep,cap⟩ := advance n x hn hx
    obtain_dep ⟨s,ps⟩ := (I).total j y
    exact ⟨s,(prod s).mpr ⟨j,hj,y,hy,ps⟩,(read r s).mpr ⟨n,j,x,y,e,pair,ps,nj,keep,ne,cap⟩⟩)
  obtain_dep ⟨o,empty,ho⟩ := hw.1.1
  obtain ⟨r₀,root⟩ := (I).total o X
  obtain_dep ⟨g,hg,zero,next⟩ := ZFC.iterate_l I Z hw hN ((prod r₀).mpr ⟨o,ho,X,(state X).mpr ⟨elementary,count,bX⟩,root⟩)
  let test : UnarySchema 1 := { code := closedₛ set[2] ⟪∃ r x,
    ⌜rd_entry0_m⌝ₚ(⌜(.newest : Term 2)⌝ₛ,r,⌜(.bound 1 : Term 2)⌝ₛ) ∧
    ⌜kpair0_m⌝ₚ(r,⌜(.newest : Term 2)⌝ₛ,x)⟫ }
  let ν : Env M 1 := ⟨fun _ => g,fun _ => g⟩
  have index : ∀ i, M.mem i ω → ∃ r x, Rd_entry_d i r g ∧ KPair_d M r i x := by
    apply hw.induction
    · have eq j : test.denote ν j ↔ ∃ r x, Rd_entry_d j r g ∧ KPair_d M r j x := by
        simp only [test,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
          rd_entry0_sat_l Z.1,kpair0_sat_l Z.1,Definitional.Term.eval_weaken]
        rfl
      obtain_dep ⟨B,sep⟩ := ZF.separation_exists_d Z test ν ω
      exact ⟨B,fun i => (sep i).trans (and_congr_right fun _ => eq i)⟩
    · intro e empty'
      have eq := Z.1.eq_of_same_members o e fun y => ⟨fun h => (empty y h).elim,fun h => (empty' y h).elim⟩
      subst e
      exact ⟨r₀,X,zero o empty,root⟩
    · intro i hi ih j succ
      obtain_dep ⟨r,x,ir,pr⟩ := ih
      obtain_dep ⟨s,_,js⟩ := hg.2.2 j (by
        obtain_dep ⟨k,hk,hwk⟩ := hw.1.2 i hi
        exact (hk.eq Z.1 succ) ▸ hwk)
      obtain_dep ⟨n,k,x',y,e,rp,sp,nk,_,_,_⟩ := (read r s).mp (move r s (next i j r s succ ir js))
      obtain ⟨rfl,_⟩ := kpair_injective_l M rp pr
      exact ⟨s,y,js,(nk.eq Z.1 succ) ▸ sp⟩
  obtain_dep ⟨l,r,fl,fr,pairRead⟩ := cl_pair_maps_l Z prod
  obtain_dep ⟨f,hf,rec⟩ := ZF.fseq_compose_l I Z fr hg
  have row i x (edge : Rd_entry_d i x f) : ∃ r, Rd_entry_d i r g ∧ KPair_d M r i x := by
    obtain_dep ⟨r,y,ir,pr⟩ := index i (hf.input_mem_of_pairMember edge)
    have rx := (pairRead r i y (hg.output_mem_of_pairMember ir) pr).2
    have eq := hf.1.2 i y x ((rec.2 i y).mpr ⟨r,ir,rx⟩) edge
    exact ⟨r,ir,eq ▸ pr⟩
  have adj i j x y (succ : M.SuccessorOf j i) (ix : Rd_entry_d i x f) (jy : Rd_entry_d j y f) :
      Ch_keep_d K x y ∧ ∀ e, Rd_entry_d i e D → Ch_capture_d e y := by
    obtain_dep ⟨r,ir,pr⟩ := row i x ix
    obtain_dep ⟨s,js,ps⟩ := row j y jy
    obtain_dep ⟨n,k,x',y',e,rp,sp,_,keep,de,cap⟩ := (read r s).mp (move r s (next i j r s succ ir js))
    obtain_dep ⟨en,ex⟩ := kpair_injective_l M rp pr
    obtain_dep ⟨ek,ey⟩ := kpair_injective_l M sp ps
    subst n x' k y'
    exact ⟨keep,fun e' de' => ed.1.2 i e e' de de' ▸ cap⟩
  let φ : BinarySchema 1 := { code := closedₛ ch_keep_m (.bound 2) (.bound 1) .newest }
  let ξ : Env M 1 := ⟨fun _ => K,fun _ => K⟩
  have keepSat x y : φ.denote ξ x y ↔ Ch_keep_d K x y := readₛ ch_keep_sat_l _ ..
  have keep i j x y (ij : M.mem i j) (ix : Rd_entry_d i x f) (jy : Rd_entry_d j y f) : Ch_keep_d K x y :=
    (keepSat x y).mp (ZF.rel_chain_l I Z φ ξ hw hf (fun x y u _ _ _ xy yu => by
      obtain_dep ⟨a,b⟩ := (keepSat x y).mp xy
      obtain_dep ⟨c,d⟩ := (keepSat y u).mp yu
      exact (keepSat x u).mpr ⟨fun i hi => c i (a i hi),fun p hp hx i hi =>
        (d p hp (a p hx) i hi).trans (b p hp hx i hi)⟩)
      (fun i j x y succ ix jy => (keepSat x y).mpr (adj i j x y succ ix jy).1) i j x y ij ix jy)
  obtain_dep ⟨W,Y,range,union,elem,countY⟩ := bh_chain_union_l I zC hw hf
    (fun _ x hx => let h := (state x).mp (hf.output_mem_of_pairMember hx); ⟨h.1,h.2.1⟩)
    (fun i j x y ij ix jy => (keep i j x y ij ix jy).1)
  have preserve i x (ix : Rd_entry_d i x f) : Ch_keep_d K x Y := by
    have into : M.MemberSubset x Y := fun p hp => (union p).mpr ⟨x,(range x).mpr ⟨i,ix⟩,hp⟩
    refine ⟨into,fun a ha haX p hp => ⟨fun h => ?_,into p⟩⟩
    obtain_dep ⟨y,hy,py⟩ := (union p).mp h
    obtain_dep ⟨j,jy⟩ := (range y).mp hy
    rcases (hw.isOrdinal (ZF.modelsKP Z)).wellOrder.linear.compare i (hf.input_mem_of_pairMember ix)
      j (hf.input_mem_of_pairMember jy) with eq | ij | ji
    · have eq := Z.1.eq_of_same_members i j eq
      subst j
      exact (hf.1.2 i x y ix jy).symm ▸ py
    · exact ((keep i j x y ij ix jy).2 a ha haX p hp).mp py
    · exact (keep j i y x ji jy ix).1 p py
  have first := (rec.2 o X).mpr ⟨r₀,zero o empty,(pairRead r₀ o X (hg.output_mem_of_pairMember (zero o empty)) root).2⟩
  refine ⟨Y,elem,countY,preserve o X first,fun i e ie => ?_⟩
  obtain_dep ⟨j,succ,hj⟩ := hw.1.2 i (ed.input_mem_of_pairMember ie)
  obtain_dep ⟨x,_,ix⟩ := hf.2.2 i (ed.input_mem_of_pairMember ie)
  obtain_dep ⟨y,_,jy⟩ := hf.2.2 j hj
  obtain_dep ⟨b,hb,by',t,ht,hit⟩ := (adj i j x y succ ix jy).2 e ie
  have py := preserve j y jy
  obtain_dep ⟨F₀,_,iF⟩ := ff.2.2 i (ed.input_mem_of_pairMember ie)
  have bK := (table i e F₀ ie iF).2.1 b hb
  obtain_dep ⟨⟨c,R,d,S',model,sub,elem⟩,_,_⟩ := (state y).mp (hf.output_mem_of_pairMember jy)
  obtain_dep ⟨A,hAy,unionB⟩ := mh_union_l zC hw regular above hH model sub elem by'
  have aK := ft_support_rank_l I Z rank bK unionB
  exact_pack ⟨b,hb,py.1 b by',t,ht,fun v hv => py.1 v (hit.1 v hv),hit.2.1,
    fun z hz v hv hY => hit.2.2 z hz v hv ((py.2 A aK hAy v ((unionB v).mpr ⟨z,hz,hv⟩)).mp hY)⟩

end YesMetaZFC.SetTheory.Stationary
