import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalSupportQuotient
import YesMetaZFC.SetTheory.Collapse.RelationIso

/-! # 有限支撑商的外延性与传递坍塌 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

private set_predicate Nm_diff_row_d / nm_diff_row_m (κ A e t u z p x y) in M :=
  ⟪esp_fn(A,κ,p) ∧ (∀ i a b, esp_entry(i,a,e) → (esp_entry(i,b,z) ↔ esp_entry(a,b,p))) ∧
    Nm_eval_d(p,t,x) ∧ Nm_eval_d(p,u,y) ∧ ¬ esp_eq(x,y)⟫

private set_predicate Nm_pick_d / nm_pick_m (κ A e t u b z w) in M :=
  ⟪(∃ p x y, Nm_diff_row_d(κ,A,e,t,u,z,p,x,y) ∧ ((w ∈ x ∧ w ∉ y) ∨ (w ∈ y ∧ w ∉ x))) ∨
    ((¬ ∃ p x y, Nm_diff_row_d(κ,A,e,t,u,z,p,x,y)) ∧ esp_eq(w,b))⟫

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 两项的公共支撑上逐点选择实际对称差见证。见证项只用这两个原项
已经出现的坐标，故可放入同一前缀。 -/
theorem nm_witness_term_l {ω κ ℓ S G X t u b : M.Domain} (hw : M.IsOmega ω)
    (hℓ : M.IsOrdinal ℓ) (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X)
    (xt : M.TransitiveSet X) (hb : M.mem b X)
    (ht : Nm_term_d Z ω ℓ G t) (hu : Nm_term_d Z ω ℓ G u) :
    ∃ w g e, Nm_term_d Z ω ℓ G w ∧ KPair_d M w g e ∧
      ∀ p H, M.MemberSubset H κ → Bl_place_d Z H p → Nm_cover_d p e →
      ∀ x y, Nm_eval_d p t x → Nm_eval_d p u y → x ≠ y →
        ∃ z, Nm_eval_d p w z ∧ ((M.mem z x ∧ ¬ M.mem z y) ∨ (M.mem z y ∧ ¬ M.mem z x)) := by
  let kp := ZF.modelsKP Z
  let row : Fin 2 → M.Domain := fun i => [t,u].get i
  have terms : ∀ i, Nm_term_d Z ω ℓ G (row i) := Fin.cases ht (Fin.cases hu (fun i => i.elim0))
  obtain_dep ⟨A,fa,aℓ,scope⟩ := nm_term_scopes_l Z hw row terms
  obtain_dep ⟨n,e,hn,ee,ei⟩ := nm_support_order_l Z hw hℓ fa aℓ
  let ρ : Env M 6 := ⟨fun i => [κ,A,e,t,u,b].get i,fun _ => b⟩
  let φ : BinarySchema 6 := {code := closedₛ (nm_pick_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 1) .newest)}
  have sat z w : φ.denote ρ z w ↔ Nm_pick_d κ A e t u b z w := readₛ nm_pick_sat_l Z.1 ..
  obtain_dep ⟨g,fg,choice⟩ := ZFC.uniformize_formula_l I hZFC φ ρ (X := S) (Y := X) (by
    intro z _
    classical
    by_cases h : ∃ p x y, Nm_diff_row_d κ A e t u z p x y
    · obtain_dep ⟨p,x,y,fn,eq,ex,ey,ne⟩ := h
      have hx := nm_eval_mem_l Z funs ht ex
      have hy := nm_eval_mem_l Z funs hu ey
      obtain ⟨w,hw⟩ : ∃ w, (M.mem w x ∧ ¬ M.mem w y) ∨ (M.mem w y ∧ ¬ M.mem w x) := by
        apply Classical.byContradiction
        intro no
        apply ne
        exact Z.1.eq_of_same_members x y (fun w => ⟨fun a => Classical.byContradiction
          fun c => no ⟨w,Or.inl ⟨a,c⟩⟩,fun a => Classical.byContradiction fun c => no ⟨w,Or.inr ⟨a,c⟩⟩⟩)
      exact ⟨w,hw.elim (fun a => xt x hx w a.1) (fun a => xt y hy w a.1),
        (sat z w).mpr (Or.inl ⟨p,x,y,⟨fn,eq,ex,ey,ne⟩,hw⟩)⟩
    · exact ⟨b,hb,(sat z b).mpr (Or.inr ⟨h,rfl⟩)⟩)
  obtain_dep ⟨w,we⟩ := (I).total g e
  refine_pack ⟨w,g,e,⟨g,e,n,we,(funs g).mpr fg,hn,fn0_of_function_l kp (ee.1.1.mono_target_l I aℓ),ei⟩,we,?_⟩
  intro p H sub place cov x y ex ey ne
  obtain_dep ⟨⟨D,fp⟩,_⟩ := place
  have ad : M.MemberSubset A D := fun a ha => by
    obtain_dep ⟨i,_,ia⟩ := ee.2 a ha
    exact (cov i a ia).elim fun _ h => fp.input_mem_of_pairMember h
  obtain_dep ⟨q,cut⟩ := ZF.exists_restriction Z I p A
  have fq := (cut.isSetFunctionFromTo fp ad).mono_target_l I sub
  obtain_dep ⟨r,fr,graph⟩ := ZF.exists_compositionFunction Z I ee.1.1 fq
  have pair i a c (ia : Rd_entry_d i a e) : Rd_entry_d i c r ↔ Rd_entry_d a c q := by
    refine (graph i c).trans ⟨?_,fun h => ⟨ee.1.1.input_mem_of_pairMember ia,a,ia,h⟩⟩
    rintro ⟨_,a',ia',ab⟩
    exact ee.1.1.1.2 i a' a ia' ia ▸ ab
  have actual {i : Fin 2} {a : M.Domain} (ev : Nm_eval_d p (row i) a) : Nm_eval_d q (row i) a := by
    have ⟨f,s,_,ts,_⟩ := terms i
    exact ev.change_l ts (fun j c jc d => ⟨fun h => (cut.2 c d).mpr ⟨scope i f s ts j c jc,h⟩,
      fun h => ((cut.2 c d).mp h).2⟩)
  have real : Nm_diff_row_d κ A e t u r q x y :=
    ⟨fn0_of_function_l kp fq,pair,actual (i := 0) ex,actual (i := 1) ey,ne⟩
  obtain_dep ⟨z,_,rz⟩ := fg.2.2 r ((space r).mpr ⟨n,hn,fr⟩)
  have wz : Nm_eval_d p w z := ⟨g,e,r,we,rz,fun i a => (graph i a).trans
    ⟨fun ⟨_,c,ic,ca⟩ => ⟨c,ic,((cut.2 c a).mp ca).2⟩,fun ⟨c,ic,ca⟩ =>
      ⟨ee.1.1.input_mem_of_pairMember ic,c,ic,(cut.2 c a).mpr ⟨ee.1.1.output_mem_of_pairMember ic,ca⟩⟩⟩⟩
  obtain_dep ⟨q',x',y',⟨_,pair',ex',ey',_⟩,diff⟩ := ((sat r z).mp (choice r z rz)).elim id
    (fun h => (h.1 ⟨q,x,y,real⟩).elim)
  have agree {i : Fin 2} {a : M.Domain} (ev : Nm_eval_d q' (row i) a) : Nm_eval_d p (row i) a := by
    have ⟨f,s,_,ts,_⟩ := terms i
    refine ev.change_l ts (fun j c jc d => ?_)
    have cA := scope i f s ts j c jc
    obtain_dep ⟨k,_,kc⟩ := ee.2 c cA
    exact (pair' k c d kc).symm.trans ((pair k c d kc).trans
      ⟨fun h => ((cut.2 c d).mp h).2,fun h => (cut.2 c d).mpr ⟨cA,h⟩⟩)
  have eqx := nm_eval_unique_l Z space funs ht (agree (i := 0) ex') ex
  have eqy := nm_eval_unique_l Z space funs hu (agree (i := 1) ey') ey
  exact ⟨z,wz,eqx ▸ eqy ▸ diff⟩

/-- 大集见证使一个固定成员原子与同一赋值下的实际隶属等价。 -/
theorem nm_edge_read_l {ω κ ℓ U S G X t u A R : M.Domain} (hZF : M.Models ZF)
    (hw : M.IsOmega ω) (hκ : M.IsOrdinal κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω κ S)
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP hZF)) G S X)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d hZF ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d hZF H t u)
    (ht : M.mem t A) (hu : M.mem u A) : ∃ H, M.mem H U ∧
    ∀ p, Bl_place_d hZF H p → (∀ f s, KPair_d M t f s → Nm_cover_d p s) →
      (∀ f s, KPair_d M u f s → Nm_cover_d p s) → ∀ x y,
      Nm_eval_d p t x → Nm_eval_d p u y → (Rd_entry_d t u R ↔ M.mem x y) := by
  classical
  by_cases e : Rd_entry_d t u R
  · obtain_dep ⟨_,_,H,hH,f,s,g,v,ts,uv,read⟩ := (edge t u).mp e
    exact ⟨H,hH,fun p pl cp dp x y ex ey => ⟨fun _ => read p pl (cp f s ts) (dp g v uv) x y ex ey,fun _ => e⟩⟩
  · obtain_dep ⟨L,_,mem⟩ := wf_membership_l hZF X
    obtain_dep ⟨H,f,s,g,v,hH,ts,uv,pos | neg⟩ := nm_support_decide_l hZF hw hκ hℓ measure space funs
      ((terms t).mp ht) ((terms u).mp hu) (L := L)
    · obtain_dep ⟨f,s,g,v,ts,uv,read⟩ := pos
      exact (e ((edge t u).mpr ⟨ht,hu,H,hH,f,s,g,v,ts,uv,
        fun p pl cp dp x y ex ey => ((mem x y).mp (read p pl cp dp x y ex ey)).2.2⟩)).elim
    · refine ⟨H,hH,fun p pl cp dp x y ex ey => ⟨fun h => (e h).elim,fun xy => ?_⟩⟩
      exact (neg p pl (cp f s ts) (dp g v uv) x y ex ey ((mem x y).mpr
        ⟨nm_eval_mem_l hZF funs ((terms t).mp ht) ex,nm_eval_mem_l hZF funs ((terms u).mp hu) ey,xy⟩)).elim

private theorem nm_meet_rows_l {κ U : M.Domain} (hU : FilterZF.IsFilter_d κ U) {k : Nat}
    (s : Fin k → M.Domain) (hs : ∀ i, M.mem (s i) U) :
    ∃ H, M.mem H U ∧ ∀ i, M.MemberSubset H (s i) := by
  induction k with
  | zero => exact ⟨κ,hU.2.1,fun i => i.elim0⟩
  | succ k ih =>
    obtain_dep ⟨A,hA,sub⟩ := ih (fun i => s i.succ) (fun i => hs i.succ)
    obtain_dep ⟨H,hH,ha,h₀⟩ := hU.2.2.2 A (s 0) hA (hs 0)
    exact ⟨H,hH,Fin.cases h₀ (fun i x hx => sub i x (ha x hx))⟩

/-- 一个递增赋值同时读取有限组项的所有成员原子。 -/
theorem nm_diagram_eval_l (hZF : M.Models ZF) {ω κ ℓ U S G X A R H : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d (kp_pair_l (ZF.modelsKP hZF)) ω κ S)
    (funs : M.IsFunctionSpace (kp_pair_l (ZF.modelsKP hZF)) G S X)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d hZF ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d hZF H t u)
    (hH : M.mem H U) {k : Nat} (t : Fin k → M.Domain) (ht : ∀ i, M.mem (t i) A) :
    ∃ p, Bl_place_d hZF H p ∧ (∀ i f s, KPair_d M (t i) f s → Nm_cover_d p s) ∧
      ∃ x : Fin k → M.Domain, (∀ i, M.mem (x i) X ∧ Nm_eval_d p (t i) (x i)) ∧
        ∀ i j, Rd_entry_d (t i) (t j) R ↔ M.mem (x i) (x j) := by
  obtain_dep ⟨J,hJ⟩ := Classical.axiomOfChoice (fun i : Fin k => Classical.axiomOfChoice (fun j : Fin k =>
    nm_edge_read_l hZF hw hκ hℓ measure space funs terms edge (ht i) (ht j)))
  obtain_dep ⟨K,hK⟩ := Classical.axiomOfChoice (fun i : Fin k => nm_meet_rows_l measure.ultra.1
    (J i) (fun j => ((hJ i) j).1))
  obtain_dep ⟨B,hB,jb⟩ := nm_meet_rows_l measure.ultra.1 K (fun i => (hK i).1)
  obtain_dep ⟨C,hC,cb,ch⟩ := measure.ultra.1.2.2.2 B H hB hH
  obtain_dep ⟨p,pl,cover,x,eval⟩ := nm_joint_eval_l hZF hw wκ hκ hℓ measure space funs hC t
    (fun i => (terms _).mp (ht i))
  exact_pack ⟨p,Bl_place_d.mono_l hZF pl ch,cover,x,eval,fun i j => ((hJ i) j).2 p
    (Bl_place_d.mono_l hZF pl (fun y hy => (hK i).2 j y (jb i y (cb y hy))))
    (cover i) (cover j) (x i) (x j) (eval i).2 (eval j).2⟩

/-- 以选出的对称差见证证明同一个良基商具有外延性，再作传递坍塌。 -/
theorem nm_quotient_collapse_l {ω κ ℓ U S G X A R D E q C T : M.Domain} (hw : M.IsOmega ω)
    (hκ : M.IsOrdinal κ) (wκ : M.mem ω κ) (hℓ : M.IsOrdinal ℓ) (measure : Nm_measure_d κ U)
    (space : Fseq_space_d I ω κ S) (funs : M.IsFunctionSpace I G S X) (xt : M.TransitiveSet X)
    (terms : ∀ t, M.mem t A ↔ Nm_term_d Z ω ℓ G t)
    (edge : ∀ t u, Rd_entry_d t u R ↔ M.mem t A ∧ M.mem u A ∧ ∃ H, M.mem H U ∧ Nm_edge_d Z H t u)
    (diag : ∀ x y, Rd_entry_d x y D ↔ M.mem x X ∧ x = y)
    (eqv : ∀ s t, Rd_entry_d s t E ↔ M.mem s A ∧ M.mem t A ∧ Nm_cmp_d Z U D s t)
    (quot : Nm_quotient_d Z A R E q C T) :
    ∃ Y f, M.TransitiveSet Y ∧ M.IsSetBijectionFromTo I f C Y ∧
      ∀ a b x y, Rd_entry_d a x f → Rd_entry_d b y f → (Rd_entry_d a b T ↔ M.mem x y) := by
  have ext : Wc_ext_d C T := by
    intro c hc d hd same
    obtain_dep ⟨t,tc⟩ := (quot.projection.range c).mp hc
    obtain_dep ⟨u,ud⟩ := (quot.projection.range d).mp hd
    have ht := (quot.projection.function.bound_l tc).1
    have hu := (quot.projection.function.bound_l ud).1
    have tA := (terms t).mp ht
    have uA := (terms u).mp hu
    obtain_dep ⟨H,f,s,g,v,hH,ts,uv,pos | neg⟩ := nm_support_decide_l Z hw hκ hℓ measure space funs tA uA (L := D)
    · exact (quot.projection.kernel_l Z.1 quot.equal tc ud).mpr ((eqv t u).mpr ⟨ht,hu,H,hH,pos⟩)
    · let row : Fin 2 → M.Domain := fun i => [t,u].get i
      have valid : ∀ i, Nm_term_d Z ω ℓ G (row i) := Fin.cases tA (Fin.cases uA (fun i => i.elim0))
      obtain_dep ⟨_,_,_,val,ev⟩ := nm_joint_eval_l Z hw wκ hκ hℓ measure space funs hH row valid
      obtain_dep ⟨w,r,e,wA,we,wit⟩ := nm_witness_term_l hZFC hw hℓ space funs xt (ev 0).1 tA uA
      have wt := (terms w).mpr wA
      obtain_dep ⟨b,bc,wb⟩ := quot.projection.function.2.1 w wt
      have both : Rd_entry_d w t R ↔ Rd_entry_d w u R :=
        (quot.membership w t b c wb tc).symm.trans ((same b bc).trans (quot.membership w u b d wb ud))
      obtain_dep ⟨J,hJ,left⟩ := nm_edge_read_l Z hw hκ hℓ measure space funs terms edge wt ht
      obtain_dep ⟨K,hK,right⟩ := nm_edge_read_l Z hw hκ hℓ measure space funs terms edge wt hu
      obtain_dep ⟨P,hP,pH,pJ⟩ := measure.ultra.1.2.2.2 H J hH hJ
      obtain_dep ⟨Q,hQ,qP,qK⟩ := measure.ultra.1.2.2.2 P K hP hK
      let row' : Fin 3 → M.Domain := fun i => [t,u,w].get i
      have valid' : ∀ i, Nm_term_d Z ω ℓ G (row' i) :=
        Fin.cases tA (Fin.cases uA (Fin.cases wA (fun i => i.elim0)))
      obtain_dep ⟨p,pl,cov,x,eval⟩ := nm_joint_eval_l Z hw wκ hκ hℓ measure space funs hQ row' valid'
      have plH := Bl_place_d.mono_l Z pl (fun a ha => pH a (qP a ha))
      have plJ := Bl_place_d.mono_l Z pl (fun a ha => pJ a (qP a ha))
      have plK := Bl_place_d.mono_l Z pl qK
      have ne : x 0 ≠ x 1 := fun eq => neg p plH (cov 0 f s ts) (cov 1 g v uv)
        (x 0) (x 1) (eval 0).2 (eval 1).2 ((diag _ _).mpr ⟨(eval 0).1,eq⟩)
      obtain_dep ⟨z,ez,diff⟩ := wit p Q (measure.ultra.1.1 Q hQ) pl (cov 2 r e we) (x 0) (x 1) (eval 0).2 (eval 1).2 ne
      have xe := nm_eval_unique_l Z space funs wA ez (eval 2).2
      have eq : M.mem (x 2) (x 0) ↔ M.mem (x 2) (x 1) :=
        (left p plJ (cov 2) (cov 0) _ _ (eval 2).2 (eval 0).2).symm.trans
          (both.trans (right p plK (cov 2) (cov 1) _ _ (eval 2).2 (eval 1).2))
      exact ((xe ▸ diff : (M.mem (x 2) (x 0) ∧ ¬ M.mem (x 2) (x 1)) ∨
        (M.mem (x 2) (x 1) ∧ ¬ M.mem (x 2) (x 0))).elim (fun h => h.2 (eq.mp h.1)) (fun h => h.2 (eq.mpr h.1))).elim
  obtain_dep ⟨Y,f,yt,_,bij,read⟩ := wc_iso_l (ZF.modelsKP Z) (ZF.separates_l Z) quot.wf ext
  exact ⟨Y,f,yt,bij,read⟩

end YesMetaZFC.SetTheory.LargeCardinal
