import YesMetaZFC.SetTheory.Pmax.Closure.WitnessDenseLR
import YesMetaZFC.SetTheory.Pmax.Closure.GenericRootCompare
import YesMetaZFC.Model.SetTheory.Embedding.RankFixed

/-! # 实际泛型末模型中的带参数见证 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Relative Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {N : Structure.{u}} {E : Structure.{v}} (W : N.Models ZF) (Z : E.Models ZF)
local_alias "k" => ZF.modelsKP W
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 后继档案保持实数参数的迹，因而其泛型末像正好是整个末载体上的迹。 -/
theorem Co_generic_root_d.real_trace_l
    (j : N.Domain → E.Domain) (ji : Function.Injective j)
    (jf : ∀ a y, E.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
    {ω Ω z B p A A₀ : N.Domain} {G : N.Domain → Prop} {a T Q F H u Y : E.Domain}
    (wf : WellFounded N.mem) (hw : N.IsOmega ω) (ow : E.IsOmega (j ω))
    (P : Co_pmax_condition_d W ω Ω z p) (root : Co_generic_root_d W Z j G a P T Q F H u Y)
    (feed : ∀ q, G q → N.mem q B) (aP : N.mem A₀ P.D)
    (real : ∀ x, E.mem x (j A) → Fn0_d (j ω) (j ω) x)
    (stable : Cl_trace_cone_d ω z P.c P.k.val P.J.val P.a.val B A A₀) :
    ∃ A', E.mem A' Y ∧ Rd_entry_d (j A₀) A' u ∧ Cl_parameter_trace_d (j A) Y A' := by
  obtain_dep ⟨_,prow⟩ := P.row_l W wf hw
  obtain_dep ⟨_,_,_,_,dY,SY,C,_,_,_,trY,srcY,cone,_,zu,_,_,_,_⟩ := root.terminal
  let src := image_smem_l j ji jf k K P.src
  have head := cone.elementary _ _ _ _ _ zu root.history.first src.1
  obtain_dep ⟨A',aY,aa⟩ := head.1.1.2.2 (j A₀) ((image_member_l j ji jf).mpr aP)
  have wP : N.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  have wX := (image_member_l j ji jf).mpr wP
  obtain_dep ⟨C₀,sub,cof,mark⟩ := root.markers
  refine ⟨A',aY,aa,cl_parameter_trace_iff_l.mpr fun x => ?_⟩
  suffices hx : E.mem x Y → (E.mem x A' ↔ E.mem x (j A)) by
    exact ⟨fun ax => let xy := trY A' aY x ax; ⟨(hx xy).mp ax,xy⟩,fun ⟨ax,xy⟩ => (hx xy).mpr ax⟩
  intro xY
  obtain_dep ⟨l,h,t,lh,tx⟩ := cone.cover x xY
  obtain_dep ⟨i,iC,li⟩ := cof l ((cone.domain l).mpr ⟨h,lh⟩)
  have iΩ := sub i iC
  obtain_dep ⟨p',gq,U,lt,rfl⟩ := (mark i).mp iC
  obtain_dep ⟨v,av⟩ := root.archives p' U lt
  obtain_dep ⟨D,check⟩ := av
  obtain_dep ⟨A₁,aD,arc,trA⟩ := stable p' (feed p' gq) D v check
  obtain_dep ⟨_,_,_,_,old,last,tip,tr,srcD,zf,_,_⟩ := cl_chain_archive_read_l W hw P U prow ⟨D,check⟩
  have keep := root.prefixes p' gq U lt v ⟨D,check⟩ _ ((image_member_l j ji jf).mpr last.predecessor_mem)
  have en := image_entry_iff_l j ji jf (KP.exists_pair k) Z.1
  have id := (keep.model _).mp ((en ..).mp tip)
  have ord := old.diagram.order.forward _ _ (old.diagram.map_bound_l W zf)
  have f := (keep.arrows _ (ord.imp (congrArg j) (image_member_l j ji jf).mpr) _).mp
    ((co_history_leg_iff_l W Z j ji jf).mp zf)
  have trD := image_transitive_l j jf tr
  have dst := image_smem_l j ji jf k K srcD
  obtain_dep ⟨b,lb⟩ := root.history.leg_l Z iΩ (.inr li)
  obtain_dep ⟨g,ig⟩ := (cone.domain _).mp iΩ
  obtain_dep ⟨s,_,sx⟩ := ((cone.toIt_embedding_d.comp_l Z root.history.diagram (fun _ h => h) lb lh ig).2 _ _).mp tx
  have first := root.history.diagram.elementary _ _ _ _ _ _ _ _ _ f root.history.first id src.1 dst.1
  have tail := cone.elementary _ _ _ _ _ ig id dst.1
  have wD := first.1.1.output_mem_of_pairMember (first.omega_l I Z ow (image_transitive_l j jf P.transitive) trD src dst wX)
  have trace : Cl_trace_step_d (j A) (j (v 12)) (j A₀) (j (v 14)) :=
    (cl_trace_step_image_l K k j ji jf).mp ⟨A₁,aD,arc,trA⟩
  obtain_dep ⟨A₂,ai,ea,ta⟩ := trace
  obtain_dep ⟨A₃,_,ab⟩ := tail.1.1.2.2 A₂ ai
  have eq := head.1.1.1.2 _ _ _ (cone.commute _ _ _ _ _ f zu ig _ _ _ ea ab) aa
  have own := (tail.member_l I Z ow dst srcY sx (eq ▸ ab)).symm
  have st := tail.1.1.input_mem_of_pairMember sx
  have ww := tail.omega_l I Z ow trD trY dst srcY wD
  have nat := tail.natural_l Z ow trD trY dst srcY wD
  have fn := tail.function_l Z ow trD trY dst srcY ww ww sx
  have fixed (fr : Fn0_d (j ω) (j ω) s) : s = x :=
    tail.1.1.1.2 _ _ _ (tail.fixed_function_l Z ow trD trY dst srcY ww nat wD st fr
      (fun _ y hy => nat y (fr.bound_l hy).2)) sx
  have coincide : E.mem s (j A) ↔ E.mem x (j A) :=
    ⟨fun h => fixed (real s h) ▸ h,fun h => (fixed (fn.mpr (real x h))).symm ▸ h⟩
  exact own.trans (((cl_parameter_trace_iff_l.mp ta s).trans (and_iff_left st)).trans coincide)


/-- 泛型命中经分离得到的实际稠密集。原根与加强根的末腿交换，
    并在同一个泛型扩张中交付遗传大小受控的见证和真实两谓词的矩阵。 -/
theorem cl_witness_generic_l {M : Structure} (CM : M.Models ZFC)
    (e : N.Domain → M.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
    (j : N.Domain → E.Domain) (ji : Function.Injective j)
    (jf : ∀ a y, E.mem y (j a) ↔ ∃ x, N.mem x a ∧ j x = y)
    {ω Ω z B R p A x : N.Domain} {G : N.Domain → Prop} {a NS μ T Q F H u Y y : E.Domain}
    (wf : WellFounded M.mem) (hw : N.IsOmega ω) (hw' : M.IsOmega (e ω)) (ow : E.IsOmega (j ω))
    (hΩ : M.IsHartogsNumber (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e Ω) (e ω))
    (zero : ∀ t, ¬ N.mem t z)
    (cover : ∀ t, Hmem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) (e Ω) t → ∃ s, e s = t)
    (ord : Co_pmax_poset_d W ω Ω z B R) (gen : Generic_d N B R B G) (gp : G p)
    (P : Co_pmax_condition_d W ω Ω z p) (root : Co_generic_root_d W Z j G a P T Q F H u Y)
    (xy : Rd_entry_d (j x) y u) (oΩ : E.IsOrdinal (j Ω)) (hμ : E.IsHartogsNumber I μ (j Ω))
    (real : ∀ t, E.mem t (j A) → Fn0_d (j ω) (j ω) t)
    (roots : ∀ q, G q → ∀ S : Co_pmax_condition_d W ω Ω z q, ∃ T Q F H u Y,
      Co_generic_root_d W Z j G a S T Q F H u Y)
    (ns : ∀ q, G q → ∀ (S : Co_pmax_condition_d W ω Ω z q) T Q F H u Y,
      Co_generic_root_d W Z j G a S T Q F H u Y → ∃ J, Rd_entry_d (j S.J.val) J u ∧ Co_ns_trace0_d J Y NS)
    (ψ : Co_matrix_m 2)
    (dense : ∃ D, (∀ q, N.mem q D ↔ N.mem q B ∧ Cl_witness_pick_d k ψ ω z P.c P.k.val P.J.val P.a.val B A q x) ∧
      ∀ r, Below_d N B R B r p → ∃ q, Below_d N B R B q r ∧ p ≠ q ∧ N.mem q D) :
    ∃ z', Hmem_d I μ z' ∧ Co_matrix_truth_d NS (j A) ψ (Fin.cases y fun _ => z') := by
  obtain_dep ⟨D,read,dense⟩ := dense
  let ρ : Env N 3 := ⟨fun i => [R,p,D].get i,fun _ => p⟩
  let φ : UnarySchema 3 := {
    code := closedₛ .conj (rd_entry0_m .newest (.bound 2) (.bound 1))
      (.conj (.neg (Formula.extensionalEq (.bound 2) .newest)) (.mem .newest (.bound 3))) }
  have sat q : φ.denote ρ q ↔ Entry_d N q p R ∧ p ≠ q ∧ N.mem q D := by
    simp only [φ,schema_eval,Formula.satisfies_conj_iff,rd_entry0_sat_l W.1,
      Formula.satisfies_neg_iff,Formula.satisfies_extensionalEq_iff_eq W.1,Formula.satisfies_mem_iff]
    rfl
  obtain_dep ⟨q,gq,qp,ne,qd⟩ := generic_pick_l W gen ⟨3,φ,ρ,sat⟩ gp (fun r rp => by
    obtain_dep ⟨q,qr,ne,qd⟩ := dense r rp
    exact ⟨q,qr,ord.order.trans q r p qr.1 rp.1 (gen.proper p gp).1 qr.2.2 rp.2.2,ne,qd⟩)
  obtain_dep ⟨qb,D₀,C₀,R₀,t,arc,model,A₀,aD,_,wit,stable⟩ := (read q).mp qd
  obtain ⟨S⟩ := (ord.carrier q).mp qb
  have pq := ((ord.edges p q P S).mp qp).resolve_left ne
  have wfN : WellFounded N.mem := Subrelation.wf (fun h => (image_member_l e ei ef).mpr h) (InvImage.wf e wf)
  obtain_dep ⟨_,prow⟩ := P.row_l W wfN hw
  have av : Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q t := ⟨D₀,arc⟩
  obtain_dep ⟨own,tk,ta,tJ,_,_,_,_,_,_,_,_⟩ := cl_chain_archive_read_l W hw P S prow av
  have tag : Rt_tuple_d (fun i : Fin 3 => [D₀,t 18,t 17].get i) q := arc.1
  rw [tJ,ta] at tag
  have eq : D₀ = S.D := congrFun (rt_tuple_inj_l tag S.code) 0
  subst D₀
  have ce := (smem_unique_l (kp_pair_l k) W.1 ((co_member0_iff_l k).mp model).2 S.src).1
  have trace : Cl_trace_cone_d ω z S.c S.k.val S.J.val S.a.val B A A₀ := by
    change Cl_trace_cone_d ω z C₀ (t 10) (t 18) (t 17) B A A₀ at stable
    rwa [ce,tk,tJ,ta] at stable
  obtain_dep ⟨T',Q',F',H',u',Y',root'⟩ := roots q gq S
  obtain_dep ⟨_,_,comp,ju,_⟩ := co_generic_root_compare_l W Z CM e ei ef j ji jf wf hw hw' ow hΩ
    zero cover P S gq pq root root' av
  obtain_dep ⟨A',_,aa,realTrace⟩ := root'.real_trace_l W Z j ji jf wfN hw ow S (fun r gr => (gen.proper r gr).1) aD real trace
  obtain_dep ⟨J',jj,nsTrace⟩ := ns q gq S T' Q' F' H' u' Y' root'
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,tr,srcY,cone,_,zu,ku,_,_,_⟩ := root'.terminal
  let src := image_smem_l j ji jf k K S.src
  have map := cone.elementary _ _ _ _ _ zu root'.history.first src.1
  have w' : Co_witness_in_d K ψ (j S.D) (j S.k.val) (j (t 14)) (j S.J.val) (j A₀) (j x) :=
    (co_witness_image_l K k j ji jf ψ).mp (tk ▸ tJ ▸ wit)
  have xS : N.mem x S.D := by
    obtain_dep ⟨b,v,C,g,_,_,_,_,⟨c,pair,ct⟩,_⟩ := wit
    obtain_dep ⟨s,sc,xs⟩ := (kpair_union_l N pair x).mpr (.inl rfl)
    exact S.transitive s (S.transitive c (S.transitive (t 14) (own 14) c ct) s sc) x xs
  obtain_dep ⟨x',_,xx'⟩ := map.1.1.2.2 (j x) ((image_member_l j ji jf).mpr xS)
  obtain_dep ⟨l,v,C,g,lY,vY,_,_,entry,tC,vC,inj,matrix⟩ := co_witness_move_l Z ow
    (image_transitive_l j jf S.transitive) tr src srcY map ku ju jj aa xx' w'
  obtain_dep ⟨l₀,_,_,_,l₀S,_,_,_,xl₀,_⟩ := w'
  obtain_dep ⟨l',_,ll'⟩ := map.1.1.2.2 l₀ l₀S
  obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,_,_,pc,_,zp,_,_,_,_⟩ := root.terminal
  let psrc := image_smem_l j ji jf k K P.src
  have pmap := pc.elementary _ _ _ _ _ zp root.history.first psrc.1
  have old : l' = y := pmap.1.1.1.2 _ _ _ ((comp.2 _ _).mpr ⟨l₀,xl₀,ll'⟩) xy
  have same := (map.entry_l Z ow (image_transitive_l j jf S.transitive) tr src srcY xx' ll' ju).mp xl₀
  have lval := pmap.1.1.1.2 _ _ _ entry same
  obtain_dep ⟨id,identity⟩ := ZF.exists_identityBijection Z I (j Ω)
  have Ωμ := (hμ.2 (j Ω) oΩ).mpr ⟨id,identity.1⟩
  have agree := co_matrix_trace_l tr
    (fun t ht => ⟨fun h => (nsTrace.1 t h).2,fun h => nsTrace.2 t ht h⟩)
    (fun t ht => (cl_parameter_trace_iff_l.mp realTrace t).trans (and_iff_left ht))
    ψ (Fin.cases l (fun _ => v)) (Fin.cases lY (fun _ => vY))
  exact ⟨v,ZF.hmem_of_transitive_l I Z tC vC Ωμ ⟨g,inj⟩,(lval.trans old) ▸ agree.mp matrix⟩

end YesMetaZFC.SetTheory.Pmax