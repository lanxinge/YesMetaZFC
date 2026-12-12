import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSupportQuotient
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite

/-! # 有界嵌入搬运名字查询

把有限支持、编译行和根集逐项取像。语法与配对只用纯隶属有界式，
查询真值只用嵌入对主码谓词原子的保持。 -/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}

theorem Spred_s0map_d.mark_l (k : M.Models KP) {c R X A d S Y B j x y : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (xy : Rd_entry_d x y j) :
    M.mem x A ↔ M.mem y B := by
  let I := kp_pair_l k
  let a : {z // M.mem z X} := ⟨x,f.inject.1.input_mem_of_pairMember xy⟩
  let b : {z // M.mem z Y} := ⟨y,f.inject.1.output_mem_of_pairMember xy⟩
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 1 := ⟨fun _ => a,fun _ => a⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 1 := ⟨fun _ => b,fun _ => b⟩
  let p : Formula 1 1 := .mem .newest .newest
  have pc : p.FreeClosed := ⟨rfl,rfl⟩
  have h := f.source p pc (.predicate _) ρ η (fun _ => xy)
  change Formula.satisfies ρ (.mem .newest .newest) ↔ Formula.satisfies η (.mem .newest .newest) at h
  rw [Formula.satisfies_mem_iff, Formula.satisfies_mem_iff] at h
  exact (spred_read_l I k sx x x).1.symm.trans (h.trans (spred_read_l I k sy y y).1)

theorem Ra_np_d.image_l (k : M.Models KP) {c R X A d S Y B j U P N K U' P' N' K' : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (uu : Rd_entry_d U U' j) (pp : Rd_entry_d P P' j) (nn : Rd_entry_d N N' j) (kk : Rd_entry_d K K' j) :
    Ra_np_d U P N K ↔ Ra_np_d U' P' N' K' := by
  let ρ (U P N K : M.Domain) : Env M 4 := ⟨fun l => [U,P,N,K].get l,fun _ => P⟩
  let φ := ra_np_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
  have read U P N K : Formula.satisfies (ρ U P N K) φ ↔ Ra_np_d U P N K := ra_np_sat_l k ..
  have p₀ : φ.IsDelta0 := ra_np_delta_l ..
  have pc : φ.FreeClosed := by balance [ra_np_m_freeClosed, Eq.refl]
  have image : ∀ l, Rd_entry_d ((ρ U P N K).bound l) ((ρ U' P' N' K').bound l) j :=
    Fin.cases uu (Fin.cases pp (Fin.cases nn (Fin.cases kk (fun l => l.elim0))))
  exact (read U P N K).symm.trans ((f.base_l _ k sx sy tx ty p₀ pc _ _ image).trans (read U' P' N' K'))

private theorem Ra_fq_matrix_d.image_l (k : M.Models KP) {c R X A d S Y B j P P' : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    {v v' : Fin 7 → M.Domain} {w w' : Fin 30 → M.Domain}
    (pp : Rd_entry_d P P' j) (vv : ∀ l, Rd_entry_d (v l) (v' l) j) (ww : ∀ l, Rd_entry_d (w l) (w' l) j) :
    Ra_fq_matrix_d k P (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) w ↔
      Ra_fq_matrix_d k P' (v' 0) (v' 1) (v' 2) (v' 3) (v' 4) (v' 5) (v' 6) w' := by
  let ρ (P : M.Domain) (v : Fin 7 → M.Domain) (w : Fin 30 → M.Domain) : Env M 38 :=
    ⟨@Fin.addCases 30 8 (fun _ => M.Domain) w (Fin.cases P v),fun _ => P⟩
  let q (l : Fin 30) : Term 38 := .bound (l.castAdd 8)
  let φ := ra_fq_matrix_m (.bound 30) (.bound 31) (.bound 32) (.bound 33) (.bound 34) (.bound 35) (.bound 36) (.bound 37) q
  have read P v w : Formula.satisfies (ρ P v w) φ ↔ Ra_fq_matrix_d k P (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) w := by
    have eq (l : Fin 30) : (q l).eval (ρ P v w) = w l := by
      simp only [q,ρ,Definitional.Term.eval,Fin.addCases_left]
    simp only [φ,ra_fq_matrix_sat_l k,eq]
    rfl
  have p₀ : φ.IsDelta0 := ra_fq_matrix_delta_l ..
  have pc : φ.FreeClosed := by balance [ra_fq_matrix_m_freeClosed, Eq.refl]
  have image : ∀ l, Rd_entry_d ((ρ P v w).bound l) ((ρ P' v' w').bound l) j := by
    intro l
    refine Fin.addCases (m := 30) (n := 8) (motive := fun l => Rd_entry_d ((ρ P v w).bound l) ((ρ P' v' w').bound l) j) ?_ ?_ l
    · intro l
      simpa only [ρ,Fin.addCases_left] using ww l
    · intro l
      simp only [ρ,Fin.addCases_right]
      exact Fin.cases pp vv l
  exact (read P v w).symm.trans ((f.base_l _ k sx sy tx ty p₀ pc _ _ image).trans (read P' v' w'))

/-- 对任一真值方向，原查询的实际低层见证沿有界图搬运。 -/
theorem Ra_nr_d.forward_l (k : M.Models KP) {c R X A d S Y B j P P' N N' : M.Domain}
    (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
    (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    {v v' : Fin 7 → M.Domain} (vv : ∀ l, Rd_entry_d (v l) (v' l) j)
    (pp : Rd_entry_d P P' j) (nn : Rd_entry_d N N' j) {o : Bool}
    (h : Ra_nr_d k o X A P N v) : Ra_nr_d k o Y B P' N' v' := by
  obtain_dep ⟨U,ux,F,fx,pair,w,wx,mark,cert⟩ := h
  obtain_dep ⟨U',uy,uu⟩ := f.inject.1.2.2 U ux
  obtain_dep ⟨F',fy,ff⟩ := f.inject.1.2.2 F fx
  have row l := f.inject.1.2.2 (w l) (wx l)
  let w' l := Classical.choose (row l)
  have wy l := (Classical.choose_spec (row l)).1
  have ww l := (Classical.choose_spec (row l)).2
  exact ⟨U',uy,F',fy,(Ra_np_d.image_l k sx sy f tx ty uu pp nn ff).mp pair,w',wy,
    (ra_fq_sign_congr_l o (Spred_s0map_d.mark_l k sx sy f (ww 0))).mp mark,
    (Ra_fq_matrix_d.image_l k sx sy f tx ty ff vv ww).mp cert⟩

private theorem Ra_fq_params_d.hf_mem_l (Z : M.Models ZF) {ω V : M.Domain}
    (hw : M.IsOmega ω) (rank : V_d (kp_pair_l (ZF.modelsKP Z)) ω V) {v : Fin 7 → M.Domain}
    (h : Ra_fq_params_d (ZF.modelsKP Z) ω v) : ∀ l, M.mem (v l) V := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  have nat x (hx : M.mem x ω) := ZF.v_ordinal_mem_l I Z rank hx
  have cl := rd_v_limit_closed_l Z (hw.isLimitOrdinal k) rank
  obtain_dep ⟨T,roots,rt⟩ := h.root
  obtain_dep ⟨a,tag⟩ := I.total (v 5) (v 6)
  have av := rd_sformula_mem_l Z hw cl nat ⟨tag,h.program,roots.1 _ rt⟩
  have mem := tag.mem_l M (v_transitive_l I rank) av
  obtain_dep ⟨b,bs,bw⟩ := hw.1.2 (v 0) h.length
  have next := Structure.SuccessorOf.eq Z.1 bs h.next ▸ bw
  exact Fin.cases (nat _ h.length) (Fin.cases (nat _ next)
    (Fin.cases (nat _ (hw.transitive k _ h.length _ h.input)) (Fin.cases (nat _ (hw.transitive k _ h.length _ h.defaultSlot))
      (Fin.cases (nat _ h.program.1) (Fin.cases mem.1 (Fin.cases mem.2 (fun l => l.elim0)))))))

theorem ra_limit_omega_l (Z : M.Models ZF) {ω ρ : M.Domain} (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal ρ) : M.MemberSubset ω ρ := by
  let k := ZF.modelsKP Z
  rcases KP.ordinal_trichotomy_l k (hw.isOrdinal k) lim.1 with eq | lt | gt
  · exact eq ▸ fun _ h => h
  · exact lim.1.transitive ω lt
  · obtain_dep ⟨n,_,ns⟩ := hw.exists_predecessor_of_mem_of_nonempty Z gt lim.2.1
    obtain_dep ⟨b,br,nb⟩ := lim.2.2 n ns.predecessor_mem
    exact (((ns b).mp br).elim (fun bn => KP.mem_irrefl_d k n ((lim.1.mem ns.predecessor_mem).transitive b bn n nb))
      (fun eq => KP.mem_irrefl_d k n (Z.1.eq_of_same_members b n eq ▸ nb))).elim

theorem Spred_s0map_d.low_image_l (Z : M.Models ZF) {ω B₀ Q₀ ρ₀ c₀ R₀ B Q ρ c₁ R₁ j P P' : M.Domain}
    (hw : M.IsOmega ω) (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀)
    (s₁ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₁ B Q R₁)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ c₁ R₁ j s₀.1 s₁.1)
    (tr₀ : M.TransitiveSet B₀) (tr : M.TransitiveSet B) (cl₀ : Rd_closed_d B₀) (nat : M.MemberSubset ω B₀)
    (o₀ : M.IsOrdinal ρ₀) (ht : Ra_height_d ρ B) (pp : Rd_entry_d P P' j)
    (fp : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (pr : M.MemberSubset P ρ₀) :
    Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P' ∧ M.MemberSubset P' ρ := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  obtain_dep ⟨fin',im⟩ := f.finite_image_l Z hw s₀ s₁ tr₀ tr cl₀ nat pp fp
  refine ⟨fin',fun y hy => ?_⟩
  obtain_dep ⟨x,hx,xy⟩ := (im y).mp hy
  let φ := KP.ord0_m (.newest : Term 1)
  let η (u : M.Domain) : Env M 1 := ⟨fun _ => u,fun _ => u⟩
  have read y : Formula.satisfies (η y) φ ↔ M.IsOrdinal y := KP.ord0_sat_l k (η y) .newest
  have cp : φ.FreeClosed := KP.ord0_m_freeClosed _ rfl
  have law := f.base_l I k s₀ s₁ tr₀ tr (KP.ord0_delta_l _) cp (η x) (η y) (fun _ => xy)
  exact (ht y).mpr ⟨f.inject.1.output_mem_of_pairMember xy,(read y).mp (law.mp ((read x).mpr (o₀.mem (pr x hx))))⟩

/-- 有界嵌入下的两种查询都可回读。低层自行构造查询行，固定程序由 Vω 的逐点固定得到。 -/
theorem Ra_nq_d.pullback_query_l (Z : M.Models ZF)
    {ω A₀ β B₀ Q₀ ρ₀ c₀ R₀ B Q ρ c₁ R₁ j N E q X c S g H A P P' O O' : M.Domain}
    {v : Pr_name_atom → Fin 7 → M.Domain} (hw : M.IsOmega ω)
    (h : Ra_nq_d (ZF.modelsKP Z) ω B Q ρ N E q X c S g H A v)
    (ob : M.IsOrdinal β) (h₀ : Ja_value_d A₀ β B₀) (ht₀ : Ra_height_d ρ₀ B₀) (lim₀ : M.IsLimitOrdinal ρ₀)
    (ht : Ra_height_d ρ B) (tr : M.TransitiveSet B)
    (s₀ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₀ B₀ Q₀ R₀) (s₁ : Spred_d (kp_pair_l (ZF.modelsKP Z)) c₁ B Q R₁)
    (f : Spred_s0map_d (kp_pair_l (ZF.modelsKP Z)) c₀ R₀ c₁ R₁ j s₀.1 s₁.1)
    (pp : Rd_entry_d P P' j) (oo : Rd_entry_d O O' j)
    (fp : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω P) (fo : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω O)
    (pr : M.MemberSubset P ρ₀) (orr : M.MemberSubset O ρ₀) (o : Pr_name_atom) (sign : Bool) :
    Ra_nr_d (ZF.modelsKP Z) sign B₀ Q₀ P O (v o) ↔ Ra_nr_d (ZF.modelsKP Z) sign B Q P' O' (v o) := by
  let k := ZF.modelsKP Z
  let I := kp_pair_l k
  let K₀ := ZF.models_kpi_l Z
  have ow := hw.isOrdinal k
  have tr₀ := ja_value_trans_l K₀ h₀
  have cl₀ := (ja_value_closed_l K₀ ob h₀).1
  have ωρ₀ := ra_limit_omega_l Z hw lim₀
  have low : M.MemberSubset ρ₀ B₀ := fun x hx => ((ht₀ x).mp hx).1
  have nat : M.MemberSubset ω B₀ := fun x hx => low x (ωρ₀ x hx)
  obtain_dep ⟨V,rank⟩ := ZF.v_exists_l I Z ow
  have fixed := f.hf_fixed_l Z hw rank s₀ s₁ tr₀ tr cl₀ nat
  have par := (h.codes o).hf_mem_l Z hw rank
  have vv l := fixed (v o l) (par l)
  obtain_dep ⟨fp',pr'⟩ := f.low_image_l Z hw s₀ s₁ tr₀ tr cl₀ nat lim₀.1 ht pp fp pr
  obtain_dep ⟨fo',orr'⟩ := f.low_image_l Z hw s₀ s₁ tr₀ tr cl₀ nat lim₀.1 ht oo fo orr
  have opposite := h.decisions o (f.inject.1.output_mem_of_pairMember pp) (f.inject.1.output_mem_of_pairMember oo) fp' fo' pr' orr'
  have push {t : Bool} := Ra_nr_d.forward_l k s₀ s₁ f tr₀ tr vv pp oo (o := t)
  refine ⟨push,fun ht => ?_⟩
  obtain_dep ⟨t,w⟩ := ja_nr_decide_l Z hw ob h₀ lim₀ nat low (h.codes o)
    (f.inject.1.input_mem_of_pairMember pp) (f.inject.1.input_mem_of_pairMember oo) fp fo pr orr
  cases sign <;> cases t
  · exact w
  · exact (opposite.mp ht (push w)).elim
  · exact (opposite.mp (push w) ht).elim
  · exact w

end YesMetaZFC.SetTheory.InnerModel
