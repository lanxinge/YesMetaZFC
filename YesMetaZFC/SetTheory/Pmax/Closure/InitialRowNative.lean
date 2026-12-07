import YesMetaZFC.SetTheory.Pmax.Closure.InitialRowCode
import YesMetaZFC.SetTheory.Pmax.Closure.StageRowSyntax
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveTransport
import YesMetaZFC.SetTheory.Pmax.Parameter.HCNativeCollapse
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealObjectTransport

/-! # 同一份实数码在弱传递模型内恢复完整初始行表 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K

local notation "W[" K₀ "," h "," R₀ "]" => smdl_structure_l (kp_pair_l K₀) (R := R₀)
  (And.left (And.right (And.left h)))

private theorem cl_tuple_source_l (K₀ : M.Models KP) {C c R : M.Domain}
    (src : Smem_d (kp_pair_l K₀) c C R) (tr : M.TransitiveSet C) {n : Nat}
    {v : Fin (n+1) → (W[K₀,src,R]).Domain} {p : (W[K₀,src,R]).Domain}
    (h : Rt_tuple_d (M := M) (fun i => (v i).val) p.val) : Rt_tuple_d (M := W[K₀,src,R]) v p :=
  (cl_tuple_image_l K₀.1 (smem_ext_l (kp_pair_l K₀) src.1 src.2 tr K₀.1)
    Subtype.val (fun _ _ h => Subtype.ext h) (smem_full_l (kp_pair_l K₀) src tr)).mpr h

private theorem cl_limit_record_source_l (K₀ : M.Models KP) {C c R : M.Domain}
    (src : Smem_d (kp_pair_l K₀) c C R) (tr : M.TransitiveSet C) (k : (W[K₀,src,R]).Models KP)
    {ω z δ a p : (W[K₀,src,R]).Domain} {v : Fin 19 → (W[K₀,src,R]).Domain}
    (h : Cl_limit_record_d (M := M) ω.val z.val δ.val a.val p.val (fun i => (v i).val)) :
    Cl_limit_record_d (M := W[K₀,src,R]) ω z δ a p v :=
  (cl_limit_record_image_l K₀ k Subtype.val (fun _ _ h => Subtype.ext h) (smem_full_l (kp_pair_l K₀) src tr)).mpr h

/-- 实际档案、行、理想、计数图一旦属于同一传递模型，就满足该模型内部的原行表公式。 -/
theorem cl_countable_rows_source_l {C c R : M.Domain}
    (src : Smem_d I c C R) (tr : M.TransitiveSet C) (k : (W[K,src,R]).Models KP) {ω z δ a E F N J X g : (W[K,src,R]).Domain} {Ω : M.Domain}
    (h : Cl_row_core_d CM ω.val Ω z.val δ.val a.val E.val F.val N.val J.val X.val)
    (count : M.IsSetInjectionFromTo I g.val X.val ω.val) :
    Cl_countable_rows_native_d k ω z δ a E F N J X := by
  have m (a b : (W[K,src,R]).Domain) := smem_member_l I src.1 src.2 a b
  have rd (i x A : (W[K,src,R]).Domain) := smem_entry_l I src.1 src.2 tr i x A
  have owned {A : (W[K,src,R]).Domain} {i x} (ix : Rd_entry_d i x A.val) := rd_entry_transitive_l tr A.property ix
  have fn (A : (W[K,src,R]).Domain) (af : M.IsSetFunction I A.val) (ad : M.IsDomainOf I ω.val A.val) :
      (W[K,src,R]).IsSetFunction (kp_pair_l k) A ∧ (W[K,src,R]).IsDomainOf (kp_pair_l k) ω A := by
    refine ⟨⟨fun r rA => ?_,fun i x y ix iy => Subtype.ext (af.2 i.val x.val y.val
      ((rd i x A).mp ix) ((rd i y A).mp iy))⟩,fun i => ?_⟩
    · obtain_dep ⟨i,x,tag⟩ := af.1 r.val ((m r A).mp rA)
      obtain_dep ⟨iC,xC⟩ := tag.mem_l M tr r.property
      exact ⟨⟨i,iC⟩,⟨x,xC⟩,(smem_kpair_l I src.1 src.2 tr r ⟨i,iC⟩ ⟨x,xC⟩).mpr tag⟩
    · constructor
      · intro iw
        obtain_dep ⟨x,ix⟩ := (ad i.val).mp ((m i ω).mp iw)
        let y : (W[K,src,R]).Domain := ⟨x,(owned ix).2⟩
        exact ⟨y,(rd i y A).mpr ix⟩
      · rintro ⟨y,iy⟩
        exact (m i ω).mpr ((ad i.val).mpr ⟨y.val,(rd i y A).mp iy⟩)
  have ff := fn F h.archives.1 h.archives.2
  have nf := fn N h.models.1 h.models.2
  have jf := fn J h.ideals.1 h.ideals.2
  refine ⟨⟨ff.1,ff.2,nf.1,nf.2,jf.1,jf.2,?_,?_,?_⟩,g,(co_inj0_iff_l k).mpr ?_⟩
  · intro i r ir
    have ir' := (rd i r F).mp ir
    have iw := (h.archives.2 i.val).mpr ⟨r.val,ir'⟩
    obtain_dep ⟨Y,iY⟩ := (h.models.2 i.val).mp iw
    obtain_dep ⟨V,iV⟩ := (h.ideals.2 i.val).mp iw
    obtain_dep ⟨p,_,t,v,ip,it,tag,cert,vy,vj⟩ := h.row i.val Y V iY iV
    have tag' : Rt_tuple_d v r.val := h.archives.1.2 i.val t r.val it ir' ▸ tag
    let u : Fin 19 → (W[K,src,R]).Domain := fun n => ⟨v n,Rt_tuple_d.members_l tag' tr r.property n⟩
    let p₀ : (W[K,src,R]).Domain := ⟨p,(owned ip).2⟩
    have y : Rd_entry_d i.val (v 12) N.val := vy.symm ▸ iY
    have j : Rd_entry_d i.val (v 15) J.val := vj.symm ▸ iV
    exact_pack ⟨p₀,u,(rd i p₀ E).mpr ip,cl_tuple_source_l K src tr tag',cl_limit_record_source_l K src tr k cert,
      (rd i (u 12) N).mpr y,(rd i (u 15) J).mpr j⟩
  · intro i j Y B L U ij iy il jb ju
    obtain_dep ⟨yB,trace,⟨f,fB,inj⟩,p,r,v,ip,⟨T,tB,g,gB,hc⟩,rB,tag,cert,vy,vl⟩ := h.link
      ((m i j).mp ij) ((rd i Y N).mp iy) ((rd i L J).mp il) ((rd j B N).mp jb) ((rd j U J).mp ju)
    let f₀ : (W[K,src,R]).Domain := ⟨f,tr B.val B.property f fB⟩
    let p₀ : (W[K,src,R]).Domain := ⟨p,(owned ip).2⟩
    let r₀ : (W[K,src,R]).Domain := ⟨r,tr B.val B.property r rB⟩
    let T₀ : (W[K,src,R]).Domain := ⟨T,tr B.val B.property T tB⟩
    let g₀ : (W[K,src,R]).Domain := ⟨g,tr B.val B.property g gB⟩
    let w : Fin 19 → (W[K,src,R]).Domain := fun n => ⟨v n,Rt_tuple_d.members_l tag tr r₀.property n⟩
    let ρ : Env W[K,src,R] 3 := ⟨fun i => [L,Y,U].get i,fun _ => L⟩
    let η : Env W[K,src,R] 4 := ⟨fun i => [ω,T₀,g₀,p₀].get i,fun _ => ω⟩
    let ψ : Formula 1 3 := co_ns_trace0_m (.bound 0) (.bound 1) (.bound 2)
    have read : Formula.satisfies (image_env_l (Subtype.val : (W[K,src,R]).Domain → M.Domain) ρ) ψ ↔
        Co_ns_trace0_d L.val Y.val U.val := co_ns_trace0_sat_l ..
    have truth : Formula.satisfies ρ ψ :=
      (smem_delta_image_l I src tr (co_ns_trace0_delta_l ..) ρ).mpr (read.mpr trace)
    have trace₀ : Co_ns_trace0_d L Y U := (co_ns_trace0_sat_l ρ ..).mp truth
    let χ : Formula 1 4 := kc_cover_m (.bound 0) (.bound 1) (.bound 2) (.bound 3)
    have read₀ : Formula.satisfies (image_env_l (Subtype.val : (W[K,src,R]).Domain → M.Domain) η) χ ↔
        Kc_cover_d ω.val T g p := kc_cover_sat_l Z.1 ..
    have truth₀ : Formula.satisfies η χ :=
      (smem_delta_image_l I src tr (kc_cover_delta_l ..) η).mpr (read₀.mpr hc)
    have hc₀ : Kc_cover_d ω T₀ g₀ p₀ := (kc_cover_sat_l k.1 η ..).mp truth₀
    have inj₀ := (co_injection_inside_l Z src tr k Y.property δ.property f₀.property).mpr inj
    exact_pack ⟨(m Y B).mpr yB,trace₀,⟨f₀,(m f₀ B).mpr fB,(co_inj0_iff_l k).mpr inj₀⟩,
      p₀,r₀,(m r₀ B).mpr rB,T₀,(m T₀ B).mpr tB,g₀,(m g₀ B).mpr gB,w,(rd i p₀ E).mpr ip,hc₀,
      cl_tuple_source_l K src tr tag,cl_limit_record_source_l K src tr k cert,Subtype.ext vy,Subtype.ext vl⟩
  · intro x
    refine (m x X).trans ((h.union x.val).trans ⟨?_,?_⟩)
    · rintro ⟨i,iw,Y,iY,xY⟩
      let i₀ : (W[K,src,R]).Domain := ⟨i,tr ω.val ω.property i iw⟩
      let Y₀ : (W[K,src,R]).Domain := ⟨Y,(owned iY).2⟩
      exact ⟨i₀,(m i₀ ω).mpr iw,Y₀,(rd i₀ Y₀ N).mpr iY,(m x Y₀).mpr xY⟩
    · rintro ⟨i,iw,Y,iY,xY⟩
      exact ⟨i.val,(m i ω).mp iw,Y.val,(rd i Y N).mp iY,(m x Y).mp xY⟩
  · exact (co_injection_inside_l Z src tr k X.property ω.property g.property).mpr count



/-- 只要实数进入工作模型，实际初始行表及其计数图就全部进入该模型。
    返回原坐标的逐项归属、内部原行表公式，以及数据包在该模型中的遗传可数证书。 -/
theorem cl_initial_table_decode_l {ω Ω z δ a E F N J X g p f₀ f₁ b D T G C c R : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (tag : Rt_tuple_d (fun i : Fin 10 => [ω,z,δ,a,E,F,N,J,X,g].get i) p)
    (rows : Cl_row_core_d CM ω Ω z δ a E F N J X) (inj : M.IsSetInjectionFromTo I g X ω)
    (index : Kc_index_d I ω f₀ f₁) (iso : Kc_iso_d ω z f₀ f₁ b D T G p)
    (src : Smem_d I c C R) (tr : M.TransitiveSet C)
    (k : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1))
    (wC : M.mem ω C) (nw : (smdl_structure_l I (R := R) src.1.2.1).IsOmega ⟨ω,wC⟩) (bC : M.mem b C) :
    Kh_counted_in_d C ω p ∧
      ∃ own : ∀ i : Fin 10, M.mem ([ω,z,δ,a,E,F,N,J,X,g].get i) C,
        let v : Fin 10 → (smdl_structure_l I (R := R) src.1.2.1).Domain := fun i => ⟨_,own i⟩
        Cl_countable_rows_native_d k (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
  obtain_dep ⟨L,lC,prod,fC,f₁C⟩ := index.owned_l Z src tr k sep hw wC nw
  obtain_dep ⟨o,oz,ow⟩ := hw.1.1
  have zw : M.mem z ω := Z.1.eq_of_same_members o z (fun x => iff_of_false (oz x) (zero x)) ▸ ow
  obtain_dep ⟨U,H,dC,uC,hC,pC,cert⟩ := iso.decode_owned_l Z wf src tr k sep zw wC lC fC f₁C bC prod index.fst index.snd
  obtain_dep ⟨h,hC',count⟩ := kc_iso_cover_in_l Z tr src k wC (tr ω wC z zw) fC f₁C bC dC uC hC pC cert
  have own := Rt_tuple_d.members_l tag tr pC
  let v : Fin 10 → (smdl_structure_l I (R := R) src.1.2.1).Domain := fun i => ⟨_,own i⟩
  exact ⟨⟨U,uC,h,hC',count⟩,own,cl_countable_rows_source_l CM src tr k
    (ω := v 0) (z := v 1) (δ := v 2) (a := v 3) (E := v 4) (F := v 5) (N := v 6) (J := v 7) (X := v 8) (g := v 9)
    rows inj⟩

/-- 任一含实码的实际条件恢复同一张可数行表，并在内部证明表的高度低于自身的高度。 -/
theorem Cl_limit_row_table_d.decode_condition_l
    {ω Ω z δ a E F N J X g d f₀ f₁ b D T G q : M.Domain}
    (rows : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (inj : M.IsSetInjectionFromTo I g X ω)
    (tag : Rt_tuple_d (fun i : Fin 10 => [ω,z,δ,a,E,F,N,J,X,g].get i) d)
    (index : Kc_index_d I ω f₀ f₁) (iso : Kc_iso_d ω z f₀ f₁ b D T G d)
    (P : Co_pmax_condition_d Z ω Ω z q) (bP : M.mem b P.D) :
    Kh_counted_in_d P.D ω d ∧ (∀ i p, Rd_entry_d i p E → Kh_counted_in_d P.D ω p) ∧
    ∃ own : ∀ i : Fin 10, M.mem ([ω,z,δ,a,E,F,N,J,X,g].get i) P.D,
      let W := smdl_structure_l I (R := P.R) P.src.1.2.1
      let v : Fin 10 → W.Domain := fun i => ⟨_,own i⟩
      W.mem (v 2) P.k ∧ Cl_countable_rows_native_d P.kpD (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
  obtain_dep ⟨i,_,iw⟩ := hw.1.1
  obtain_dep ⟨Y,iY⟩ := (rows.models.2 i).mp iw
  obtain_dep ⟨V,iV⟩ := (rows.ideals.2 i).mp iw
  obtain_dep ⟨_,_,_,row,_⟩ := rows.theory i Y V iY iV
  have δX := (rows.union δ).mpr ⟨i,iw,Y,iY,row.kappa_mem⟩
  let W := smdl_structure_l I (R := P.R) P.src.1.2.1
  have wP : M.mem ω P.D := by simpa only [P.omega_eq] using P.w.property
  have w_eq : (⟨ω,wP⟩ : W.Domain) = P.w := Subtype.ext P.omega_eq.symm
  have nw : W.IsOmega ⟨ω,wP⟩ := w_eq.symm ▸ P.omega
  obtain_dep ⟨hc,own,native⟩ := cl_initial_table_decode_l CM wf hw zero tag rows.toCl_row_core_d inj index iso
    P.src P.transitive P.kpD (Co_zf_core_d.separates_l P.circle.core) wP nw bP
  have roots j p (jp : Rd_entry_d j p E) : Kh_counted_in_d P.D ω p := by
    obtain_dep ⟨U,uP,k,kP,cover⟩ := hc
    have eU := Rt_tuple_d.members_l tag cover.1 cover.2.1 4
    exact_pack ⟨U,uP,k,kP,cover.1,(rd_entry_transitive_l cover.1 eU jp).2,cover.2.2⟩
  let v : Fin 10 → W.Domain := fun i => ⟨_,own i⟩
  have sub : W.MemberSubset (v 2) (v 8) := by
    intro x xδ
    exact (smem_member_l I P.src.1 P.src.2 x (v 8)).mpr
      (rows.transitive δ δX x.val ((smem_member_l I P.src.1 P.src.2 x (v 2)).mp xδ))
  have fn := (co_injection_inside_l Z P.src P.transitive P.kpD (v 8).property (v 0).property (v 9).property).mpr inj
  have small := co_injection_restrict_l P.kpD sub fn
  let ρ : Env W 1 := ⟨fun _ => v 2,fun _ => v 2⟩
  let φ : Formula 1 1 := KP.ord0_m .newest
  have read : Formula.satisfies (image_env_l (Subtype.val : W.Domain → M.Domain) ρ) φ ↔ M.IsOrdinal δ :=
    KP.ord0_sat_l K ..
  have truth : Formula.satisfies ρ φ :=
    (smem_delta_image_l I P.src P.transitive (KP.ord0_delta_l _) ρ).mpr (read.mpr row.limit.1)
  have oδ : W.IsOrdinal (v 2) := (KP.ord0_sat_l P.kpD ρ .newest).mp truth
  have eq : v 0 = P.w := Subtype.ext P.omega_eq.symm
  exact ⟨hc,roots,own,(P.height.2 (v 2) oδ).mpr (eq ▸ small),native⟩

/-- 对原下降链一次选码，任一含实码的实际条件内均可解回同一行表。 -/
theorem cl_descending_initial_in_condition_l {ω Ω z E : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (chain : M.IsSetFunction I E) (dom : M.IsDomainOf I ω E)
    (step : ∀ {i j p q}, M.SuccessorOf j i → Rd_entry_d i p E → Rd_entry_d j q E →
      ∃ (P : Co_pmax_condition_d Z ω Ω z p) (Q : Co_pmax_condition_d Z ω Ω z q), Co_pmax_lt_d Z P Q) :
    ∃ δ a F N J X g d b, Cl_limit_row_table_d CM ω Ω z δ a E F N J X ∧ Bc_binary_d ω b ∧
      Rt_tuple_d (fun i : Fin 10 => [ω,z,δ,a,E,F,N,J,X,g].get i) d ∧
      ∀ q (P : Co_pmax_condition_d Z ω Ω z q), M.mem b P.D →
        Kh_counted_in_d P.D ω d ∧ (∀ i p, Rd_entry_d i p E → Kh_counted_in_d P.D ω p) ∧
        ∃ own : ∀ i : Fin 10, M.mem ([ω,z,δ,a,E,F,N,J,X,g].get i) P.D,
          let W := smdl_structure_l I (R := P.R) P.src.1.2.1
          let v : Fin 10 → W.Domain := fun i => ⟨_,own i⟩
          W.mem (v 2) P.k ∧ Cl_countable_rows_native_d P.kpD (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) (v 8) := by
  obtain_dep ⟨δ,a,F,N,J,X,g,d,f₀,f₁,b,D,T,G,_,_,rows,inj,tag,index,bin,iso⟩ :=
    cl_descending_table_real_l CM wf hw zero hΩ chain dom step
  exact_pack ⟨δ,a,F,N,J,X,g,d,b,rows,bin,tag,fun _ P bP => rows.decode_condition_l CM wf hw zero inj tag index iso P bP⟩

end YesMetaZFC.SetTheory.Pmax
