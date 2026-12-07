import YesMetaZFC.SetTheory.Pmax.Closure.NameRunView
import YesMetaZFC.SetTheory.Pmax.Closure.ChainArchive
import YesMetaZFC.SetTheory.Pmax.Closure.LimitRowTable

/-! # 任意测试俱乐部中的到期正集种子 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 固定旧正集在枚举中的一个槽位。在任意测试俱乐部上，读出该槽的一个到期点，
    并将保存的种子值识别为该点条件的规范原腿取值。 -/
theorem Co_prepared_q_d.name_run_scheduled_image_l {ω Ω A z X p₀ u x U : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    {ρ : Env W[Q.src,Q.R] 10} (ew : ρ.bound 0 = Q.w) (ez : (ρ.bound 2).val = z)
    {F C E i p L D₀ D : W[Q.src,Q.R].Domain}
    (run : W[Q.src,Q.R].IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F Q.k)
    (es : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) E Q.k)
    (columns : ∀ i p a, Cl_name_read_d F i p a ↔ Rd_entry_d i p C ∧ Rd_entry_d i a E)
    (prod : M.IsCartesianProduct I L.val Q.k.val ω) (sched : Fn0_d L D₀ (ρ.bound 8))
    (stat : ∀ q B, Rd_entry_d q B (ρ.bound 8) → Oc_stationary_d Q.k B)
    (view : Cl_name_rows_d Z ω Ω z Q.D Q.k.val C.val E.val)
    (ip : Rd_entry_d i p C) (P : Co_pmax_condition_d Z ω Ω z p.val)
    (uD : M.mem U P.D) (pos : Id_pos_d P.k.val P.J.val U) (dc : Oc_club_d Q.k D) :
    ∃ (β : W[Q.src,Q.R].Domain), ∃ q,
      W[Q.src,Q.R].mem β D ∧ M.mem i.val β.val ∧ Rd_entry_d β.val q C.val ∧
      ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem β.val R.k.val ∧ ∃ v,
        Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v ∧
        ∃ V, Rd_entry_d U V (v 14) ∧ M.mem β.val V := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have mem {a b : W.Domain} := image_member_l e ei full (a := a) (b := b)
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have nw : M.IsOmega (e Q.w) := by simpa only [e,Q.omega_eq] using hw
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l Q.circle.core
  have wκ := cl_omega_below_hartogs_l k Q.omega Q.height
  have first := (rd i p C).mp ip
  have iκ := mem.mp ((view.conditions.2 i.val).mpr ⟨p.val,first⟩)
  obtain_dep ⟨a,ia⟩ := (es.2.2 i).mp iκ
  obtain_dep ⟨n,nw₀,nU⟩ := ((view.positive first ((rd i a E).mp ia) P).2.2 U).mpr
    ⟨uD,pos⟩
  obtain_dep ⟨n₀,U₀,nU₀,en,eU⟩ := cl_image_entry_pull_l K k e ei full nU
  have nω : M.mem (e n₀) ω := en.symm ▸ nw₀
  have n₀w : W.mem n₀ Q.w := mem.mp (by simpa only [e,Q.omega_eq] using nω)
  obtain_dep ⟨q,pair⟩ := (kp_pair_l k).total i n₀
  have qL := mem.mp ((prod q.val).mpr ⟨i.val,mem.mpr iκ,n₀.val,nω,image_kpair_l e full pair⟩)
  obtain_dep ⟨B,_,qB⟩ := sched.2.1 q qL
  obtain_dep ⟨_,C₀,_,_,_,club,_,hit⟩ := Q.name_run_club_l CM hw ew run
  obtain_dep ⟨C₁,club₁,read⟩ := cl_name_tail_club_l k lim club iκ
  obtain_dep ⟨C₂,club₂,sub⟩ := cl_inter_club_l k sep Q.omega wκ lim
    (fun b f => cl_countable_bound_inside_l Z k sep Q.circle.choice e ei full Q.omega nw Q.height b f) club₁ dc
  obtain_dep ⟨β,βB,βC₂⟩ := (stat q B qB).2 C₂ club₂
  obtain ⟨βC₁,βD⟩ := sub β βC₂
  obtain ⟨βC,iβ⟩ := (read β).mp βC₁
  obtain ⟨r,βr⟩ := (run.1.2.2 β).mp (club.1.1 β βC)
  obtain_dep ⟨_,_,_,s,a',D',J',b,η,_,tag,_,_,coords,_⟩ := cl_name_run_at_l k run βr
  obtain_dep ⟨sq,sa⟩ := (columns β s a').mp ⟨r,βr,tag⟩
  have sql := (rd β s C).mp sq
  obtain ⟨R⟩ := view.roots β.val s.val sql
  have shape := (cl_name_coords_image_l K k e ei full).mp (ew ▸ coords)
  change Cl_name_coords_d Q.w.val s.val D'.val J'.val b.val η.val at shape
  rw [Q.omega_eq] at shape
  obtain_dep ⟨ed,ej,ea,ek⟩ := cl_name_coords_identify_l Z R shape
  have task : Cl_name_tape_request_d Q.w (ρ.bound 8) F β i p U₀ :=
    ⟨n₀,n₀w,q,B,a,pair,qB,βB,(columns i p a).mpr ⟨ip,ia⟩,nU₀⟩
  have witnessed := hit β r s a' D' J' b η βC βr tag (ew ▸ coords) i p U₀ iβ task
  have trD : M.TransitiveSet (e D') := by simpa only [e,ed] using R.transitive
  have seed := (cl_name_hit_image_l K k e ei full trD).mp witnessed
  change U₀.val = U at eU
  change Cl_name_hit_d Q.w.val (ρ.bound 2).val β.val D'.val J'.val b.val η.val p.val U₀.val at seed
  rw [Q.omega_eq,ez,ed,ej,ea,ek,eU] at seed
  obtain_dep ⟨w,_,wR,_,B',UB',βB'⟩ := seed
  obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
  obtain_dep ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict (mem.mpr iβ) first sql P R)
  obtain_dep ⟨_,rec,_⟩ := cl_chain_archive_limit_record_l Z hw P R root vR
  obtain_dep ⟨_,_,_,_,_,_,_,_,eq,_⟩ := cl_limit_record_eq_l Z wf hw zero P root wR rec
  exact_pack ⟨β,s.val,βD,mem.mpr iβ,sql,R,view.height β.val s.val sql R,v,vR,B',eq ▸ UB',βB'⟩

end YesMetaZFC.SetTheory.Pmax
