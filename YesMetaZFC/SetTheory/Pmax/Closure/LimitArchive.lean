import YesMetaZFC.SetTheory.Pmax.Closure.LimitHereditary
import YesMetaZFC.SetTheory.Pmax.Closure.LimitCountedSection
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveCount
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveCone

/-! # 用实际极限腿搬运普通历史，再从原始极限的 HC 恢复完整初等锥 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 在较晚原始极限行中搬运较早行的真实档案。沿共同临界初段及 HC 坍塌恢复
    普通历史的严格前段，并在原始末行上恢复其全部初等末腿。 -/
theoremₛ cl_limit_archive_history_l
    {ω Ω z δ a p c W S J Q d X R f m B β e H V ε C y : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (root : Co_pmax_condition_d Z ω Ω z p) (work : Co_row_d Z ω c W S δ J Q)
    {v : Fin 19 → M.Domain} (cert : Cl_limit_record_d ω z δ a p v) (own : ∀ n, M.mem (v n) W)
    (hc : Kh_counted_in_d W ω p)
    (sep : Sep_schema_d (smdl_structure_l I (R := S) work.model.1.2.1)) (ωW : M.mem ω W)
    (nw : (smdl_structure_l I (R := S) work.model.1.2.1).IsOmega ⟨ω,ωW⟩)
    (height : (smdl_structure_l I (R := S) work.model.1.2.1).IsHartogsNumber
      (kp_pair_l work.kp) ⟨δ,work.kappa_mem⟩ ⟨ω,ωW⟩)
    (dst : Smdl_d I d X R) (map : Smap_d I ω c d W X f)
    (kp : (smdl_structure_l I (R := R) dst.2.1).Models KP)
    (dm : Rd_entry_d δ m f) (initial : Cl_initial_d B X R)
    (below : ∀ x, M.mem x B ↔ M.mem x X ∧ Rd_entry_d x m R) (crit : Wc_iso_d B R β e)
    (ordNames : ∀ t n, M.mem t δ → Rd_entry_d t n f → Rd_entry_d n t e)
    (o : (smdl_structure_l I (R := R) dst.2.1).Domain) (oe : Rd_entry_d o.val ω e)
    (core : Cl_hc_core_d Z dst.2.1 o H V ε)
    (vy : Rd_entry_d (v 12) y f)
    (carrier : ∀ x, M.mem x C ↔ M.mem x X ∧ Rd_entry_d x y R) :
    let N := smdl_structure_l I (R := R) dst.2.1
    ∃ w : Fin 19 → N.Domain, ∃ D V σ T₀ N₀ G₀ H₀ d' R₀ F₀,
      (∀ n, Rd_entry_d (v n) (w n).val f) ∧ Co_strength_check0_d w ∧ M.IsLimitOrdinal β ∧
      Co_trans_history_d Z ω z root.c root.k.val root.J.val β T₀ N₀ G₀ H₀ ∧
      Cl_prefix_scope_d Z (B := B) dst.2.1 w D V σ ∧
      Rd_entry_d (w 6).val z σ ∧ Rd_entry_d (w 7).val root.k.val σ ∧
      Rd_entry_d (w 8).val root.J.val σ ∧ Rd_entry_d (w 16).val root.a.val σ ∧
      Rd_entry_d (w 7) (w 10) (w 14) ∧
      Cl_prefix_tables_d Z dst.2.1 w σ N₀ G₀ H₀ ∧
      Res0_d R₀ R C C ∧ It_cone_d I ω β N₀ G₀ d' C R₀ F₀ ∧
      Cl_terminal_table_d Z dst.2.1 w σ β N₀ C F₀ := by
  let L := smdl_structure_l I (R := S) work.model.1.2.1
  let N := smdl_structure_l I (R := R) dst.2.1
  let g := map.1.1
  obtain ⟨w,img⟩ := Classical.axiomOfChoice (fun n => by
    obtain_dep ⟨x,xX,edge⟩ := g.2.2 (v n) (own n)
    exact (show ∃ u : N.Domain, Rd_entry_d (v n) u.val f from ⟨⟨x,xX⟩,edge⟩))
  let u : Fin 19 → L.Domain := fun n => ⟨v n,own n⟩
  let ρ : Env L 19 := ⟨u,fun _ => u 0⟩
  let η : Env N 19 := ⟨w,fun _ => w 0⟩
  let t : Fin 19 → Term 19 := .bound
  let φ : Formula 1 19 := co_strength_check0_m t
  have read₀ : Formula.satisfies (image_env_l (Subtype.val : L.Domain → M.Domain) ρ) (co_strength_check0_m t) ↔
      Co_strength_check0_d v := co_strength_check0_sat_l K ..
  have native : Formula.satisfies ρ φ :=
    (smem_delta_image_l I work.model work.transitive (co_strength_check0_delta_l t) ρ).mpr
      (read₀.mpr cert.1)
  have check : Co_strength_check0_d w := (co_strength_check0_sat_l kp η t).mp
    ((smap_source_l I Z hw work.model.1 dst map φ (co_strength_check0_m_freeClosed _ (fun _ => rfl))
      ρ η img).mp native)
  have vδ : v 10 = δ := cert.2.2.1
  have wm : (w 10).val = m := g.1.2 δ _ _ (vδ ▸ img 10) dm
  have wy : (w 12).val = y := g.1.2 _ _ _ (img 12) vy
  have ωδ := (smem_member_l I work.model.1 work.model.2 (⟨ω,ωW⟩ : L.Domain) ⟨δ,work.kappa_mem⟩).mp
    (cl_omega_below_hartogs_l work.kp nw height)
  obtain_dep ⟨ω',_,wo⟩ := g.2.2 ω ωW
  have ow : Rd_entry_d ω o.val f :=
    ((crit.bijection_l K).1.2 ω' o.val ω (ordNames ω ω' ωδ wo) oe) ▸ wo
  obtain_dep ⟨z₀,empty,z₀ω⟩ := hw.1.1
  have zω := (Z.1.eq_of_same_members z₀ z (fun x => iff_of_false (empty x) (zero x))) ▸ z₀ω
  have zd : M.mem z δ := work.limit.1.transitive ω ωδ z zω
  have vz : v 6 = z := cert.2.1
  have start : N.mem (w 6) (w 10) :=
    (map.relation_l I Z hw work.model.1 dst (img 6) (img 10)).mp
      ((work.model.2 (v 6) (v 10)).mpr ⟨own 6,own 10,vz.symm ▸ vδ.symm ▸ zd⟩)
  have zE := ordNames z (w 6).val zd (vz ▸ img 6)
  let ρ₁ : Env L 1 := ⟨fun _ => u 10,fun _ => u 10⟩
  let η₁ : Env N 1 := ⟨fun _ => w 10,fun _ => w 10⟩
  have uδ : u 10 = (⟨δ,work.kappa_mem⟩ : L.Domain) := Subtype.ext vδ
  have nativeLim : L.IsLimitOrdinal (u 10) := uδ.symm ▸ co_hartogs_omega_limit_l work.kp nw height
  have rlim : N.IsLimitOrdinal (w 10) := (KP.limit0_sat_l kp η₁ .newest).mp
    ((smap_source_l I Z hw work.model.1 dst map (KP.limit0_m .newest)
      (KP.limit0_m_freeClosed _ rfl) ρ₁ η₁ (fun _ => img 10)).mp
      ((KP.limit0_sat_l work.kp ρ₁ .newest).mpr nativeLim))
  have counted₀ := (cl_archive_early_count_l Z wf hw zero root cert work own hc work.kappa_mem ωW sep nw height).2
  have nativeCount : Co_history_counted0_d (u 0) (u 3) ⟨ω,ωW⟩ (u 10) := uδ.symm ▸ counted₀
  let ρ₂ : Env L 4 := ⟨fun i => [u 0,u 3,⟨ω,ωW⟩,u 10].get i,fun _ => u 0⟩
  let η₂ : Env N 4 := ⟨fun i => [w 0,w 3,o,w 10].get i,fun _ => w 0⟩
  have counted : Co_history_counted0_d (w 0) (w 3) o (w 10) :=
    (co_history_counted0_sat_l kp.1 η₂ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((smap_source_l I Z hw work.model.1 dst map (co_history_counted0_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
        (co_history_counted0_m_freeClosed _ _ _ _ rfl rfl rfl rfl) ρ₂ η₂
        (Fin.cases (img 0) (Fin.cases (img 3) (Fin.cases ow (Fin.cases (img 10) (fun i => i.elim0)))))).mp
        ((co_history_counted0_sat_l work.kp.1 ρ₂ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr nativeCount))
  have cb x : M.mem x B ↔ M.mem x X ∧ Rd_entry_d x (w 10).val R :=
    (below x).trans (and_congr_right fun _ => wm.symm ▸ Iff.rfl)
  obtain_dep ⟨D,Y,σ,scope⟩ := cl_prefix_scope_l Z dst.2.1 w kp o core check counted initial (crit.well_founded_l K)
    (fun x => ⟨fun h => (cb x.val).mpr ⟨x.property,h⟩,fun h => ((cb x.val).mp h).2⟩)
  obtain_dep ⟨_,βe,_,blim,_,_⟩ := scope.length_read_l Z kp check rlim initial crit cb
  obtain_dep ⟨_,keepCrit⟩ := cl_collapse_section_l Z dst.2.1 scope.initial scope.iso initial crit (w 10) scope.height_mem cb
  have rootCoords : v 7 = root.k.val ∧ v 8 = root.J.val ∧ v 9 = root.c ∧ v 16 = root.a.val := by
    obtain_dep ⟨_,_,_,_,_,A,S,code,chart,ht⟩ := cert
    have eq := rt_tuple_inj_l code root.code
    have eqA : A = root.D := congrFun eq 0
    obtain_dep ⟨_,mem⟩ := (co_member0_iff_l K).mp chart
    exact ⟨cl_upper_height_unique_l Z (eqA ▸ ht) (cl_condition_height_l Z root),
      congrFun eq 1,(smem_unique_l I Z.1 (eqA ▸ mem) root.src).1,congrFun eq 2⟩
  obtain_dep ⟨κr,Jr,cr,ar⟩ := rootCoords
  have cW : M.mem root.c W := cr ▸ own 9
  obtain_dep ⟨aW,rW⟩ := root.src.1.1.mem_l M work.transitive cW
  obtain_dep ⟨A,aX,aA⟩ := g.2.2 root.D aW
  obtain_dep ⟨R',rX,rR⟩ := g.2.2 root.R rW
  let A' : N.Domain := ⟨A,aX⟩
  let R₀ : N.Domain := ⟨R',rX⟩
  let ρ₃ : Env L 3 := ⟨fun i => [u 9,⟨root.D,aW⟩,⟨root.R,rW⟩].get i,fun _ => u 9⟩
  let η₃ : Env N 3 := ⟨fun i => [w 9,A',R₀].get i,fun _ => w 9⟩
  let ψ := co_member0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have srcChart : Co_member0_d (v 9) root.D root.R := (co_member0_iff_l K).mpr ⟨root.transitive,cr.symm ▸ root.src⟩
  have chartRead : Formula.satisfies (image_env_l (Subtype.val : L.Domain → M.Domain) ρ₃) ψ ↔
      Co_member0_d (v 9) root.D root.R := co_member0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)
  have chart' : Co_member0_d (w 9) A' R₀ := (co_member0_sat_l kp.1 η₃ ..).mp
    ((smap_source_l I Z hw work.model.1 dst map ψ (co_member0_m_freeClosed _ _ _ rfl rfl rfl)
      ρ₃ η₃ (Fin.cases (img 9) (Fin.cases aA (Fin.cases rR (fun i => i.elim0))))).mp
      ((smem_delta_image_l I work.model work.transitive (co_member0_delta_l ..) ρ₃).mpr
        (chartRead.mpr srcChart)))
  obtain_dep ⟨g₀,gW,ig⟩ := co_hc_root_count_l Z root work.model work.transitive work.kp ωW hc
  obtain_dep ⟨C₀,E₀,ic,cut,rootIso,rootValues⟩ := cl_limit_counted_section_l Z hw work.model work.transitive dst map work.kp kp
    aA ow root.transitive gW ig initial crit oe
    (fun n x hn nx => ordNames n x (work.limit.1.transitive ω ωδ n hn) nx)
  have first : Rd_entry_d (w 6) (w 9) (w 3) := check.2.2.1
  have aD := (scope.chart (w 6) (w 9) A' R₀ start first chart').2.1
  obtain ⟨aσ,keep⟩ := cl_collapse_section_l Z dst.2.1 scope.initial scope.iso ic rootIso A' aD cut
  obtain_dep ⟨d₀,Y₀,S₀,dσ,aσ',_,_,sm,_⟩ := scope.chart_read_l Z kp start first chart'
  have eq := (fn0_function_l K scope.iso.function).1.2 A'.val Y₀ root.D aσ' aσ
  have dc := (smem_unique_l I Z.1 (eq ▸ sm) root.src).1
  have kσ := keep _ _ ((rootValues (w 7).val root.k.val).mpr ⟨root.k.property,κr ▸ img 7⟩)
  have Jσ := keep _ _ ((rootValues (w 8).val root.J.val).mpr ⟨root.J.property,Jr ▸ img 8⟩)
  have aσ := keep _ _ ((rootValues (w 16).val root.a.val).mpr ⟨root.a.property,ar ▸ img 16⟩)
  let ρ₄ : Env L 3 := ⟨fun i => [u 7,u 10,u 14].get i,fun _ => u 7⟩
  let η₄ : Env N 3 := ⟨fun i => [w 7,w 10,w 14].get i,fun _ => w 7⟩
  let χ := rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have readHeight : Formula.satisfies (image_env_l (Subtype.val : L.Domain → M.Domain) ρ₄) χ ↔
      Rd_entry_d (v 7) (v 10) (v 14) := rd_entry0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)
  have stepHeight : Rd_entry_d (w 7) (w 10) (w 14) := (rd_entry0_sat_l kp.1 η₄ ..).mp
    ((smap_source_l I Z hw work.model.1 dst map χ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
      ρ₄ η₄ (Fin.cases (img 7) (Fin.cases (img 10) (Fin.cases (img 14) (fun i => i.elim0))))).mp
      ((smem_delta_image_l I work.model work.transitive (rd_entry0_delta_l ..) ρ₄).mpr
        (readHeight.mpr (vδ.symm ▸ (show Rd_entry_d (v 7) δ (v 14) from cert.2.2.2.2.1)))))
  obtain_dep ⟨_,basis⟩ := root.row_l Z wf hw
  have zσ := keepCrit _ _ zE
  obtain_dep ⟨T₀,N₀,G₀,H₀,hist,pre⟩ := scope.prefix_l Z kp check hw basis start βe zσ kσ Jσ (dc ▸ dσ)
  obtain_dep ⟨d',S',F,cut,cone,table⟩ :=
    scope.terminal_cone_l Z kp check hw βe blim rlim hist pre (wy.symm ▸ carrier)
  exact_pack ⟨w,D,Y,σ,T₀,N₀,G₀,H₀,d',S',F,img,check,blim,hist,scope,zσ,kσ,Jσ,aσ,stepHeight,pre,cut,cone,table⟩

end YesMetaZFC.SetTheory.Pmax
