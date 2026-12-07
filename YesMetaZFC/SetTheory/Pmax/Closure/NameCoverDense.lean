import YesMetaZFC.SetTheory.Pmax.Closure.NameRunLR
import YesMetaZFC.SetTheory.Pmax.Closure.NameArchiveRead
import YesMetaZFC.SetTheory.Pmax.Closure.NameCoverCertificate

/-! # 在原 L(ℝ) 中分离名称覆盖的实际稠密集 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "N" => InnerModel.Relative.lr_model_l Z
local_alias "W" => InnerModel.Relative.lr_model_zf_l Z
local_alias "L" => ZF.modelsKP W

/-- 在原偏序中分离带名称覆盖证书的条件。每个原条件以下，由同一全长运行给出一个成员。 -/
theorem co_pmax_name_cover_dense_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    {w k z₀ B R τ : (N).Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀)
    (ew : w.val = ω) (ek : k.val = Ω) (ez : z₀.val = z)
    (ord : Co_pmax_poset_d W w k z₀ B R) (outer : Co_pmax_poset_d Z ω Ω z B.val R.val)
    (name : Name_d N B τ) :
    ∃ V U D : (N).Domain, Co_name_tables_d W B R B τ k V U ∧
      (∀ q, (N).mem q D ↔ (N).mem q B ∧ Cl_name_pick0_d w z₀ B V U q) ∧
      ∀ p, (N).mem p B → Dense_d N B R B (fun q => (N).mem q D) p := by
  obtain_dep ⟨o,empty,ow⟩ := hw.1.1
  have zw : M.mem z ω := (Z.1.eq_of_same_members o z (fun t => iff_of_false (empty t) (zero t))) ▸ ow
  obtain_dep ⟨V,U,A,H,o,i,f,g,tables,_,sub,hH,ow,iw,index,codes,run⟩ :=
    co_pmax_name_run_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc ew ek ez ord outer name
  let e : (N).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  have mem {a b : (N).Domain} := image_member_l e ei ef (a := a) (b := b)
  have rd := image_entry_iff_l e ei ef (KP.exists_pair L) Z.1
  have extend p (hp : (N).mem p B) :
      ∃ s, Below_d N B R B s p ∧ Cl_name_pick0_d w z₀ B V U s := by
    obtain_dep ⟨P,q,a,x,v,Q,_,_,fields⟩ := run p hp
    obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,C,_,Y₀,D,_,_,_,Dneg,properties⟩ := fields
    obtain_dep ⟨_,_,_,_,_,_, _,_,_, _,_,_,_,_, _,_,_,_, _,range,_,_,pos,neg,compl,
      q',P',_,eD,eκ,eJ,_,_,s,X,es,eX,sp,S,xD,family⟩ := properties
    cases ew
    cases ek
    cases ez
    cases es
    obtain_dep ⟨sD,sc,_,sk,sJ,sa⟩ := co_condition_coords_image_l W CM e ei ef S P'
    have sκ : e S.k.val = Q.k.val := sk.trans eκ
    have dS : M.mem D.val (e S.D) := (sD.trans eD).symm ▸ D.property
    obtain_dep ⟨b,bS,eb⟩ := (ef S.D D.val).mp dS
    have sb : (N).mem s B := (ord.carrier s).mpr ⟨S⟩
    refine ⟨s,⟨sb,fun eq => KP.mem_irrefl_d L B (eq ▸ sb),sp⟩,
      (cl_name_pick0_iff_l W S).mpr ⟨X,b,cl_name_cover0_iff_l.mpr ⟨xD,bS,?_,family,?_⟩⟩⟩
    · intro α αb
      have ab : M.mem (e α) D.val := eb ▸ mem.mpr αb
      exact mem.mp (sκ.symm ▸ ((pos (e α)).mp ab).1)
    · intro r rB t atR
      obtain ⟨R'⟩ := (outer.carrier r.val).mp (mem.mpr rB)
      have atR' := (cl_chain_archive_image_l K L e ei ef).mp atR
      rw [sc,sk,sJ,sa] at atR'
      obtain_dep ⟨_,_,X',b',xt,bt,check⟩ :=
        Q.archive_name_read_l CM P' R' eD eJ wf hw hΩ zero zw ow hH baire sub index
          (fun p a => (codes p a).1) (fun p a => (codes p a).2.1)
          C.property Y₀.property D.property Dneg.property range pos neg compl atR'
      have xt' : Rd_entry_d (e X) X' (e (t 14)) := by
        change Rd_entry_d X.val X' (e (t 14))
        rwa [eX]
      have bt' : Rd_entry_d (e b) b' (e (t 14)) := by
        change Rd_entry_d b.val b' (e (t 14))
        rwa [eb]
      obtain_dep ⟨x₁,X₁,xt₁,ex₁,eX₁⟩ := cl_image_entry_pull_l K L e ei ef xt'
      obtain_dep ⟨b₁,b₂,bt₂,eb₁,eb₂⟩ := cl_image_entry_pull_l K L e ei ef bt'
      have source y (yX : M.mem y (e X)) : Kh_counted_in_d Q.D w.val y ∧ Rd_entry_d y y R.val := by
        obtain ⟨a,aX,rfl⟩ := (ef X y).mp yX
        obtain_dep ⟨aB,cnt,_⟩ := family a aX
        exact ⟨sD.trans eD ▸ (kh_counted_image_l W.1 Z.1 e ei ef).mp cnt,(rd a a R).mp (ord.order.refl a aB)⟩
      have qualify := Q.archive_name_qualify_l CM P' R' eD eJ wf hw hΩ zero zw iw hH baire sub index
        (fun p a => (codes p a).2.2) source atR' xt'
      refine_pack ⟨X₁,b₂,ei ex₁ ▸ xt₁,ei eb₁ ▸ bt₂,fun a ax => ?_,?_⟩
      · exact mem.mp (outer.relation.2 (e a) (e a) (qualify (e a) (eX₁ ▸ mem.mpr ax))).1
      · apply (cl_name_marker_bits0_image_l W.1 Z.1 e ei ef).mpr
        obtain_dep ⟨_,row⟩ := P'.row_l Z wf hw
        have height := (cl_chain_archive_read_l Z hw P' R' row atR').2.1
        rw [height,eX₁,eb₂]
        exact check
  let ρ : Env N 5 := ⟨fun j => [w,z₀,B,V,U].get j,fun _ => B⟩
  let φ : UnarySchema 5 := {
    code := closedₛ[cl_name_pick0_m_freeClosed _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl] cl_name_pick0_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest }
  obtain_dep ⟨D,read⟩ := ZF.separation_exists_d W φ ρ B
  have cut q : (N).mem q D ↔ (N).mem q B ∧ Cl_name_pick0_d w z₀ B V U q :=
    (read q).trans (and_congr_right fun _ => readₛ cl_name_pick0_sat_l L (ρ.push q) ..)
  refine_pack ⟨V,U,D,tables,cut,fun p _ q qp => ?_⟩
  obtain_dep ⟨r,rq,cert⟩ := extend q qp.1
  exact ⟨r,rq,(cut r).mpr ⟨rq.1,cert⟩⟩

end YesMetaZFC.SetTheory.Pmax
