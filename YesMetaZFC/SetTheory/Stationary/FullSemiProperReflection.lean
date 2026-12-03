import YesMetaZFC.SetTheory.Stationary.FullPredense
import YesMetaZFC.SetTheory.Stationary.FullSemiProper
import YesMetaZFC.SetTheory.Stationary.FullCaptureTarget

/-! # Woodin 强嵌入反驳全塔平稳坏壳 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l C
local notation "I" => kp_pair_l (ZF.modelsKP Z)

private theorem fsp_bad_incompatible_l
    {ω δ κ μ L V R A W N S B i k K K' E E' U D S₀ b c : M.Domain}
    (hw : M.IsOmega ω) (wδ : M.mem ω δ) (lim : M.IsLimitOrdinal δ) (rank : V_d I δ V)
    (κδ : M.mem κ δ) (rk : V_d I κ K) (meas : Measurable_d I κ)
    (κμ : M.mem κ μ) (mμ : Measurable_d I μ) (rμ : V_d I μ U)
    (μL : M.mem μ L) (κL : M.mem κ L) (rl : M.IsLimitOrdinal L) (rW : V_d I L W)
    (h : Wd_closed_strength_d Z ω κ L V R A W N S B i k)
    {P : M.Domain} (pow : M.IsPowerSetOf P K) (eK : M.MemberSubset E K)
    (stat : Fs_stationary_d I ω P S₀ D) (bad : ∀ X, M.mem X D → Fsp_bad_d I ω κ K P E X)
    (ik : Rd_entry_d K K' i) (ie : Rd_entry_d E E' i) (bE : M.mem b E') (bμ : M.mem b U)
    (hc : Ft_cond_d I ω V c) (cd : Ft_le_d c D) (cb : Ft_le_d c b) : False := by
  let Q := ZF.modelsKP Z
  have vt := v_transitive_l I rank
  have nt := h.transitive
  have wκ := ed_critical_omega_l I Z hw h.embedding vt nt h.critical
  have wμ := (mμ.1.1).transitive κ κμ ω wκ
  have κW := ZF.v_ordinal_mem_l I Z rW κL
  have μW := ZF.v_ordinal_mem_l I Z rW μL
  have kV := ZF.v_mem_l I Z rk rank κδ
  have pV := v_power_mem_l I rank lim kV pow
  have eV := v_subset_mem_l I rank kV eK
  have wV := ZF.v_ordinal_mem_l I Z rank wδ
  have κV := ZF.v_ordinal_mem_l I Z rank κδ
  have kp : M.MemberSubset K P := fun x hx => (pow x).mpr (v_transitive_l I rk x hx)
  obtain ⟨_,_,mx,mn,map,zx,zn⟩ := h.models
  obtain ⟨P',pn,ip⟩ := map.1.1.2.2 P pV
  have k'n := map.1.1.output_mem_of_pairMember ik
  have e'n := map.1.1.output_mem_of_pairMember ie
  have kp' := (map.subset_l Z hw vt nt mx mn ik ip).mp kp
  have bK' := (map.subset_l Z hw vt nt mx mn ie ik).mp eK b bE
  have bW := ZF.v_mono_l I Z rμ rW (rl.1.transitive μ μL) b bμ
  have sn : Nonempty {x // M.mem x N} := ⟨⟨ω,h.omega_mem⟩⟩
  let N₀ := rt_model_l N sn
  have nC := zn.membership_l I Z hw mn sn
  let nZ := ZFC.models_zf_l nC
  let J := kp_pair_l (ZF.modelsKP nZ)
  let w : N₀.Domain := ⟨ω,h.omega_mem⟩
  have wn := rt_omega_l nt sn Z.1 w hw
  let p : N₀.Domain := ⟨P',pn⟩
  let u : N₀.Domain := ⟨μ,h.cover μ μW⟩
  let b' : N₀.Domain := ⟨b,h.cover b bW⟩
  let e' : N₀.Domain := ⟨E',e'n⟩
  have injRead (f A B : N₀.Domain) :
      N₀.IsSetInjectionFromTo J f A B ↔ M.IsSetInjectionFromTo I f.val A.val B.val := by
    let ρ : Env N₀ 3 := ⟨Fin.cases f (Fin.cases A (fun _ => B)),fun _ => f⟩
    exact (Formula.satisfies_isInjectionFromTo_iff J nZ.1 ρ .newest (.bound 1) (.bound 2)).symm.trans
      (rt_injection_formula_l nt sn Z.1 (KP.exists_pair Q) ρ .newest (.bound 1) (.bound 2))
  have cardinal : N₀.IsCardinal J u := by
    let ρ : Env N₀ 1 := ⟨fun _ => u,fun _ => u⟩
    exact (Formula.satisfies_isCardinal_iff J nZ.1 ρ .newest).mp
      (rt_cardinal_formula_l Q nt sn ρ .newest mμ.1)
  have inf : N₀.IsInfiniteCardinal J w u :=
    ⟨cardinal,ZF.exists_inclusionInjection nZ J (fun x hx => mμ.1.1.transitive ω wμ x.val hx)⟩
  have bp : N₀.mem b' p := kp' b bK'
  obtain ⟨d,T,m,r⟩ := smdl_membership_l J nZ ⟨b',bp⟩
  have model : Smem_d J d p T := ⟨m,r⟩
  obtain ⟨z,C₀,Q₀,T₀,D₀,F₀,skolem⟩ := ssk_exists_l J nC wn d m.2.1
  obtain ⟨j,jw⟩ := ZF.exists_identityBijection nZ J w
  obtain ⟨f,ft⟩ := ZF.countable_product_l J nZ wn (scode_countable_l J nZ wn skolem.codes) ⟨j,jw.1⟩ skolem.labels
  have label : M.CardinalLessOrEqual I T₀.val ω := ⟨f.val,(injRead f T₀ w).mp ft⟩
  -- 原全塔共同加强选出一个包含嵌入图与目标 Skolem 图的大壳。
  obtain ⟨_,Y,S₁,yc,sc⟩ := hc
  let v : Fin 5 → M.Domain := fun n => [ω,i,T₀.val,F₀.val,b].get n
  obtain ⟨A₀,finite,a₀⟩ := ZF.finite_params_l I Z hw v
  obtain ⟨A₁,add⟩ := KP.exists_insert Q A₀ Y
  obtain ⟨χ,H,rχ,wχ,hH,aH⟩ := ZFC.h_cover_l I C hw A₁
  have ht := ZF.h_transitive_l I Z hH
  have va n : M.mem (v n) A₁ := (add _).mpr (.inl ((a₀ _).mpr ⟨n,rfl⟩))
  have yH := ht A₁ aH Y ((add Y).mpr (.inr rfl))
  have wH := ht A₁ aH ω (va 0)
  obtain ⟨l,Rh,mh,rh⟩ := smdl_membership_l I Z ⟨ω,wH⟩
  have source : Smem_d I l H Rh := ⟨mh,rh⟩
  have infχ : M.IsInfiniteCardinal I ω χ :=
    ⟨rχ.isCardinal,ZF.exists_inclusionInjection Z I (rχ.isCardinal.1.transitive ω wχ)⟩
  obtain ⟨ν,hν,g,gy⟩ := ZF.hmem_size_l I Z ((hH Y).mp yH)
  obtain ⟨X,m₀,R₀,sx,ex,seed,_,x,xc,xY⟩ := mh_stationary_initial_l I C hw infχ mh
    (ht A₁ aH) (ZF.countable_insert_l I Z hw (ZF.finite_countable_l I Z hw finite) add) (ht Y yH)
    (fun t tc => by
      obtain ⟨a,ha⟩ := ZF.exists_inclusionInjection Z I (sc.2.1 t tc)
      obtain ⟨b,hb⟩ := ZF.exists_inclusionInjection Z I (rχ.isCardinal.1.transitive ν hν)
      obtain ⟨q,hq⟩ := ZF.exists_compositionInjection Z I ha gy
      exact ZF.exists_compositionInjection Z I hq hb) sc
  have hx₀ := seed _ (va 0)
  have hxi := seed _ (va 1)
  have hxT := seed _ (va 2)
  have hxF := seed _ (va 3)
  have hxb := seed _ (va 4)
  obtain ⟨Yb,ud⟩ := KP.exists_union Q b
  have pd := stat.union_l I Z hw
  obtain ⟨X₀,x₀,xp⟩ := (ft_le_read_l Z.1 yc pd cd).2 x xc
  obtain ⟨t,tb,xt⟩ := (ft_le_read_l Z.1 yc ud cb).2 x xc
  have zp := Sp_inter_d.comp_l ((ft_le_read_l Z.1 yc pd cd).1) xY xp
  have tbX := Sp_inter_d.comp_l ((ft_le_read_l Z.1 yc ud cb).1) xY xt
  have hit : Ch_hit_d b X t := ⟨fun y hy => ((tbX y).mp hy).1,fun y hy => (ud y).mp ((tbX y).mp hy).2,
    fun q hq y hy yX => (tbX y).mpr ⟨yX,(ud y).mpr ⟨q,hq,hy⟩⟩⟩
  have tμ := v_transitive_l I rμ b bμ t tb
  have tW := ZF.v_mono_l I Z rμ rW (rl.1.transitive μ μL) t tμ
  let t' : N₀.Domain := ⟨t,h.cover t tW⟩
  have sizeU := ZFC.inaccessible_hereditary_l I C hw wμ (mμ.regular_l I Z) (mμ.strong_limit_l I C) rμ
  obtain ⟨ζ,ζμ,l,lt⟩ := ZF.hmem_size_l I Z ((sizeU t).mp tμ)
  obtain ⟨q,hq⟩ := ZF.exists_inclusionInjection Z I (mμ.1.1.transitive ζ ζμ)
  obtain ⟨g,gt⟩ := ZF.exists_compositionInjection Z I lt hq
  have gW := cw_function_rank_l Z rl rW tW μW gt.1
  have smallt : N₀.CardinalLessOrEqual J t' u := ⟨⟨g,h.cover g gW⟩,(injRead _ t' u).mpr gt⟩
  -- 原坏壳小于临界点，因此目标中的整个像留在大壳内。
  have xP : M.MemberSubset X₀ P := fun y hy => ((zp y).mp hy).2
  have xV := v_subset_mem_l I rank pV xP
  obtain ⟨X₁,xn,iz⟩ := map.1.1.2.2 X₀ xV
  obtain ⟨η,ηκ,small⟩ := (bad X₀ x₀).2.1
  obtain ⟨s,sn',si,points,low⟩ := h.small_low_trace_l Z hw rank lim rW rl κL rk ik ηκ xV small iz
  have ηW := v_transitive_l I rW κ κW η ηκ
  let v' : N₀.Domain := ⟨η,h.cover η ηW⟩
  let x' : N₀.Domain := ⟨X₁,xn⟩
  obtain ⟨z,hz⟩ := ZF.exists_inclusionInjection nZ J
    (source := v') (target := u) (fun y hy => mμ.1.1.transitive η (mμ.1.1.transitive κ κμ η ηκ) y.val hy)
  have smallx : N₀.CardinalLessOrEqual J x' u := ZF.exists_compositionInjection nZ J
    ((injRead ⟨s,sn'⟩ x' v').mpr si) hz
  have xx : M.MemberSubset X₁ X := by
    intro y hy
    obtain ⟨z,hz,zy⟩ := (points y).mp hy
    exact mh_function_value_mem_l Z hw ht source sx ex hxi ((zp z).mp hz).1
      (fn0_of_function_l Q map.1.1) zy
  have xp' := (map.subset_l Z hw vt nt mx mn iz ip).mp xP
  have tp' : N₀.MemberSubset t' p := fun y hy => kp' y.val
    (h.image_cover_l Z hw rank lim rW rk ik y.val (v_transitive_l I rW t tW y.val hy))
  have cf := ch_skolem_closed_l C hw rχ wχ hH source sx ex hx₀ hxT hxF label
    ((rt_fn_l nt sn Z.1 D₀ p F₀).mp (fn0_of_function_l (ZF.modelsKP nZ) skolem.graph))
  obtain ⟨Y',ey,sy,xy,yX,cap⟩ := ft_target_capture_l Z nt sn nC (w := w) (U := p) (E := e') (b := b') (t := t') hw inf
    ((rt_member_subset_l nt sn x' p).mpr xp') xx smallx (kp' b bK') bE hxb tp' tb hit smallt model skolem cf
  obtain ⟨C₁,cut⟩ := KP.intersection_exists_d Q X₀ K
  obtain ⟨i,ii⟩ := ZF.exists_inclusionInjection Z I (fun y hy => ((cut y).mp hy).1)
  obtain ⟨j,jj⟩ := small
  obtain ⟨f,ff⟩ := ZF.exists_identityBijection Z I C₁
  obtain ⟨β,H₀,hββ,rH₀,fH₀⟩ := ZF.v_small_range_l Z (meas.regular_l I Z) ηκ
    (ZF.exists_compositionInjection Z I ii jj) rk (ff.1.1.mono_target_l I (fun y hy => ((cut y).mp hy).2))
  have bound y (hy : M.mem y X₀) (hk : M.mem y K) : M.mem y H₀ := by
    obtain ⟨x,_,xy⟩ := ff.2 y ((cut y).mpr ⟨hy,hk⟩)
    exact fH₀.output_mem_of_pairMember xy
  have subH := v_transitive_l I rk H₀ (ZF.v_mem_l I Z rH₀ rk hββ)
  have ending : Ch_end_d K' H₀ X₁ Y'.val := by
    refine ⟨fun x hy hx => ?_,fun x hx hk => ?_⟩
    · have hk := subH x hx
      exact (low x).mpr ⟨(zp x).mpr ⟨yX x hy,kp x hk⟩,hk⟩
    · have old := (low x).mp ⟨hx,hk⟩
      exact ⟨xy ⟨x,nt X₁ xn x hx⟩ hx,bound x old.1 old.2⟩
  -- 源端坏性沿初等图被否定，保护层与捕获都在同一个目标中。
  let nv : Nonempty {x // M.mem x V} := ⟨⟨ω,wV⟩⟩
  let V₀ := rt_model_l V nv
  have vz := ZFC.models_zf_l (zx.membership_l I Z hw mx nv)
  let J₀ := kp_pair_l (ZF.modelsKP vz)
  let o : V₀.Domain := ⟨ω,wV⟩
  let k₀ : V₀.Domain := ⟨κ,κV⟩
  let K₀ : V₀.Domain := ⟨K,kV⟩
  let P₀ : V₀.Domain := ⟨P,pV⟩
  let E₀ : V₀.Domain := ⟨E,eV⟩
  let z₀ : V₀.Domain := ⟨X₀,xV⟩
  let k' : N₀.Domain := ⟨k,map.1.1.output_mem_of_pairMember h.critical.image⟩
  let K'' : N₀.Domain := ⟨K',k'n⟩
  let φ : Formula 1 6 := fsp_bad_m (𝒞 := kpair_convention_l)
    (.bound 5) (.bound 4) (.bound 3) (.bound 2) (.bound 1) .newest
  let ρ : Env V₀ 6 := ⟨Fin.cases z₀ (Fin.cases E₀ (Fin.cases P₀ (Fin.cases K₀ (Fin.cases k₀ (fun _ => o))))),fun _ => z₀⟩
  let σ : Env N₀ 6 := ⟨Fin.cases x' (Fin.cases e' (Fin.cases p (Fin.cases K'' (Fin.cases k' (fun _ => w))))),fun _ => x'⟩
  have raw := (fsp_bad_native_l Z vt nv vz lim rank (fun _ h => h) o k₀ K₀ P₀ E₀ z₀
    hw h.critical.ordinal κV pV).mpr (bad X₀ x₀)
  have moved := (smem_formula_l I mx nv φ ρ).trans
    ((smap_source_l I Z hw mx.1 mn.1 map φ (by simp -implicitDefEqProofs [φ]) ⟨ρ.bound,ρ.free⟩ ⟨σ.bound,σ.free⟩
      (Fin.cases iz (Fin.cases ie (Fin.cases ip (Fin.cases ik (Fin.cases h.critical.image
        (fun _ => h.critical.fixed ω wκ))))))).trans (smem_formula_l I mn sn φ σ).symm)
  have bad' := (fsp_bad_sat_l J nZ.1 σ _ _ _ _ _ _).mp (moved.mp ((fsp_bad_sat_l J₀ vz.1 ρ _ _ _ _ _ _).mpr raw))
  apply bad'.2.2.2.2
  have βL := rl.1.transitive κ κL β hββ
  let β' : N₀.Domain := ⟨β,h.cover β (ZF.v_ordinal_mem_l I Z rW βL)⟩
  let H' : N₀.Domain := ⟨H₀,h.cover H₀ (ZF.v_mem_l I Z rH₀ rW βL)⟩
  let υ : Env N₀ 2 := ⟨Fin.cases H' (fun _ => β'),fun _ => H'⟩
  have rank' := (v_sigma_sat_l (ZF.modelsKP nZ) υ (.bound 1) .newest).mp
    ((cw_rank_absolute_l Z rl rW h.cover nt sn υ (.bound 1) .newest βL).mpr rH₀)
  let ψ : Env N₀ 4 := ⟨Fin.cases Y' (Fin.cases x' (Fin.cases H' (fun _ => K''))),fun _ => Y'⟩
  have end' := (ch_end_sat_l ψ (.bound 3) (.bound 2) (.bound 1) .newest).mp
    ((rt_model_delta_l nt sn (ch_end_delta_l (.bound 3) (.bound 2) (.bound 1) .newest) ψ).mpr
      ((ch_end_sat_l ..).mpr ending))
  exact ⟨Y',ey,⟨u,h.above μ μL,sy⟩,xy,cap,β',H',h.above β βL,rank',end'⟩

/-- 一个可任意提高的临界点上，临界点以下的每个预稠密任务都有实际闭包见证。 -/
theorem ft_woodin_semiproper_l {ω δ V F J a : M.Domain} (hw : M.IsOmega ω)
    (wd : Woodin_d I δ) (rank : V_d I δ V) (ha : M.mem a V)
    (rows : M.IsSetFunctionFromTo I F δ J)
    (tasks : ∀ n D, Rd_entry_d n D F → Ft_predense_d I ω V D) :
    ∃ κ K, M.mem κ δ ∧ Measurable_d I κ ∧ V_d I κ K ∧ M.mem a K ∧
      ∀ n D, M.mem n κ → Rd_entry_d n D F → ∃ U E S G, Sp_inter_d D K E ∧
        M.IsPowerSetOf U K ∧ Fseq_space_d I ω U S ∧ M.IsSetFunctionFromTo I G S U ∧
        ∀ X, Bh_elem_d I ω U X → Fsp_small_d I κ X → M.mem κ X → M.mem E X →
          Fs_closed_d I ω G X → Fsp_extend_d I ω κ K U E X := by
  classical
  obtain ⟨κ,K,A,hκ,meas,rK,haK,family⟩ := ft_woodin_rows_l C hw wd rank ha rows
  have original := wd
  obtain ⟨w,_,ho,hwδ,reg,_,_,_⟩ := wd
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨ho.2 ω hw.1 x,hw.2 w ho.1 x⟩)
  subst w
  let Q := ZF.modelsKP Z
  have lim := reg.isLimitOrdinal
  have kV := ZF.v_mem_l I Z rK rank hκ
  have κV := ZF.v_ordinal_mem_l I Z rank hκ
  refine ⟨κ,K,hκ,meas,rK,haK,fun n D hnk nd => ?_⟩
  obtain ⟨U,pow⟩ := ZF.exists_powerSet Z K
  obtain ⟨E,cut⟩ := sp_inter_exists_l Q D K
  obtain ⟨B,bad⟩ := fsp_bad_exists_l I Z ω κ K U E
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw U
  have eK : M.MemberSubset E K := fun x hx => ((cut x).mp hx).1
  have uV := v_power_mem_l I rank lim kV pow
  have eV := v_subset_mem_l I rank kV eK
  obtain ⟨P,power⟩ := ZF.exists_powerSet Z U
  have sub : ∀ X, M.mem X B → M.MemberSubset X U :=
    fun X hX => ((bad X).mp hX).1.subset_l I
  have bV := v_subset_mem_l I rank (v_power_mem_l I rank lim uV power)
    (fun X hX => (power X).mpr (sub X hX))
  have nonstationary : ¬ Fs_stationary_d I ω U S B := by
    intro stat
    obtain ⟨b,bd,hb,c,hc,cb,bc⟩ := tasks n D nd B ⟨bV,U,S,stat.union_l I Z hw,stat⟩
    obtain ⟨ξ,T,hξ,rT,bt⟩ := ZF.v_list_bound_l I Z rank lim [b,κ] (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl
      · exact hb.1
      · exact κV)
    -- 取一个高于临界点和捕获条件的可测层，统一界定目标的两份种子。
    obtain ⟨μ,ξμ,μδ,mμ⟩ := woodin_measurable_above_l I Z original hξ
    have rμo := mμ.1.1
    have κξ := ZF.v_ordinal_height_l Z rT meas.1.1 (bt κ (by simp))
    have κμ := rμo.transitive ξ ξμ κ κξ
    obtain ⟨Vμ,rμ⟩ := ZF.v_exists_l I Z rμo
    have bμ := ZF.v_mono_l I Z rT rμ (rμo.transitive ξ ξμ) b (bt b (by simp))
    obtain ⟨L,R,W,N,T,C₀,i,k,Lδ,κL,μL,regL,rW,h,read⟩ := family μ μδ
    obtain ⟨_,_,_,_,map,_,_⟩ := h.models
    obtain ⟨K',_,ik⟩ := map.1.1.2.2 K kV
    obtain ⟨E',_,ie⟩ := map.1.1.2.2 E eV
    have bW := ZF.v_mono_l I Z rμ rW (regL.isLimitOrdinal.1.transitive μ μL) b bμ
    have bE := (read n D E K' E' hnk nd cut ik ie b bW).mp bd
    exact fsp_bad_incompatible_l C hw hwδ lim rank hκ rK meas κμ mμ rμ μL κL regL.isLimitOrdinal rW h
      pow eK stat (fun X => (bad X).mp) ik ie bE bμ hc cb bc
  obtain ⟨g,gf,_⟩ := ZF.exists_constantFunction Z I (source := S) ((pow K).mpr (fun _ h => h))
  have avoid : ∃ G, M.IsSetFunctionFromTo I G S U ∧ ∀ X, M.mem X B → ¬ Fs_closed_d I ω G X := by
    apply Classical.byContradiction
    intro no
    have meet G (fn : M.IsSetFunctionFromTo I G S U) : ∃ X, M.mem X B ∧ Fs_closed_d I ω G X := by
      apply Classical.byContradiction
      intro none
      exact no ⟨G,fn,fun X hx h => none ⟨X,hx,h⟩⟩
    exact nonstationary ⟨space,sub,(meet g gf).imp (fun _ h => h.1),meet⟩
  obtain ⟨G,fn,avoid⟩ := avoid
  refine ⟨U,E,S,G,cut,pow,space,fn,fun X elem small hk he closed => ?_⟩
  exact Classical.byContradiction (fun no => avoid X ((bad X).mpr ⟨elem,small,hk,he,no⟩) closed)

end YesMetaZFC.SetTheory.Stationary
