import YesMetaZFC.SetTheory.Pmax.Closure.NameRunEndpoint
import YesMetaZFC.SetTheory.Pmax.Closure.NativeLimitCone
import YesMetaZFC.SetTheory.Pmax.Closure.NativeHistoryEndpoint
import YesMetaZFC.SetTheory.Pmax.Closure.CriticalAlignment
import YesMetaZFC.SetTheory.Pmax.Closure.HistoryTerminalNull
import YesMetaZFC.SetTheory.Pmax.Closure.NameRunPositive

/-! # 全长名称运行在同一准备行中的实际末行 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Ideal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "K" => ZF.modelsKP Z
local notation "I" => kp_pair_l K
local notation "W[" src "," R₀ "]" => smdl_structure_l I (R := R₀) (And.left (And.right (And.left src)))

/-- 对全长前缀在准备行内作规范商与传递坍塌。末结构与整列腿逐边等于实际普通迭代。
    末临界像为准备行高度，末参数是全链参数并，末理想是准备行理想在整个末载体上的迹。 -/
theorem Co_prepared_q_d.name_run_native_endpoint_l {ω Ω A z X p₀ u x : M.Domain}
    {v₀ : Fin 29 → M.Domain} (Q : Co_prepared_q_d CM ω Ω A z X p₀ u x v₀)
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω)
    {ρ : Env W[Q.src,Q.R] 10} (ew : ρ.bound 0 = Q.w) (ezρ : (ρ.bound 2).val = z)
    {z' F C E i p Lₛ Dₛ : W[Q.src,Q.R].Domain} (ez : z'.val = z)
    (run : W[Q.src,Q.R].IsRecursiveSequence (kp_pair_l Q.kpD) (cl_name_run_schema_l.denote ρ) F Q.k)
    (cs : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) C Q.k)
    (es : W[Q.src,Q.R].IsSequenceOfLength (kp_pair_l Q.kpD) E Q.k)
    (columns : ∀ i p a, Cl_name_read_d F i p a ↔ Rd_entry_d i p C ∧ Rd_entry_d i a E)
    (prod : M.IsCartesianProduct I Lₛ.val Q.k.val ω) (sched : Fn0_d Lₛ Dₛ (ρ.bound 8))
    (stat : ∀ q B, Rd_entry_d q B (ρ.bound 8) → Oc_stationary_d Q.k B)
    (view : Cl_name_rows_d Z ω Ω z Q.D Q.k.val C.val E.val)
    (ip : Rd_entry_d i p C) (P : Co_pmax_condition_d Z ω Ω z p.val) :
    ∃ T₀ N₀ G₀ H d Y S L j α T N G J : W[Q.src,Q.R].Domain, ∃ b,
      Co_trans_history_d Z ω z P.c P.k.val P.J.val Q.k.val T₀.val N₀.val G₀.val H.val ∧
      It_diagram_d (kp_pair_l Q.kpD) Q.w Q.k T₀ N₀ G₀ ∧
      M.SuccessorOf α.val Q.k.val ∧ Co_trans_history_d Z ω z P.c P.k.val P.J.val α.val T.val N.val G.val H.val ∧
      Rd_entry_d Q.k.val d.val N.val ∧ M.TransitiveSet Y.val ∧ Smem_d (kp_pair_l Q.kpD) d Y S ∧
      It_cone_d I ω Q.k.val N₀.val G₀.val d.val Y.val S.val L.val ∧
      (∀ t f, M.mem t Q.k.val → (It_map_d G.val t Q.k.val f ↔ Rd_entry_d t f L.val)) ∧
      (∀ t, M.mem t Q.k.val → Co_history_stage_same_d t N₀.val N.val G₀.val G.val H.val H.val) ∧
      Rd_entry_d z' j L ∧ It_map_d G.val z Q.k.val j.val ∧
      Rd_entry_d P.k.val Q.k.val j.val ∧ Rd_entry_d P.a.val b j.val ∧
      (∀ y, M.mem y b ↔ ∃ l q, Rd_entry_d l q C.val ∧
        ∃ R : Co_pmax_condition_d Z ω Ω z q, M.mem y R.a.val) ∧
      ((∀ β, M.mem i.val β → M.mem β Q.k.val → M.IsLimitOrdinal β →
        (∀ l q, M.mem l β → Rd_entry_d l q C.val →
          ∀ R : Co_pmax_condition_d Z ω Ω z q, M.mem R.k.val β) →
        ∃ f, It_map_d G.val z β f ∧ Rd_entry_d P.k.val β f) ∧
        Rd_entry_d P.J.val J.val j.val ∧ Co_ns_trace0_d J.val Y.val Q.J.val) ∧
      ∀ l q, M.mem i.val l → Rd_entry_d l q C.val →
        ∀ (R : Co_pmax_condition_d Z ω Ω z q) v,
        Cl_chain_archive_d ω z P.c P.k.val P.J.val P.a.val q v →
        Rd_entry_d R.k.val (v 11) N.val ∧ It_map_d G.val z R.k.val (v 14) ∧
        ∃ f : W[Q.src,Q.R].Domain, Rd_entry_d R.k.val f.val L.val ∧ It_map_d G.val R.k.val Q.k.val f.val ∧
          Rd_entry_d R.a.val b f.val ∧ ∀ x, M.mem x R.k.val → Rd_entry_d x x f.val := by
  let W := W[Q.src,Q.R]
  let e : W.Domain → M.Domain := Subtype.val
  let k := Q.kpD
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I Q.src Q.transitive
  have mem {x y : W.Domain} := image_member_l e ei full (a := x) (b := y)
  have nw : M.IsOmega (e Q.w) := by simpa only [e,Q.omega_eq] using hw
  have sep : Sep_schema_d W := Co_zf_core_d.separates_l Q.circle.core
  have lim := co_hartogs_omega_limit_l k Q.omega Q.height
  have wsub := Q.height.1.transitive Q.w (cl_omega_below_hartogs_l k Q.omega Q.height)
  obtain_dep ⟨B,_,power,_⟩ := Q.circle.double_power
  obtain_dep ⟨Codes,codes⟩ := co_scode_circle_l Z k e ei full Q.omega nw Q.height power sep
  obtain_dep ⟨Square,Pack,grid,pack⟩ := co_ad_nat_index_l Z k sep e ei full Q.omega nw
  have square := (oc_grid_read_l k.1 (KP.exists_pair k)).mp grid
  obtain_dep ⟨T₀,N₀,G₀,H,α,T,N,G,d,Y,S,L,j,b,h₀,order,lin,counted,len,h,tip,tr,sm,cone,legs,keep,zj,kj,pb,params,prefixes,tail⟩ :=
    Q.name_run_endpoint_l CM wf hw zero hΩ ez cs view ip P
  have ambient : It_diagram_d I (e Q.w) (e Q.k) (e T₀) (e N₀) (e G₀) := by
    simpa only [e,Q.omega_eq] using h₀.diagram
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have space {t c Y₀ S₀ : W.Domain} (tc : Rd_entry_d t c N₀) (s₀ : Smdl_d (kp_pair_l k) c Y₀ S₀) :=
    show ∃ B, W.IsFunctionSpace (kp_pair_l k) B Q.w Y₀ from by
      have tc' := (rd t c N₀).mp tc
      obtain_dep ⟨c',Y',S',tc₁,_,sm'⟩ := h₀.rows (e t) ((h₀.diagram.model_domain _).mpr ⟨e c,tc'⟩)
      have ec := h₀.diagram.model_function.2 _ _ _ tc₁ tc'
      obtain_dep ⟨ey,_⟩ := smdl_unique_l I (ec ▸ sm'.1) (image_smdl_l e ei full k K s₀)
      change Y' = Y₀.val at ey
      obtain_dep ⟨U,f,cover⟩ := (Q.name_counted_iff_l CM Y₀).mpr (ey ▸ counted (e t) c' Y' S' tc₁ sm')
      exact cl_countable_space_l k square pack
        (co_injection_restrict_l k (cover.1 Y₀ cover.2.1) ((co_inj0_iff_l k).mp cover.2.2)) wsub power
  have diag := cl_diagram_pull_l K k e ei full order ambient (by
    intro t s f c U R d V S _ tc sd left right map
    obtain_dep ⟨P,ps⟩ := space tc left
    obtain_dep ⟨D,ds⟩ := space sd right
    exact cl_smap_pull_l k Z e ei full wf sep lim Q.circle.branch wsub Q.omega nw codes left right ps ds map)
  have cone₀ : It_cone_d I (e Q.w) (e Q.k) (e N₀) (e G₀) d Y S L := by
    simpa only [e,Q.omega_eq] using cone
  obtain_dep ⟨A,pairs,arcs,R,c,r,U,V,system,raw,model⟩ :=
    cl_native_limit_raw_l Z k sep e ei full nw lim Q.circle.branch lim.2.1 diag lin ambient
  obtain_dep ⟨Y₀,j₀,col,eY,law⟩ := cl_native_limit_collapse_l Z k sep e ei full nw ambient system raw model tr sm cone₀
  obtain ⟨b₀,comp⟩ := cp0_exists_l k raw.projection col.function
  obtain_dep ⟨L₀,lf,ld,project⟩ := cl_native_limit_projects_l k diag system comp.1 (fun _ h => h)
    (co_branch_uniform_l k lim Q.circle.branch)
  have cone₁ : It_cone_d I (e Q.w) (e Q.k) (e N₀) (e G₀) d (e Y₀) S L := eY.symm ▸ cone₀
  have eL := cl_limit_projects_identify_l Z k e ei full diag system.tags raw.projection col.function comp cone₁ law
    lf ld project
  obtain_dep ⟨d₀,S₀,sm₀,ed,eS⟩ := cl_smem_code_pull_l Z k e ei full (eY.symm ▸ sm)
  have zκ := (h₀.diagram.model_domain z).mpr ⟨P.c,h₀.first⟩
  have zj₀ : Rd_entry_d z j (e L₀) := eL.symm ▸ (legs z j zκ).mp zj
  obtain_dep ⟨a,f,af,ea,ef⟩ := cl_image_entry_pull_l K k e ei full zj₀
  have zf : Rd_entry_d z' f L₀ := ei (ea.trans ez.symm) ▸ af
  change d₀.val = d at ed
  change Y₀.val = Y at eY
  change S₀.val = S at eS
  change L₀.val = L at eL
  change f.val = j at ef
  have endDiag : It_diagram_d I (e Q.w) α T N G := by simpa only [e,Q.omega_eq] using h.diagram
  obtain_dep ⟨a,T',N',G',_,ea,et,en,eg⟩ := cl_history_endpoint_graphs_l Z k e ei full lim diag lin len endDiag
    h.linear (show Rd_entry_d Q.k.val d₀.val N by rwa [ed]) sm₀.1 lf ld
    (fun t f ht => by simpa only [e,eL] using legs t f ht) keep
  change a.val = α at ea
  change T'.val = T at et
  change N'.val = N at en
  change G'.val = G at eg
  have endSm : Smem_d I d₀.val Y₀.val S₀.val := image_smem_l e ei full k K sm₀
  have h' : Co_trans_history_d Z ω z P.c P.k.val P.J.val a.val T'.val N'.val G'.val H.val := by
    rwa [ea,et,en,eg]
  have zg : It_map_d G'.val z Q.k.val f.val := by rwa [eg,ef]
  have term := h'.diagram.elementary _ _ _ _ _ _ _ _ _ zg h'.first
    (show Rd_entry_d Q.k.val d₀.val N'.val by rwa [en,ed]) P.src.1 endSm.1
  obtain_dep ⟨J,jY,jJ⟩ := term.1.1.2.2 P.J.val P.J.property
  let J₀ : W.Domain := ⟨J,Q.transitive Y₀.val Y₀.property J jY⟩
  refine_pack ⟨T₀,N₀,G₀,H,d₀,Y₀,S₀,L₀,f,a,T',N',G',J₀,b,h₀,diag,ea.symm ▸ len,h',?_,eY.symm ▸ tr,sm₀,
    ?_,?_,?_,zf,?_,ef.symm ▸ kj,ef.symm ▸ pb,params,?_,?_⟩
  · rwa [en,ed]
  · rwa [ed,eY,eS,eL]
  · rwa [eg,eL]
  · rwa [en,eg]
  · exact zg
  · obtain_dep ⟨_,root⟩ := P.row_l Z wf hw
    have pD := Rt_tuple_d.members_l P.code Q.transitive p.property 0
    have kD := Q.transitive P.D pD P.k.val P.k.property
    have last := (show M.SuccessorOf a.val Q.k.val by rwa [ea])
    have kg := (show Rd_entry_d P.k.val Q.k.val f.val by rwa [ef])
    have zD : M.mem z Q.D := Eq.mp (congrArg (fun t => M.mem t Q.D) ez) z'.property
    obtain_dep ⟨D,_,read,inc,fix⟩ := cl_history_critical_inside_l Z hw zero root h' last zg
      kg Q.transitive Q.src k zD kD G'.property Q.k.property
    have first := (rd i p C).mp ip
    have limK : M.IsLimitOrdinal Q.k.val := by
      let η : Env W 1 := ⟨fun _ => Q.k,fun _ => Q.k⟩
      exact (KP.limit0_sat_l K (image_env_l e η) .newest).mp
        ((delta0_image_l e ei full (KP.limit0_delta_l .newest) η).mp
          ((KP.limit0_sat_l k η .newest).mpr lim))
    have closedStage (β : M.Domain) (iβ : M.mem i.val β) (βκ : M.mem β Q.k.val) (bl : M.IsLimitOrdinal β)
        (closed : ∀ l q, M.mem l β → Rd_entry_d l q C.val →
          ∀ R : Co_pmax_condition_d Z ω Ω z q, M.mem R.k.val β) :
        ∃ g, It_map_d G'.val z β g ∧ Rd_entry_d P.k.val β g := by
      apply ((read β β).mp (fix β βκ bl ?_)).2
      intro t η tβ tη
      have later : ∃ l, M.mem l β ∧ M.mem i.val l ∧ M.mem t l := by
        rcases bl.1.wellOrder.linear.compare i.val iβ t tβ with same | it | ti
        · obtain_dep ⟨l,lβ,il⟩ := bl.2.2 i.val iβ
          exact ⟨l,lβ,il,(Z.1.eq_of_same_members i.val t same) ▸ il⟩
        · obtain_dep ⟨l,lβ,tl⟩ := bl.2.2 t tβ
          exact ⟨l,lβ,(bl.1.mem lβ).transitive t tl i.val it,tl⟩
        · obtain_dep ⟨l,lβ,il⟩ := bl.2.2 i.val iβ
          exact ⟨l,lβ,il,(bl.1.mem lβ).transitive i.val il t ti⟩
      obtain_dep ⟨l,lβ,il,tl⟩ := later
      have lκ := limK.1.transitive β βκ l lβ
      obtain_dep ⟨q,lq⟩ := (view.conditions.2 l).mp lκ
      obtain ⟨R⟩ := view.roots l q lq
      obtain_dep ⟨v,vR,_⟩ := cl_strength_archive_l CM wf hw zero P R (view.strict il first lq P R)
      obtain_dep ⟨_,_,_,_,_,_,_,_,_,_,rk,_⟩ := cl_chain_archive_read_l Z hw P R root vR
      obtain_dep ⟨_,zv,_⟩ := tail l q il lq R v vR
      have rβ := closed l q lβ lq R
      have rκ := limK.1.transitive β βκ R.k.val rβ
      have crit := (read R.k.val R.k.val).mpr ⟨rκ,v 14,eg.symm ▸ zv,rk⟩
      have tR := (bl.1.mem rβ).transitive l (view.height l q lq R) t tl
      exact bl.1.transitive R.k.val rβ η (inc t R.k.val η R.k.val tR tη crit)
    have trY : M.TransitiveSet Y₀.val := eY.symm ▸ tr
    have tip' : Rd_entry_d Q.k.val d₀.val N'.val := by rwa [en,ed]
    -- 任意末理想成员都有早期代表。随后在 V4 的临界点读取原后继滤子。
    have null (V : M.Domain) (VJ : M.mem V J) : M.mem V Q.J.val := by
      have vY := trY J jY V VJ
      obtain_dep ⟨γ,γk,g,U,γg,UV⟩ := h'.limits Q.k.val d₀.val Y₀.val S₀.val last.predecessor_mem limK tip' endSm.1 V vY
      obtain ⟨γ₀,γk₀,rfl⟩ := (full Q.k γ).mp γk
      have γα := h'.diagram.order.ordinal.transitive Q.k.val last.predecessor_mem γ₀.val γk
      obtain_dep ⟨c,X,R,γc,trX,src⟩ := h'.rows γ₀.val γα
      have gm := h'.diagram.elementary _ _ _ _ _ _ _ _ _ γg γc tip' src.1 endSm.1
      have uX := gm.1.1.input_mem_of_pairMember UV
      obtain_dep ⟨B,clubSet,_,height,_,club,closed,_⟩ := Q.name_run_club_l CM hw ew run
      obtain_dep ⟨cut₀,club₀,cut₀_read⟩ := cl_name_tail_club_l k lim club ((cs.2.2 i).mpr ⟨p,ip⟩)
      obtain_dep ⟨cut,cutClub,cut_read⟩ := cl_name_tail_club_l k lim club₀ γk₀
      let V₀ : W.Domain := ⟨V,Q.transitive Y₀.val Y₀.property V vY⟩
      obtain_dep ⟨κ,L,B,κk,jl,_,row⟩ := root.image_l Z hw trY endSm term
      have eκ := term.1.1.1.2 P.k.val κ Q.k.val κk kg
      have eJ := term.1.1.1.2 P.J.val L J jl jJ
      subst κ L
      have subV : M.MemberSubset V Q.k.val := by
        intro t tv
        let W₁ := smdl_structure_l I (R := S₀.val) endSm.1.2.1
        have m := smem_member_l I endSm.1 endSm.2
        let t₁ : W₁.Domain := ⟨t,trY V vY t tv⟩
        exact (m t₁ ⟨Q.k.val,row.kappa_mem⟩).mp
          (row.ideal.1.1 ⟨V,vY⟩ ((m ⟨V,vY⟩ ⟨J,jY⟩).mpr VJ) t₁ ((m t₁ ⟨V,vY⟩).mpr tv))
      apply mem.mpr ((Q.ns V₀).mpr ⟨fun t ht => mem.mp (subV _ (mem.mpr ht)),cut,cutClub,?_⟩)
      intro β βV βcut
      obtain ⟨βcut₀,γβ⟩ := (cut_read β).mp βcut
      obtain ⟨βC,iβ⟩ := (cut₀_read β).mp βcut₀
      obtain_dep ⟨βκ,bl,bounds⟩ := (closed β).mp βC
      let η : Env W 1 := ⟨fun _ => β,fun _ => β⟩
      have bl' : M.IsLimitOrdinal β.val := (KP.limit0_sat_l K (image_env_l e η) .newest).mp
        ((delta0_image_l e ei full (KP.limit0_delta_l .newest) η).mp ((KP.limit0_sat_l k η .newest).mpr bl))
      have bounds' l q (lβ : M.mem l β.val) (lq : Rd_entry_d l q C.val)
          (R : Co_pmax_condition_d Z ω Ω z q) : M.mem R.k.val β.val := by
        obtain_dep ⟨l₀,q₀,lq',rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full lq
        have lk := (cs.2.2 l₀).mpr ⟨q₀,lq'⟩
        obtain_dep ⟨a,la⟩ := (es.2.2 l₀).mp lk
        have read := (columns l₀ q₀ a).mpr ⟨lq',la⟩
        obtain_dep ⟨r,lr,tag⟩ := read
        obtain_dep ⟨_,_,_,q',a',D,J,b,δ,_,tag',_,_,coords,_⟩ := cl_name_run_at_l k run lr
        obtain_dep ⟨hq,ha⟩ := kpair_injective_l W tag' tag
        subst q' a'
        have shape := (cl_name_coords_image_l K k e ei full).mp (ew ▸ coords)
        change Cl_name_coords_d Q.w.val q₀.val D.val J.val b.val δ.val at shape
        rw [Q.omega_eq] at shape
        have eq := (cl_name_coords_identify_l Z R shape).2.2.2
        have atL := (height l₀ δ).mpr ⟨lk,q₀,a,D,J,b,⟨r,lr,tag⟩,ew ▸ coords⟩
        exact Eq.mp (congrArg (fun t => M.mem t β.val) eq) (mem.mpr (bounds l₀ δ (mem.mp lβ) atL))
      obtain_dep ⟨pβ,zβ,kβ⟩ := closedStage β.val (mem.mpr iβ) (mem.mpr βκ) bl' bounds'
      have βα := h'.diagram.order.ordinal.transitive Q.k.val last.predecessor_mem β.val (mem.mpr βκ)
      obtain_dep ⟨c',X',R',βc,trX',dst⟩ := h'.rows β.val βα
      obtain ⟨v,γv⟩ := h'.leg_l Z βα (.inr (mem.mpr γβ))
      obtain ⟨w,βw⟩ := h'.leg_l Z last.predecessor_mem (.inr (mem.mpr βκ))
      have vm := h'.diagram.elementary _ _ _ _ _ _ _ _ _ γv γc βc src.1 dst.1
      have wm := h'.diagram.elementary _ _ _ _ _ _ _ _ _ βw βc tip' dst.1 endSm.1
      have pm := h'.diagram.elementary _ _ _ _ _ _ _ _ _ zβ h'.first βc P.src.1 dst.1
      obtain_dep ⟨A,aX,ua⟩ := vm.1.1.2.2 U uX
      obtain_dep ⟨V',_,aV⟩ := wm.1.1.2.2 A aX
      have ev := gm.1.1.1.2 U V' V (h'.diagram.comp _ _ _ _ _ _ γv βw γg _ _ _ ua aV) UV
      obtain_dep ⟨Jβ,jX,pJ⟩ := pm.1.1.2.2 P.J.val P.J.property
      obtain_dep ⟨J',_,jw⟩ := wm.1.1.2.2 Jβ jX
      have ej := term.1.1.1.2 P.J.val J' J (h'.diagram.comp _ _ _ _ _ _ zβ βw zg _ _ _ pJ jw) jJ
      have AW : Rd_entry_d A V w := ev ▸ aV
      have aJ := (Smap_d.member_l I Z hw dst endSm wm AW (ej ▸ jw)).mpr VJ
      exact cl_history_terminal_null_l Z hw zero root h' last.predecessor_mem limK (mem.mpr βκ) zβ kβ
        pJ βw AW aJ (mem.mpr βV)
    refine ⟨closedStage,jJ,⟨fun V VJ => ⟨trY J jY V VJ,null V VJ⟩,?_⟩⟩
    -- 将末行候选集拉回较晚的规范档案末行，再用该条件的正集槽调度。
    intro V vY VJ
    let V₀ : W.Domain := ⟨V,Q.transitive Q.J.val Q.J.property V VJ⟩
    obtain_dep ⟨vs,D,dc,avoid⟩ := (Q.ns V₀).mp (mem.mp VJ)
    have subV : M.MemberSubset V Q.k.val := by
      intro t ht
      obtain ⟨s,hs,rfl⟩ := (full V₀ t).mp ht
      exact mem.mpr (vs s hs)
    have j₁ : Rd_entry_d P.J.val J j := ef ▸ jJ
    have endMap := h.diagram.elementary _ _ _ _ _ _ _ _ _ zj h.first tip P.src.1 sm.1
    obtain_dep ⟨γ,γk,g,U,γg,UV⟩ := h.limits Q.k.val d Y S len.predecessor_mem limK tip sm.1 V (eY ▸ vY)
    have γα := h.diagram.order.ordinal.transitive Q.k.val len.predecessor_mem γ γk
    obtain_dep ⟨cγ,Xγ,Rγ,γc,_,sγ⟩ := h.rows γ γα
    have gm := h.diagram.elementary _ _ _ _ _ _ _ _ _ γg γc tip sγ.1 sm.1
    have iκ := (view.conditions.2 i.val).mpr ⟨p.val,first⟩
    obtain_dep ⟨l,q,il,_,lq,R,γR⟩ := view.later_l Z limK iκ γk
    have pr := view.strict il first lq P R
    obtain_dep ⟨v,vr,_⟩ := cl_strength_archive_l CM wf hw zero P R pr
    obtain_dep ⟨vrow,zvr,fR,fr,_,_⟩ := tail l q il lq R v vr
    obtain_dep ⟨own,rec,idR⟩ := cl_chain_archive_limit_record_l Z hw P R root vr
    obtain_dep ⟨_,_,_,trR,sr,_,kr,_,jr,_⟩ := cl_limit_record_read_l Z hw P root rec
    have rα := (h.diagram.model_domain R.k.val).mpr ⟨v 11,vrow⟩
    obtain ⟨hR,γhR⟩ := h.leg_l Z rα (.inr γR)
    have pR := h.diagram.elementary _ _ _ _ _ _ _ _ _ zvr h.first vrow P.src.1 sr.1
    have gR := h.diagram.elementary _ _ _ _ _ _ _ _ _ γhR γc vrow sγ.1 sr.1
    have mR := h.diagram.elementary _ _ _ _ _ _ _ _ _ fr vrow tip sr.1 sm.1
    obtain_dep ⟨A,aR,UA⟩ := gR.1.1.2.2 U (gm.1.1.input_mem_of_pairMember UV)
    obtain_dep ⟨V',_,AV⟩ := mR.1.1.2.2 A aR
    have ev := gm.1.1.1.2 U V' V (h.diagram.comp _ _ _ _ _ _ γhR fr γg _ _ _ UA AV) UV
    have av : Rd_entry_d A V fR := ev ▸ AV
    obtain_dep ⟨κ,_,rκ⟩ := mR.1.1.2.2 R.k.val (pR.1.1.output_mem_of_pairMember kr)
    have ek := endMap.1.1.1.2 P.k.val κ Q.k.val (h.diagram.comp _ _ _ _ _ _ zvr fr zj _ _ _ kr rκ) kj
    obtain_dep ⟨J',_,rJ⟩ := mR.1.1.2.2 (v 15) (pR.1.1.output_mem_of_pairMember jr)
    have ej := endMap.1.1.1.2 P.J.val J' J (h.diagram.comp _ _ _ _ _ _ zvr fr zj _ _ _ jr rJ) j₁
    have atR := (Smap_d.member_l I Z hw sr sm mR av (ej ▸ rJ))
    have subA := (mR.subset_l Z hw trR tr sr sm av (ek ▸ rκ)).mpr subV
    have traceR : Co_ns_trace0_d (v 15) (v 12) R.J.val := by
      obtain_dep ⟨_,_,_,cert,_⟩ := vr
      exact idR ▸ (show Co_ns_trace0_d (v 15) (v 12) (v 18) from cert.2.2.2.2.2.2.2.2)
    apply Classical.byContradiction
    intro missing
    have pos : Id_pos_d R.k.val R.J.val A := ⟨subA,fun aJ => missing (atR.mp (traceR.2 A aR aJ))⟩
    obtain_dep ⟨l₀,q₀,lq₀,rfl,rfl⟩ := cl_image_entry_pull_l K k e ei full lq
    obtain_dep ⟨β,t,βD,lβ,bt,T,βT,u,ut,B,AB,βB⟩ := Q.name_run_scheduled_image_l CM wf hw zero ew ezρ
      run es columns prod sched stat view lq₀ R (R.transitive (v 12) (own 12) A aR) pos dc
    have βκ := (view.conditions.2 β.val).mpr ⟨t,bt⟩
    have iβ := (limK.1.mem βκ).transitive l₀.val lβ i.val il
    have rt := view.strict lβ lq bt R T
    have pt := view.strict iβ first bt P T
    obtain_dep ⟨w,wt,_⟩ := cl_strength_archive_l CM wf hw zero P T pt
    obtain_dep ⟨_,rroot⟩ := R.row_l Z wf hw
    -- 三份档案识别限制箭头。随后从到期点的原尾腿读回被固定的种子。
    obtain_dep ⟨⟨m,rm,readm⟩,_,_⟩ := cl_chain_archive_join_l CM wf hw zero P R T root rroot pr rt vr ut wt
    obtain_dep ⟨_,_,_,_,_,wlen,_,_,st,_⟩ := cl_chain_archive_read_l Z hw P T root wt
    have rT := co_strength_height_strict_l Z R T rt
    have mRT := ((prefixes β.val t iβ bt w wt T.k.val wlen.predecessor_mem).arrows R.k.val (.inr rT) m).mp rm
    obtain_dep ⟨trow,_,fT,ft,_,fixT⟩ := tail β.val t iβ bt T w wt
    have mm := h.diagram.elementary _ _ _ _ _ _ _ _ _ mRT vrow trow sr.1 st.1
    have mt := h.diagram.elementary _ _ _ _ _ _ _ _ _ ft trow tip st.1 sm.1
    have aB := (readm A B).mpr ⟨aR,AB⟩
    obtain_dep ⟨V'',_,BV⟩ := mt.1.1.2.2 B (mm.1.1.output_mem_of_pairMember aB)
    have eV := mR.1.1.1.2 A V'' V (h.diagram.comp _ _ _ _ _ _ mRT ft fr _ _ _ aB BV) av
    have bV : Rd_entry_d B V fT := eV ▸ BV
    have βV := (Smap_d.member_l I Z hw st sm mt (fixT β.val βT) bV).mp βB
    exact avoid β (mem.mp βV) βD
  · intro l q il lq R v vR
    obtain_dep ⟨row,zv,f,rf,fb,fix⟩ := tail l q il lq R v vR
    have rk := Q.name_counted_height_l CM R (view.counted l q lq)
    have rL : Rd_entry_d R.k.val f L₀.val := eL.symm ▸ (legs _ _ rk).mp rf
    obtain_dep ⟨_,f₀,_,_,ef⟩ := cl_image_entry_pull_l K k e ei full rL
    change f₀.val = f at ef
    exact_pack ⟨en.symm ▸ row,eg.symm ▸ zv,f₀,ef.symm ▸ rL,eg.symm ▸ ef.symm ▸ rf,ef.symm ▸ fb,ef.symm ▸ fix⟩

end YesMetaZFC.SetTheory.Pmax
