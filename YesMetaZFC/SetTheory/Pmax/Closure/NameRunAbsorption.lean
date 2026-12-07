import YesMetaZFC.SetTheory.Pmax.Closure.NameCoverDense
import YesMetaZFC.SetTheory.Pmax.Closure.GenericHistory
import YesMetaZFC.SetTheory.Pmax.Closure.GenericAbsorption

/-! # 原名称运行在任意实际泛型中的吸收与取值 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive Relative LargeCardinal Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

/-- 原生证书随实际根腿运输。正负决定在同一个泛型标记行读取。 -/
theorem Co_generic_root_d.name_cover_value_l (W : M.Models ZF)
    {ω Ω z B R p X b V U τ : M.Domain} {G : M.Domain → Prop}
    (gen : Generic_d M B R B G) (ZE : (extension_l M W B R B G).Models ZF)
    (j : M.Domain → (extension_l M W B R B G).Domain) (ji : Function.Injective j)
    (jf : ∀ a y, (extension_l M W B R B G).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (gv : ∀ a, Gval_d M B R B G a (j a))
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (ow : (extension_l M W B R B G).IsOmega (j ω))
    (zero : ∀ t, ¬ M.mem t z) (ord : Co_pmax_poset_d W ω Ω z B R)
    (tables : Co_name_tables_d W B R B τ Ω V U) (P : Co_pmax_condition_d W ω Ω z p)
    {A T Q F H u Y : (extension_l M W B R B G).Domain}
    (root : Co_generic_root_d W ZE j G A P T Q F H u Y)
    (cert : Cl_name_cover0_d ω z P.D P.c P.k.val P.J.val P.a.val B V U X b) :
    let E := extension_l M W B R B G
    ∃ X' b', Rd_entry_d (j X) X' u ∧ (∀ r, E.mem r X' → ∃ s, j s = r ∧ G s) ∧
      Rd_entry_d (j b) b' u ∧ E.MemberSubset b' (j Ω) ∧
      ∀ y, Qval_d M B R B G τ y →
        (∀ α, E.mem α (j Ω) → (E.mem α b' ↔ E.mem α y)) ∧
        (E.MemberSubset y (j Ω) → b' = y) := by
  dsimp only
  let E := extension_l M W B R B G
  let k := ZF.modelsKP W
  let K := ZF.modelsKP ZE
  let I := kp_pair_l K
  have mem {a b : M.Domain} := image_member_l j ji jf (a := a) (b := b)
  have rd := image_entry_iff_l j ji jf (KP.exists_pair k) ZE.1
  obtain_dep ⟨xD,bD,sub,family,read⟩ := cl_name_cover0_iff_l.mp cert
  obtain_dep ⟨_,_,_,_,d,S,_,_,_,_,tr,sm,cone,_,zu,ku,_,_,tailfix⟩ := root.terminal
  have src := image_smem_l j ji jf k K P.src
  have fm := cone.elementary _ _ _ _ _ zu root.history.first src.1
  obtain_dep ⟨X',_,edge⟩ := fm.1.1.2.2 (j X) (mem.mpr xD)
  obtain_dep ⟨b',_,readB⟩ := fm.1.1.2.2 (j b) (mem.mpr bD)
  have absorb := root.absorb_family_l W ZE j ji jf wf hw ow zero ord gen P edge
    (fun r h => (family r h).2) (by
      intro s U₀ v av r X₀ xt rx _
      obtain_dep ⟨X₁,b₁,xt₁,_,qualify,_⟩ := read s ((ord.carrier s).mpr ⟨U₀⟩) v av
      obtain_dep ⟨_,row⟩ := P.row_l W wf hw
      obtain_dep ⟨_,_,_,_,h,last,tip,_,s₀,zv,_,_⟩ := cl_chain_archive_read_l W hw P U₀ row av
      have em := h.diagram.elementary _ _ _ _ _ _ _ _ _ zv h.first tip P.src.1 s₀.1
      have eq := em.1.1.1.2 X X₀ X₁ xt xt₁
      exact (ord.carrier r).mp (qualify r (eq ▸ rx)))
  have sub₀ : E.MemberSubset (j b) (j P.k.val) := by
    intro x xb
    obtain ⟨a,ab,rfl⟩ := (jf b x).mp xb
    exact mem.mpr (sub a ab)
  have sub' := (fm.subset_l ZE ow (image_transitive_l j jf P.transitive) tr src sm readB ku).mp sub₀
  refine_pack ⟨X',b',edge,absorb,readB,sub',fun y τy => ?_⟩
  have bit (α : E.Domain) (αk : E.mem α (j Ω)) : E.mem α b' ↔ E.mem α y := by
    -- 选高度超过当前位的实际泛型标记，在原档案中读出决定条件。
    obtain ⟨a,ak,rfl⟩ := (jf Ω α).mp αk
    obtain_dep ⟨I₀,subI,cof,mark⟩ := root.markers
    obtain_dep ⟨i,iI,ai⟩ := cof (j a) (mem.mpr ak)
    obtain_dep ⟨r,gr,U₀,sr,rfl⟩ := (mark i).mp iI
    have rk := subI (j U₀.k.val) iI
    obtain_dep ⟨v,av⟩ := root.archives r U₀ sr
    obtain_dep ⟨X₀,b₀,xt,bt,_,test⟩ := read r ((ord.carrier r).mpr ⟨U₀⟩) v av
    obtain_dep ⟨_,row⟩ := P.row_l W wf hw
    obtain_dep ⟨_,height,_,_,old,last,tip,tr₀,sm₀,zv,κv,_⟩ := cl_chain_archive_read_l W hw P U₀ row av
    obtain ⟨w₀,bits⟩ := cl_name_marker_bits0_iff_l.mp test
    obtain_dep ⟨s,sX,sH,yes,no⟩ := bits a (height.symm ▸ mem.mp ai)
    have same := root.prefixes r gr U₀ sr v av (j U₀.k.val) (mem.mpr last.predecessor_mem)
    have atR := (same.model _).mp ((rd ..).mp tip)
    have forward := old.diagram.order.forward _ _ (old.diagram.map_bound_l W zv)
    have zR := (same.arrows _ (forward.imp (congrArg j) mem.mpr) _).mp ((co_history_leg_iff_l W ZE j ji jf).mp zv)
    obtain_dep ⟨h,ih⟩ := (cone.domain _).mp rk
    have smR := image_smem_l j ji jf k K sm₀
    have mR := root.history.diagram.elementary _ _ _ _ _ _ _ _ _ zR root.history.first atR src.1 smR.1
    have hm := cone.elementary _ _ _ _ _ ih atR smR.1
    have factor {c c₁ : M.Domain} {c₂ : E.Domain}
        (c₀ : Rd_entry_d c c₁ (v 14)) (c₁u : Rd_entry_d (j c) c₂ u) :
        Rd_entry_d (j c₁) c₂ h := by
      have cc := (rd ..).mp c₀
      obtain_dep ⟨t,_,ct⟩ := hm.1.1.2.2 (j c₁) (mR.1.1.output_mem_of_pairMember cc)
      exact (fm.1.1.1.2 _ _ _ (cone.commute _ _ _ _ _ zR zu ih _ _ _ cc ct) c₁u) ▸ ct
    -- 末腿固定这一位及其行内可数的决定条件。
    have aa := tailfix _ _ _ _ _ zR ((rd ..).mp κv) ai ih
    have inBit : E.mem (j a) b' ↔ M.mem a b₀ :=
      (Smap_d.member_l I ZE ow smR sm hm aa (factor bt readB)).symm.trans mem
    have hc := (kh_counted_image_l W.1 ZE.1 j ji jf).mp sH
    have fixed := hc.fixed_l ZE ow (image_transitive_l j jf tr₀) tr smR sm hm (mem.mpr w₀)
    have inX := (Smap_d.member_l I ZE ow smR sm hm fixed (factor xt edge)).mp (mem.mpr sX)
    obtain_dep ⟨s',eq,gs'⟩ := absorb (j s) inX
    have gs : G s := ji eq ▸ gs'
    have eval := tables.value G gen y (j a) a τy (gv a) ak
    refine ⟨fun h => eval.1.mpr ⟨s,gs,yes (inBit.mp h)⟩,?_⟩
    intro hy
    apply Classical.byContradiction
    intro hb
    exact (eval.2.mpr ⟨s,gs,no (fun ha => hb (inBit.mpr ha))⟩) hy
  exact ⟨bit,fun subY => ZE.1.eq_of_same_members _ _ fun α =>
    ⟨fun hb => (bit α (sub' α hb)).mp hb,fun hy => (bit α (subY α hy)).mpr hy⟩⟩

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "N" => InnerModel.Relative.lr_model_l Z
local_alias "W" => InnerModel.Relative.lr_model_zf_l Z

/-- 任意实际泛型命中原 L(ℝ) 的名称覆盖稠密集。同一套实际泛型历史覆盖扩张中的所有 Ω 子集。 -/
theorem co_pmax_name_run_value_lr_l {ω Ω Λ m B₀ K₀ z : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (zero : ∀ x, ¬ M.mem x z)
    (hΩ : M.IsHartogsNumber I Ω ω) (hΛ : M.IsOrdinal Λ) (wΛ : M.mem ω Λ)
    (cof : ∀ a, M.mem a Λ → ∃ c, M.mem c Λ ∧ M.mem a c ∧ Woodin_d I c)
    (Λm : M.mem Λ m) (meas : Measurable_d I m) (baire : Baire_d I ω B₀) (tc : Tc_d B₀ K₀) :
    ∃ w k z₀ B R : (N).Domain, w.val = ω ∧ k.val = Ω ∧ z₀.val = z ∧ Co_pmax_poset_d W w k z₀ B R ∧
      ∀ G, Generic_d N B R B G →
        let E := extension_l N W B R B G
        ∃ ZE : E.Models ZF, ∃ j : (N).Domain → E.Domain, ∃ A,
          Function.Injective j ∧ (∀ a y, E.mem y (j a) ↔ ∃ x, (N).mem x a ∧ j x = y) ∧
          (∀ a, Gval_d N B R B G a (j a)) ∧ E.IsOmega (j w) ∧
          E.IsHartogsNumber (kp_pair_l (ZF.modelsKP ZE)) (j k) (j w) ∧
          E.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZE)) (j k) ∧
          (∀ q, G q → ∀ P : Co_pmax_condition_d W w k z₀ q,
            ∃ T Q F H u Y, Co_generic_root_d W ZE j G A P T Q F H u Y) ∧
          ∀ y, E.MemberSubset y (j k) →
            ∃ q b, G q ∧ ∃ P : Co_pmax_condition_d W w k z₀ q, (N).mem b P.D ∧
              ∃ T Q F H u Y, Co_generic_root_d W ZE j G A P T Q F H u Y ∧ Rd_entry_d (j b) y u := by
  obtain_dep ⟨w,k,z₀,B,R,ew,ek,ez,ord,outer,history⟩ :=
    co_pmax_history_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc
  let e : (N).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef := lr_inclusion_full_l Z
  have mem {a b : (N).Domain} := image_member_l e ei ef (a := a) (b := b)
  have wfN : WellFounded (N).mem := Subrelation.wf (fun h => mem.mpr h) (InvImage.wf e wf)
  have zeroN : ∀ t, ¬ (N).mem t z₀ := fun t tz =>
    zero (e t) (Eq.mp (congrArg (M.mem (e t)) ez) (mem.mpr tz))
  obtain_dep ⟨w₀,_,eω,_,nw,_,_⟩ := lr_hc_agreement_l Z hw hΩ
  have weq : w₀ = w := Subtype.ext (eω.trans ew.symm)
  subst w₀
  refine_pack ⟨w,k,z₀,B,R,ew,ek,ez,ord,fun G gen => ?_⟩
  dsimp only
  obtain_dep ⟨ZE,j,_,ji,jf,gv,_,ow,ok,reg,A,_,_,_,roots,_⟩ := history G gen
  refine_pack ⟨ZE,j,A,ji,jf,gv,ow,ok,reg,roots,fun y yk => ?_⟩
  obtain_dep ⟨τ,name,τy⟩ := value_name_l y
  obtain_dep ⟨V,U,D,tables,read,dense⟩ :=
    co_pmax_name_cover_dense_lr_l CM wf hw zero hΩ hΛ wΛ cof Λm meas baire tc ew ek ez ord outer name
  obtain_dep ⟨p,gp⟩ := gen.inhabited
  let ψ : UnarySchema 1 := {code := .mem 0 1}
  let ρ : Env N 1 := ⟨fun _ => D,fun _ => D⟩
  have test q : ψ.denote ρ q ↔ (N).mem q D := Iff.rfl
  obtain_dep ⟨q,gq,qd⟩ := generic_pick_l W gen ⟨1,ψ,ρ,test⟩ gp (dense p (gen.proper p gp).1)
  obtain_dep ⟨qB,pick⟩ := (read q).mp qd
  obtain ⟨P⟩ := (ord.carrier q).mp qB
  obtain_dep ⟨X,b,cert⟩ := (cl_name_pick0_iff_l W P).mp pick
  obtain_dep ⟨T,Q,F,H,u,Y,root⟩ := roots q gq P
  obtain_dep ⟨_,b',_,_,readB,_,value⟩ :=
    root.name_cover_value_l W gen ZE j ji jf gv wfN nw ow zeroN ord tables P cert
  have eq := (value y τy).2 yk
  exact_pack ⟨q,b,gq,P,(cl_name_cover0_iff_l.mp cert).2.1,T,Q,F,H,u,Y,root,eq ▸ readB⟩

end YesMetaZFC.SetTheory.Pmax
