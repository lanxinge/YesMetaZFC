import YesMetaZFC.SetTheory.Collapse.MembershipRank
import YesMetaZFC.SetTheory.Pmax.Closure.CommonLos

/-! # 从共同临界初段解码原始关系行的遗传可数域 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}}

variable (K : M.Models KP) in
set_predicate Cl_hc_rank0_d / cl_hc_rank0_m (A θ F) in M using K, K.1 :=
  ⟪fn0_sat_l(A,θ,F) ∧ ∀ x ∈ A, ∀ y ∈ A, x ∈ y → ∀ ξ ∈ θ, ∀ η ∈ θ,
    rd_entry0_sat_l(x,ξ,F) → rd_entry0_sat_l(y,η,F) → ξ ∈ η⟫

variable (K : M.Models KP) in
set_predicate Cl_hc_ranks_d / cl_hc_ranks_m (ω κ) in M using K, K.1 :=
  ⟪∀ A, Formula.satisfies_isTransitive_iff(A) → (∃ f, Co_inj0_d(A,ω,f)) →
    ∃ θ ∈ κ, ∃ F, Cl_hc_rank0_d(A,θ,F)⟫

/-- 同一个弱工作行的可数传递域有严格低于其第一不可数序数的内部秩。 -/
theorem cl_hc_ranks_l (K : M.Models KP) (sep : Sep_schema_d M)
    (wf : WellFounded M.mem) {ω κ : M.Domain} (hw : M.IsOmega ω)
    (height : M.IsHartogsNumber (kp_pair_l K) κ ω) : Cl_hc_ranks_d ω κ := by
  intro A tr h
  obtain_dep ⟨θ,F,ord,fn,onto,dec⟩ := kp_set_membership_rank_l K sep wf A
  obtain_dep ⟨f,hf⟩ := h
  have count := co_relation_image_bound_l K (R := F) (hw.isOrdinal K)
    ⟨f,(co_inj0_iff_l K).mp hf⟩ onto (fun x y z hx hy hz xy xz => fn.2.2 x hx y hy z hz xy xz)
  exact ⟨θ,(height.2 θ ord).mpr count,F,fn,fun x _ y _ xy ξ _ η _ hx hy => dec x y ξ η hx hy (.single xy)⟩

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 秩取值落在已解码的临界初段时，按该初段归纳得到整个内部传递域的实际坍塌。 -/
theorem cl_hc_rank_collapse_l {W T B b : M.Domain}
    (ne : ∃ x, M.mem x W)
    (below : ∀ x, M.mem x B ↔ M.mem x W ∧ Rd_entry_d x b T)
    (initial : Cl_initial_d B W T)
    (wf : WellFounded (fun x y : {x // M.mem x B} => Rd_entry_d x.val y.val T))
    (ext : Extensional (smdl_structure_l I (R := T) ne))
    (A θ F : (smdl_structure_l I (R := T) ne).Domain)
    (tr : (smdl_structure_l I (R := T) ne).TransitiveSet A) (th : Rd_entry_d θ.val b T)
    (rank : Cl_hc_rank0_d A θ F) :
    ∃ D Y e, (∀ x, M.mem x D ↔ M.mem x W ∧ Rd_entry_d x A.val T) ∧
      Cl_initial_d D W T ∧ Wc_iso_d D T Y e := by
  let N := smdl_structure_l I (R := T) ne
  let ρ : Env M 2 := ⟨Fin.cases A.val (fun _ => T),fun _ => W⟩
  let φ : Delta0UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2),delta0 := deltaₛ rd_entry0_delta_l ..}
  obtain_dep ⟨D,cut⟩ := KP.separation_exists_d K φ ρ W
  have d x : M.mem x D ↔ M.mem x W ∧ Rd_entry_d x A.val T :=
    (cut x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  let x₀ (x : {x // M.mem x D}) : N.Domain := ⟨x.val,((d x.val).mp x.property).1⟩
  have xa (x : {x // M.mem x D}) : N.mem (x₀ x) A := ((d x.val).mp x.property).2
  have down : Cl_initial_d D W T := ⟨fun x hx => ((d x).mp hx).1,fun x xd y yw yx =>
    (d y).mpr ⟨yw,tr ⟨x,((d x).mp xd).1⟩ ((d x).mp xd).2 ⟨y,yw⟩ yx⟩⟩
  let r := fun x y : {x // M.mem x D} => Rd_entry_d x.val y.val T
  have good : WellFounded r := by
    have drop (t : N.Domain) (tθ : N.mem t θ) : M.mem t.val B :=
      initial.2 θ.val ((below θ.val).mpr ⟨θ.property,th⟩) t.val t.property tθ
    have access (t : {x // M.mem x B}) (acc : Acc (fun x y : {x // M.mem x B} => Rd_entry_d x.val y.val T) t) :
        ∀ x : {x // M.mem x D}, Rd_entry_d (x₀ x) ⟨t.val,((below t.val).mp t.property).1⟩ F → Acc r x := by
      induction acc with
      | intro t _ ih =>
        intro x xt
        refine .intro x fun y yx => ?_
        obtain_dep ⟨s,sθ,ys⟩ := rank.1.2.1 (x₀ y) (xa y)
        have tθ := (rank.1.bound_l xt).2
        have st := rank.2 (x₀ y) (xa y) (x₀ x) (xa x) yx s sθ _ tθ ys xt
        exact ih ⟨s.val,drop s sθ⟩ st y ys
    refine ⟨fun x => ?_⟩
    obtain_dep ⟨t,tθ,xt⟩ := rank.1.2.1 (x₀ x) (xa x)
    exact access ⟨t.val,drop t tθ⟩ (wf.apply ⟨t.val,drop t tθ⟩) x xt
  have well : Wf_rel_d D T := by
    intro U sub
    rintro ⟨x,hx⟩
    have pick (x : {x // M.mem x D}) (hx : M.mem x.val U) :
        ∃ y, M.mem y U ∧ ∀ z, M.mem z U → ¬ Rd_entry_d z y T := by
      induction x using good.induction with
      | h x ih =>
        by_cases h : ∃ y, M.mem y U ∧ Rd_entry_d y x.val T
        · obtain_dep ⟨y,hy,yx⟩ := h
          exact ih ⟨y,sub y hy⟩ yx hy
        · exact ⟨x.val,hx,fun y hy yx => h ⟨y,hy,yx⟩⟩
    exact pick ⟨x,sub x hx⟩ hx
  have extend : Wc_ext_d D T := by
    intro x xd y yd eq
    let a := x₀ ⟨x,xd⟩
    let b := x₀ ⟨y,yd⟩
    exact congrArg Subtype.val (ext.eq_of_same_members a b fun t =>
      ⟨fun ta => (eq t.val (down.2 x xd t.val t.property ta)).mp ta,
        fun tb => (eq t.val (down.2 y yd t.val t.property tb)).mpr tb⟩)
  obtain_dep ⟨Y,e,iso⟩ := wc_iso_exists_l K (ZF.separates_l Z) well extend
  exact_pack ⟨D,Y,e,d,down,iso⟩

/-- 共同商的一个原始行保留内部有界秩，因而其全部内部可数传递域可以解码。 -/
theorem cl_common_hc_l {ω δ X Y S c U R G o P C T W k b B : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω) (cover : Cl_work_cover_d Z ω δ X)
    (src : Smem_d I c Y S) (tr : M.TransitiveSet Y) (yX : M.mem Y X) (dX : M.mem δ X)
    (kp : (smdl_structure_l I (R := S) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := S) src.1.2.1)) (ωY : M.mem ω Y) (δY : M.mem δ Y)
    (nw : (smdl_structure_l I (R := S) src.1.2.1).IsOmega ⟨ω,ωY⟩)
    (height : (smdl_structure_l I (R := S) src.1.2.1).IsHartogsNumber (kp_pair_l kp) ⟨δ,δY⟩ ⟨ω,ωY⟩)
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R o G P C T)
    (row : ∀ x, M.mem x W ↔ ∃ f, M.mem f G ∧ Fn0_d δ Y f ∧ Rd_entry_d f x P)
    (kb : Rd_entry_d k b P) (read : ∀ n y, Rd_entry_d n y k ↔ M.mem n δ ∧ y = δ) (bW : M.mem b W)
    (initial : Cl_initial_d B W T) (below : ∀ x, M.mem x B ↔ M.mem x W ∧ Rd_entry_d x b T)
    (well : WellFounded (fun x y : {x // M.mem x B} => Rd_entry_d x.val y.val T)) :
    let N := smdl_structure_l I (R := T) (show ∃ x, M.mem x W from ⟨b,bW⟩)
    N.Models KP ∧ ∃ w : N.Domain, (∃ g, M.mem g G ∧ Rd_entry_d g w.val P ∧
      ∀ n y, Rd_entry_d n y g ↔ M.mem n δ ∧ y = ω) ∧ N.IsOmega w ∧
      ∀ A : N.Domain, N.TransitiveSet A → (∃ f, Co_inj0_d A w f) →
      ∃ D Y e, (∀ x, M.mem x D ↔ M.mem x W ∧ Rd_entry_d x A.val T) ∧ Cl_initial_d D W T ∧ Wc_iso_d D T Y e := by
  let ne : ∃ x, M.mem x W := ⟨b,bW⟩
  let L := smdl_structure_l I (R := S) src.1.2.1
  let N := smdl_structure_l I (R := T) ne
  have kp' := cl_common_models_l Z hw cover src tr yX dX u rel pool model row ne kp
  obtain_dep ⟨g,s,gg,gY,gs,gc⟩ := cl_common_constant_class_l Z hw cover yX dX ωY pool model.map
  let w : N.Domain := ⟨s,(row s).mpr ⟨g,gg,gY,gs⟩⟩
  let ρ : Env L 2 := ⟨Fin.cases ⟨ω,ωY⟩ (fun _ => ⟨δ,δY⟩),fun _ => ⟨ω,ωY⟩⟩
  let η : Env N 2 := ⟨Fin.cases w (fun _ => ⟨b,bW⟩),fun _ => w⟩
  have kg := model.map.projection.input_mem_of_pairMember kb
  have kY : Fn0_d δ Y k := (model.map.functions k kg).retarget_l (fun i y e => ((read i y).mp e).2.symm ▸ δY)
  let f : Fin 2 → M.Domain := Fin.cases g (fun _ => k)
  have const i s (sd : M.mem s δ) : Rd_entry_d s (ρ.bound i).val (f i) :=
    Fin.cases ((gc s ω).mpr ⟨sd,rfl⟩) (fun _ => (read s δ).mpr ⟨sd,rfl⟩) i
  have move (φ : Formula 1 2) (cl : φ.FreeClosed) :=
    cl_common_constant_truth_l Z hw cover src tr yX dX u rel pool model row ne φ cl ρ η f
      (Fin.cases gg fun _ => kg) (Fin.cases gY fun _ => kY) (Fin.cases gs fun _ => kb) const
  have wfL : WellFounded L.mem := Subrelation.wf (fun h => (smem_member_l I src.1 src.2 _ _).mp h)
    (InvImage.wf (Subtype.val : L.Domain → M.Domain) wf)
  have ranks := cl_hc_ranks_l kp sep wfL nw height
  have after := (cl_hc_ranks_sat_l kp' η (.bound 0) (.bound 1)).mp
    ((move (cl_hc_ranks_m (.bound 0) (.bound 1)) (cl_hc_ranks_m_freeClosed _ _ rfl rfl)).mp
      ((cl_hc_ranks_sat_l kp ρ (.bound 0) (.bound 1)).mpr ranks))
  refine ⟨kp',w,⟨g,gg,gs,gc⟩,(Formula.satisfies_isOmega_iff η (.bound 0)).mp
    ((move (Formula.isOmega (.bound 0)) (Formula.isOmega_freeClosed _ rfl)).mp
      ((Formula.satisfies_isOmega_iff ρ (.bound 0)).mpr nw)),fun A trA small => ?_⟩
  obtain_dep ⟨θ,th,F,h⟩ := after A trA small
  exact cl_hc_rank_collapse_l Z ne below initial well kp'.1 A θ F trA th h

end YesMetaZFC.SetTheory.Pmax

namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 引理 4.1 在实际同时后继的每个原始行成立。源内第一不可数序数由原条件末腿给出。 -/
theorem Cl_limit_row_table_d.successor_hc_l {ω Ω z δ a E F N J X U R G c P C T D k b B i Y W : M.Domain}
    (wf : WellFounded M.mem) (hw : M.IsOmega ω)
    (h : Cl_limit_row_table_d CM ω Ω z δ a E F N J X)
    (u : Sf_ultra_d X δ U) (rel : Rd_fun_d .mem X X X R)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R c G P C T)
    (raw : Cl_raw_row_table_d CM ω δ N C T P G D k b B)
    (well : WellFounded (fun x y : {x // M.mem x B} => Rd_entry_d x.val y.val T))
    (iy : Rd_entry_d i Y N) (iw : Rd_entry_d i W D) :
    let N' := smdl_structure_l I (R := T) (show ∃ x, M.mem x W from ⟨b,(raw.critical i W iw).2.1⟩)
    N'.Models KP ∧ ∃ w : N'.Domain, (∃ g, M.mem g G ∧ Rd_entry_d g w.val P ∧
      ∀ n y, Rd_entry_d n y g ↔ M.mem n δ ∧ y = ω) ∧ N'.IsOmega w ∧
      ∀ A : N'.Domain, N'.TransitiveSet A → (∃ f, Co_inj0_d A w f) →
        ∃ D Y e, (∀ x, M.mem x D ↔ M.mem x W ∧ Rd_entry_d x A.val T) ∧ Cl_initial_d D W T ∧ Wc_iso_d D T Y e := by
  have iω := (h.models.2 i).mpr ⟨Y,iy⟩
  obtain_dep ⟨L,il⟩ := (h.ideals.2 i).mp iω
  obtain_dep ⟨j,s,jω⟩ := hw.1.2 i iω
  obtain_dep ⟨V,jv⟩ := (h.models.2 j).mp jω
  obtain_dep ⟨J',jj⟩ := (h.ideals.2 j).mp jω
  have yX := (h.union Y).mpr ⟨j,jω,V,jv,(h.link s.predecessor_mem iy il jv jj).1⟩
  obtain_dep ⟨d,R₀,Q,work,sep,ωY,nw,height⟩ := h.theory i Y L iy il
  have dX := (h.union δ).mpr ⟨i,iω,Y,iy,work.kappa_mem⟩
  obtain_dep ⟨kb,bW,initial,below⟩ := raw.critical i W iw
  exact cl_common_hc_l Z wf hw (cl_work_cover_chain_l CM hw h) work.model work.transitive yX dX work.kp
    sep ωY work.kappa_mem nw height u rel pool model (raw.read i Y W iy iw).2 kb raw.critical_const bW initial below well

end YesMetaZFC.SetTheory.Pmax
