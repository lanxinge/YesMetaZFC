import YesMetaZFC.SetTheory.Stationary.CountableSharpMeasured
import YesMetaZFC.Model.Forcing.Ground.Ordinals
import YesMetaZFC.SetTheory.Stationary.CountableSharpHeight
import YesMetaZFC.Model.SetTheory.Nonstandard.StandardCut

section _merged_0_CountableSharpOuterLong
/-! # 原蓝图在共同外扩张的任意实际序数长度上外部良基 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u v w
variable {M : Structure.{u}} {E : Structure.{v}}

/-- 外层序数的完整检查坐标。实际强迫扩张由无新序数定理供应此条件。 -/
noncomputable def Cr_ordinal_cover_d (e : M.Domain → E.Domain) : Prop :=
  ∀ α, E.IsOrdinal α → ∃ β, M.IsOrdinal β ∧ e β = α

theorem cr_ordinal_cover_l (z : M.Models ZF) {B T b : M.Domain} (O : Cond_order_d M B T b)
    {G : M.Domain → Prop} (g : Generic_d M B T b G)
    (e : M.Domain → (extension_l M z B T b G).Domain) (eg : ∀ a, Gval_d M B T b G a (e a)) :
    Cr_ordinal_cover_d e := by
  obtain_dep ⟨p,hp⟩ := g.inhabited
  obtain_dep ⟨k,ck,_,_,ord⟩ := check_map_ordinals_l O z g hp
  have eq : k = e := funext fun a => (gval_check_map_l O z g hp k ck a (e a)).mp (eg a)
  exact eq ▸ fun α ha => (ord α).mp ha

variable {U : Structure.{w}} {F : Structure} (z : U.Models ZFC)
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))

/-- 指标 α 的全部成员通过满成员图与外部长度逐字对应；原子由外层实际蓝图成员读取。 -/
noncomputable def Cr_outer_long_d (ω A : U.Domain) (l : U.Domain → F.Domain) (D : F.Domain) : Prop :=
  ∃ C T, Scode_d I ω C ∧ U.IsCartesianProduct I T C ω ∧
    ∀ γ, F.IsOrdinal γ → ∃ α, U.IsOrdinal α ∧ l α = γ ∧
      (∀ x, F.mem x γ ↔ ∃ a, U.mem a α ∧ l a = x) ∧
      Bl_wf_d (ZFC.models_zf_l z) ω A α T (fun a => F.mem (l a) D)

noncomputable def Cr_sharp_external_d (e : M.Domain → E.Domain) (ω A : U.Domain) (l : U.Domain → F.Domain)
    (D : F.Domain) : Prop :=
  Cr_ordinal_cover_d e → (∀ a, M.IsOrdinal a → Acc M.mem a) → Cr_outer_long_d z ω A l D

/-- 同一个 SH32 蓝图的秩界在 V[H] 内产生。地面序数的外部可达性已足够，不要求
    整个共同外扩张外部良基，外层也不必保留原可测基数的不可数性。 -/
theorem cr_long_outer_l (zM : M.Models ZF) (zE : E.Models ZF)
    {B T b : M.Domain} (O : Cond_order_d M B T b) {g : M.Domain → Prop}
    (gen : Generic_d M B T b g) (zU : (extension_l M zM B T b g).Models ZFC)
    {S V c : E.Domain} (OE : Cond_order_d E S V c) {s : E.Domain → Prop}
    (outer : Generic_d E S V c s)
    (e : M.Domain → E.Domain) (j : E.Domain → (extension_l E zE S V c s).Domain)
    (jg : ∀ a, Gval_d E S V c s a (j a))
    (k : M.Domain → (extension_l M zM B T b g).Domain)
    (kg : ∀ a, Gval_d M B T b g a (k a)) (ki : Function.Injective k)
    (kf : ∀ a x, (extension_l M zM B T b g).mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x)
    (l : (extension_l M zM B T b g).Domain → (extension_l E zE S V c s).Domain)
    (lf : ∀ a x, (extension_l E zE S V c s).mem x (l a) ↔
      ∃ y, (extension_l M zM B T b g).mem y a ∧ l y = x)
    (fix : ∀ a, Acc M.mem a → l (k a) = j (e a))
    (cover : Cr_ordinal_cover_d e) (wf : ∀ a, M.IsOrdinal a → Acc M.mem a)
    {ω A : (extension_l M zM B T b g).Domain} {D : (extension_l E zE S V c s).Domain}
    (long : Cr_long_d zU ω A (fun a => (extension_l E zE S V c s).mem (l a) D)) :
    Cr_outer_long_d zU ω A l D := by
  let U := extension_l M zM B T b g
  have ordK := cr_ordinal_cover_l zM O gen k kg
  have ordJ := cr_ordinal_cover_l zE OE outer j jg
  have accK (a : M.Domain) (ha : Acc M.mem a) : Acc U.mem (k a) := by
    induction ha with
    | intro a _ ih =>
      refine .intro _ (fun x hx => ?_)
      obtain ⟨b,hb,rfl⟩ := (kf a x).mp hx
      exact ih b hb
  have restrict (β : U.Domain) (hβ : U.IsOrdinal β) :
      _root_.WellFounded (fun x y : {a // U.mem a β} => U.mem x.val y.val) := by
    obtain ⟨b,ob,rfl⟩ := ordK β hβ
    have lift (x : U.Domain) (hx : Acc U.mem x) :
        ∀ a : U.mem x (k b), Acc (fun p q : {a // U.mem a (k b)} => U.mem p.val q.val) ⟨x,a⟩ := by
      induction hx with
      | intro x _ ih =>
        exact fun _ => .intro _ (fun y hy => ih y.val hy y.property)
    exact ⟨fun x => lift x.val ((accK b (wf b ob)).inv x.property) x.property⟩
  obtain_dep ⟨C,T,codes,labels,ranks⟩ := long
  refine ⟨C,T,codes,labels,fun γ og => ?_⟩
  obtain ⟨a,oa,rfl⟩ := ordJ γ og
  obtain ⟨b,ob,rfl⟩ := cover a oa
  have o := image_ordinal_l k ki kf zM.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l zU))) ob
  obtain_dep ⟨types,β,oβ,r,down⟩ := ranks (k b) o
  have eq := fix b (wf b ob)
  exact ⟨k b,o,eq,fun x => eq ▸ lf (k b) x,types.wf_l _
    (Subrelation.wf (fun h => down _ _ h) (InvImage.wf r (restrict β oβ)))⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_0_CountableSharpOuterLong

section _merged_1_CountableSharpFinish
/-! # 由真实共同泛型构造同一个 sharp -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "J" => kp_pair_l (ZF.modelsKP NZ)

/-- 地面码在左蓝图中的实际迹与全乘积顶条件取值方程。 -/
noncomputable def Cr_sharp_ground_d (e : M.Domain → E.Domain) (W ω δ B T σ : M.Domain) (BN : E.Domain) : Prop :=
  ∀ u : M.Domain, M.mem u W → ∀ {o σw σδ σr : M.Domain}, (∀ x, ¬ M.mem x o) →
    Check_d M o ω σw → Check_d M o δ σδ → Check_d M o u σr →
    (E.mem (e u) BN ↔ Forces_d M B T B (cr_sharp_m (.bound 0) (.bound 1) (.bound 2) (.bound 3))
      (⟨fun i => [σw,σ,σδ,σr].get i,fun _ => σ⟩ : Env M 4) o)

/-- 共同外层中，两份实际成员图及地面低秩码的交换关系。 -/
noncomputable def Cr_sharp_common_maps_d {F : Structure} {V : Structure} (e : M.Domain → E.Domain)
    (j : E.Domain → F.Domain) (l : V.Domain → F.Domain) (k : M.Domain → V.Domain)
    (W : M.Domain) : Prop :=
  Function.Injective j ∧
  (∀ a x, F.mem x (j a) ↔ ∃ b, E.mem b a ∧ j b = x) ∧
  Function.Injective l ∧
  (∀ a x, F.mem x (l a) ↔ ∃ b, V.mem b a ∧ l b = x) ∧
  ∀ a, M.mem a W → l (k a) = j (e a)

/-- 从实际共同模型内部选择比较高度，保留原 B_N 和原全乘积的 sharp。 -/
theorem cr_sharp_finish_l (z : E.Models ZF) (e : M.Domain → E.Domain)
    (ei : Function.Injective e) (ef : ∀ a x, E.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
    {Ht : E.Domain} (hits : ∀ x, E.mem x Ht ↔ ∃ p, G p ∧ e p = x)
    (inc : ∀ i j δ ε, M.SuccessorOf j i → Rd_entry_d i δ η → Rd_entry_d j ε η → M.mem δ ε)
    (meas : Measurable_d I m) (acc : Acc M.mem W) {β : M.Domain} (βm : M.mem β m)
    {A₀ q C R₀ C₀ S₀ j₀ D f A BN P₀ F₀ : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e W A₀ q C R₀) (iso : Wc_iso_d C R₀ P₀ F₀)
    (lo : Wc_iso_d C₀ S₀ D f) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP z)) j₀ C₀ C)
    {b t w r s Y c H₀ g₀ R₁ J₀ d V₀ : (N).Domain} (ib : Cr_image_d hZFC h W b) (it : Cr_image_d hZFC h m t)
    (rank : V_d J t b) (within : (N).MemberSubset Y b) (lev : Ja_value_d s t Y) (tc : Tc_d (M := N) r s)
    (src : Smem_d J c Y R₁) (space : Baire_d J w r)
    (measure : Nm_measure_d t V₀) (large : (N).mem H₀ V₀) (ready : Ep_ready_d J w t c Y r r H₀)
    (en : (N).IsSetBijectionFromTo J g₀ t H₀) (incr : (N).IsIncreasingOrdinalSequence J g₀ t)
    (tasks : Cr_task_domain_d J w r J₀) (bp : Bp_set_d J w c Y r r H₀ J₀ d) (ind : Mc_indiscernible_d J w c Y r r H₀)
    {hwY : (N).mem w Y} {hrY : (N).mem r Y} {ny : Nonempty {p // (N).mem p Y}} (zy : (rt_model_l Y ny).Models ZF)
    (nspace : Baire_d (kp_pair_l (ZF.modelsKP zy)) (⟨w,hwY⟩ : (rt_model_l Y ny).Domain) ⟨r,hrY⟩)
    (code : ∀ x : (rt_model_l Y ny).Domain, Op_d (⟨r,hrY⟩ : (rt_model_l Y ny).Domain) x)
    (sY : (rt_model_l Y ny).Domain) (sys : sY.val = s) (all : ∀ x, La_d sY x)
    (nb : Nonempty {p // (N).mem p b}) (model : (rt_model_l b nb).Models ZFC)
    (rel : Cr_rank_iso_d hZFC h e q j₀ f D b)
    (wc : Cr_rank_copy_d hZFC h e q j₀ f w (e ω)) (rc : Cr_rank_copy_d hZFC h e q j₀ f r A)
    (dc : Cr_rank_copy_d hZFC h e q j₀ f d BN)
    (nd : Nonempty {x // E.mem x D}) (modelD : (rt_model_l D nd).Models ZFC)
    (readA : ∀ x, E.mem x A ↔ E.mem x D ∧ Fn0_d (e ω) (e ω) x)
    (tr : E.TransitiveSet P₀) (fixed : E.MemberSubset (e W) P₀)
    (pHeight : ∀ x, E.mem x P₀ ∧ E.IsOrdinal x ↔ E.mem x (e m))
    {np : Nonempty {x // E.mem x P₀}} (modelP : (rt_model_l P₀ np).Models ZFC)
    (trace : ∀ Q, M.mem Q W → ∃ H, E.mem H P₀ ∧ ∀ x, E.mem x H ↔ ∃ p, M.mem p Q ∧ G p ∧ e p = x)
    {B T σ : M.Domain} (product : Fp_product_d Z ω η B T) (name : Rp_name_d Z ω η B σ)
    (bW : M.mem B W) (tW : M.mem T W)
    {S V : E.Domain} (poset : Cc_poset_d hZFC e G ω η B T S V) {g : E.Domain → Prop} (gen : Generic_d E S V S g) :
    let F := extension_l E z S V S g
    ∃ j : E.Domain → F.Domain, ∃ H, F.MemberSubset H (j (e B)) ∧
      let G₀ := fun p => F.mem (j (e p)) H
      let U := extension_l M Z B T B G₀
      ∃ gH : Generic_d M B T B G₀,
        ∃ A_H, Qval_d M B T B G₀ σ A_H ∧
        ∃ (l : U.Domain → F.Domain) (k : M.Domain → U.Domain) (δ : M.Domain) (D_H : U.Domain) (X : F.Domain),
          F.TransitiveSet X ∧ F.mem H X ∧ F.mem (j BN) X ∧ l A_H = j A ∧ l D_H = j BN ∧
          (∃ nx : Nonempty {x // F.mem x X}, (rt_model_l X nx).Models ZFC) ∧
          M.mem δ m ∧ M.mem β δ ∧ Cr_sharp_common_maps_d e j l k W ∧
          (∀ a, Gval_d M B T B G₀ a (k a)) ∧
          U.IsRegularCardinal (kp_pair_l (ZF.modelsKP (preserves_zf_l (product.order_l Z) Z gH))) (k δ) ∧
          (∃ μ, U.mem μ (k δ) ∧
            U.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP (preserves_zf_l (product.order_l Z) Z gH))) A_H μ) ∧
          Cr_sharp_club_d (preserves_zf_l (product.order_l Z) Z gH) (k ω) A_H (k δ) D_H ∧
          Cr_long_d (preserves_zfc_l (product.order_l Z) hZFC gH) (k ω) A_H (fun a => F.mem (l a) (j BN)) ∧
          Cr_sharp_external_d (preserves_zfc_l (product.order_l Z) hZFC gH) e (k ω) A_H l (j BN) ∧
          Cr_sharp_ground_d e W ω δ B T σ BN := by
  let F := extension_l E z S V S g
  let zF := preserves_zf_l poset.order z gen
  let O := product.order_l Z
  let nz := cr_models_zfc_l hZFC h
  obtain_dep ⟨_,above,reg,strong,_⟩ := measurable_fully_jonsson_l hZFC h.omega meas
  let lim := reg.isLimitOrdinal
  have tb := v_transitive_l J rank
  have wW := ZF.v_ordinal_mem_l I Z h.rank above
  obtain_dep ⟨j,ji,jf,jg,H,hH,gH,A_H,av,k,ki,kf,kg,l,li,lf,fix,fixAll,Asame,X,trX,keep,dX,hX,ordX,nx,zX⟩ :=
    cr_common_real_model_l hZFC h z e ei ef hits inc above reg strong acc quot lo map ib rank nb model rel nd modelD readA
      tr fixed modelP trace product name bW tW poset gen
  let G₀ := fun p => F.mem (j (e p)) H
  let V_H := extension_l M Z B T B G₀
  let zH := preserves_zf_l O Z gH
  let z₀ := ZFC.models_zf_l zX
  let i := j ∘ e
  have ii : Function.Injective i := ji.comp ei
  have ifull a x : F.mem x (i a) ↔ ∃ b, M.mem b a ∧ i b = x := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := (jf (e a) x).mp hx
      obtain ⟨b,hb,rfl⟩ := (ef a y).mp hy
      exact ⟨b,hb,rfl⟩
    · rintro ⟨b,hb,rfl⟩
      exact (jf _ _).mpr ⟨e b,(ef _ _).mpr ⟨b,hb,rfl⟩,rfl⟩
  have old a (ha : M.mem a W) : F.mem (i a) X :=
    keep _ ((image_member_l j ji jf).mpr (fixed _ ((image_member_l e ei ef).mpr ha)))
  obtain_dep ⟨c',S',src',th⟩ := zc_inaccessible_l hZFC h.omega above reg strong h.rank
  have native := ZFC.models_zf_l (th.native_l I Z h.omega)
  have σW := name.rank_mem_l Z src' h.rank lim native wW bW product
  obtain_dep ⟨μ,μm,μsize⟩ := cs_low_name_bound_l hZFC h.omega above reg strong h.rank σW acc O gH k ki kf kg av
  let σ₁ : Env M 1 := ⟨fun _ => m,fun _ => m⟩
  let σ₂ : Env (N) 1 := ⟨fun _ => t,fun _ => t⟩
  have regt : (N).IsRegularCardinal J t := (Formula.satisfies_isRegularCardinal_iff J NZ.1 σ₂ .newest).mp
    ((cr_ground_elementary_l hZFC h _ (Formula.isRegularCardinal_freeClosed kpair_convention_l .newest rfl)
      σ₁ σ₂ (fun _ => it)).mp ((Formula.satisfies_isRegularCardinal_iff I Z.1 σ₁ .newest).mpr reg))
  have strongt : (N).IsStrongLimitCardinal J t := (Formula.satisfies_isStrongLimitCardinal_iff J NZ.1 σ₂ .newest).mp
    ((cr_ground_elementary_l hZFC h _ (by simp -implicitDefEqProofs [Formula.isStrongLimitCardinal,
      Formula.cardinalLess,Definitional.Formula.FreeClosed]) σ₁ σ₂ (fun _ => it)).mp
      ((Formula.satisfies_isStrongLimitCardinal_iff I Z.1 σ₁ .newest).mpr strong))
  have wt := ZF.v_ordinal_height_l NZ rank (space.1.isOrdinal (ZF.modelsKP NZ)) ((rel.left w).mpr ⟨e ω,wc⟩)
  obtain_dep ⟨ν,νt,νsize⟩ := ZFC.inaccessible_member_small_l nz space.1 wt regt strongt rank ((rel.left r).mpr ⟨A,rc⟩)
  obtain ⟨ν',νc⟩ := (rel.left ν).mp (ZF.v_ordinal_mem_l J NZ rank νt)
  have νE := (rel.ordinal_l hZFC h (ZF.modelsKP z) tb lo.transitive νc).mp (regt.1.1.mem νt)
  have νF := image_ordinal_l j ji jf z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP zF)) νE
  have νX := dX _ ((image_member_l j ji jf).mpr ((rel.right _).mpr ⟨ν,νc⟩))
  obtain_dep ⟨ξ,ξm,μξ,βξ⟩ : ∃ ξ, M.mem ξ m ∧ (μ = ξ ∨ M.mem μ ξ) ∧ (β = ξ ∨ M.mem β ξ) := by
    rcases reg.1.1.wellOrder.linear.compare μ μm β βm with same | lt | gt
    · exact ⟨β,βm,.inl (Z.1.eq_of_same_members _ _ same),.inl rfl⟩
    · exact ⟨β,βm,.inr lt,.inl rfl⟩
    · exact ⟨μ,μm,.inl rfl,.inr gt⟩
  have μW := ZF.v_ordinal_mem_l I Z h.rank μm
  have ξW := ZF.v_ordinal_mem_l I Z h.rank ξm
  let ν₀ : (rt_model_l X nx).Domain := ⟨j ν',νX⟩
  let ξ₀ : (rt_model_l X nx).Domain := ⟨i ξ,old ξ ξW⟩
  let w₀ : (rt_model_l X nx).Domain := ⟨i ω,old ω wW⟩
  have hwF := image_omega_l (hEN := zF.1) i ii ifull Z (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP zF)) h.omega
    (fun S => KP.difference_exists_d (ZF.modelsKP zF) S (i ω))
  have ξF := image_ordinal_l i ii ifull Z.1 (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP zF)) (reg.1.1.mem ξm)
  obtain_dep ⟨δ₀,δreg,ωδ,νδ,ξδ⟩ := cs_height_above_l zX (rt_omega_l trX nx zF.1 w₀ hwF)
    (rt_ordinal_l trX nx ν₀ νF) (rt_ordinal_l trX nx ξ₀ ξF)
  have δord := (rt_ordinal_iff_l trX nx (ZF.modelsKP zF) δ₀).mp δreg.1.1
  obtain_dep ⟨δ',δ'P,δ'ord,eq⟩ := (ordX δ₀.val).mp ⟨δ₀.property,δord⟩
  obtain_dep ⟨δ,δm,eδ⟩ := (ef m δ').mp ((pHeight δ').mp ⟨δ'P,δ'ord⟩)
  have valδ : j (e δ) = δ₀.val := (congrArg j eδ).trans eq
  have belowδ {a : M.Domain} (h : a = ξ ∨ M.mem a ξ) : F.mem (i a) δ₀.val :=
    h.elim (fun eq => eq.symm ▸ ξδ) (fun ha => δord.transitive (i ξ) ξδ (i a)
      ((image_member_l i ii ifull).mpr ha))
  have βδ : M.mem β δ := (image_member_l i ii ifull).mp (by
    change F.mem (i β) (j (e δ))
    rw [valδ]
    exact belowδ βξ)
  have δW := ZF.v_ordinal_mem_l I Z h.rank δm
  have δeq : (⟨i δ,old δ δW⟩ : (rt_model_l X nx).Domain) = δ₀ := Subtype.ext valδ
  have regX := δeq.symm ▸ δreg
  have dHeight := cr_rank_height_l hZFC h z e ei ef meas quot iso lo map ib rel
  have δD := ((dHeight (e δ)).mpr ((image_member_l e ei ef).mpr δm)).1
  obtain ⟨α,αc⟩ := (rel.right _).mp δD
  obtain ⟨αt,regα⟩ := cs_tower_height_l hZFC h zF rel lo.transitive rank regt.isLimitOrdinal (ZFC.models_zf_l model)
    αc j ji jf trX dX z₀ (old δ δW) regX
  have ωα : (N).mem w α := (rel.compare _ _ _ _ wc αc).2.mpr
    ((image_member_l j ji jf).mp (valδ.symm ▸ (show F.mem (j (e ω)) δ₀.val from ωδ)))
  have να : (N).mem ν α := (rel.compare _ _ _ _ νc αc).2.mpr
    ((image_member_l j ji jf).mp (valδ.symm ▸ (show F.mem (j ν') δ₀.val from νδ)))
  have regH := cs_product_height_l hZFC zF h.rank lim src' native bW acc O gH i ii ifull k ki kf kg l li lf hH
    (fun _ => Iff.rfl) trX hX old δm (fix δ δW) z₀ regX
  have moved {a : M.Domain} (ha : M.mem a W) (h : F.mem (i a) δ₀.val) : V_H.mem (k a) (k δ) := by
    apply (image_member_l l li lf).mp
    rw [fix a ha,fix δ δW,valδ]
    exact h
  have ωH := moved wW ωδ
  have μH := moved μW (belowδ μξ)
  have δH : V_H.mem (k δ) (k m) := (image_member_l k ki kf).mpr δm
  have std := (std_omega_acc_iff_l (ZF.modelsKP Z) h.omega).mp (acc.inv wW)
  have acE a (ha : Acc M.mem a) : Acc E.mem (e a) := by
    induction ha with
    | intro a _ ih =>
      refine .intro _ (fun x hx => ?_)
      obtain ⟨b,hb,rfl⟩ := (ef a x).mp hx
      exact ih b hb
  have stdN := rel.omega_standard_l hZFC h tb space.1 wc (acE ω (acc.inv wW))
  have short := cr_sharp_short_l nz rank within lev tc src space αt ωα regα να νsize measure large ready
    en incr tasks bp ind zy nspace code sY sys all stdN
  have bounds i a (edge : Entry_d M i a η) : M.MemberSubset a ρ :=
    (v_ordinal_l I h.boundRank).transitive.memberSubset (h.bound i a edge)
  obtain_dep ⟨D_H,right,long⟩ := cr_symmetric_sharp_l hZFC name h.omega std h.heights product gH k ki kf kg h.below bounds meas av
    δH ωH regH μH μsize
  obtain_dep ⟨bx,eq,read⟩ := cr_common_sharp_at_l hZFC h z zF e j ji jf ii ifull product name hH gH k kg l li lf fix
    wW bW δm acc lim src' native rel lo.transitive rank regt.isLimitOrdinal αt wc rc dc αc (ZFC.models_zf_l model) short
    trX hX dX old z₀ regX av Asame regH right
  have long' := long.congr_l _ (show ∀ a, V_H.mem a D_H ↔ F.mem (l a) (j BN) from by
    intro a
    rw [eq]
    exact (image_member_l l li lf).symm)
  have ext : Cr_sharp_external_d (preserves_zfc_l O hZFC gH) e (k ω) A_H l (j BN) :=
    fun cover wf => cr_long_outer_l Z z O gH (preserves_zfc_l O hZFC gH)
      poset.order gen e j jg k kg ki kf l lf fixAll cover wf long'
  exact_pack ⟨j,H,hH,gH,A_H,av,l,k,δ,D_H,X,trX,hX,bx,Asame,eq.symm,⟨nx,zX⟩,δm,
    βδ,⟨ji,jf,li,lf,fix⟩,kg,regH,⟨k μ,μH,μsize⟩,right,long',ext,read⟩

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSharpFinish
