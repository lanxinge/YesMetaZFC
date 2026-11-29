import YesMetaZFC.SetTheory.Stationary.CountableSharp
import YesMetaZFC.SetTheory.Stationary.CountableSharpRankExtension
import YesMetaZFC.SetTheory.Descriptive.Topology.Space
import YesMetaZFC.Model.Forcing.Ground.Regularity
import YesMetaZFC.Model.Forcing.Ground.Inaccessible

/-! # 完整实数 sharp 在实际秩层上的逐码读取 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 比较高度低于秩高时，实际短层证书的 club 和枚举都属于该秩层。
    该层重建整个蓝图，并读取同一集合中的全部实数参数代码。 -/
theorem cr_sharp_rank_l {ω A δ D m W : M.Domain} (rank : V_d I m W) (lim : M.IsLimitOrdinal m)
    {nw : Nonempty {x // M.mem x W}} (zw : (rt_model_l W nw).Models ZF)
    (dm : M.mem δ m) (reg : M.IsRegularCardinal I δ)
    (ba : Baire_d I ω A) (d : Cr_sharp_club_d Z ω A δ D) :
    let N := rt_model_l W nw
    ∃ w a α b : N.Domain, w.val = ω ∧ a.val = A ∧ α.val = δ ∧ b.val = D ∧
      Baire_d (kp_pair_l (ZF.modelsKP zw)) w a ∧ Cr_sharp_club_d zw w a α b ∧
      ∀ r : N.Domain, Cr_sharp_d zw w a α r ↔ M.mem r.val D := by
  let N := rt_model_l W nw
  let J := kp_pair_l (ZF.modelsKP zw)
  obtain ⟨H,g,s⟩ := d
  have h := s
  obtain ⟨S,X,c,R,J₀,hw,wδ,tc,real,ne,lev,src,tasks,club,en,inc,bp,ind⟩ := h
  have ab := lim.1.transitive δ dm ω wδ
  have wW := ZF.v_ordinal_mem_l I Z rank ab
  have dW := ZF.v_ordinal_mem_l I Z rank dm
  have aW := ZF.v_function_space_mem_l I Z rank lim wW (fun _ h => h) ba.2
  have hW := v_subset_mem_l I rank dW club.1.1
  have gW := v_relation_mem_l I rank lim dW (fun p hp => by
    obtain ⟨x,y,hp'⟩ := en.1.1 p hp
    have xy : M.PairMember I x y g := ⟨p,hp',hp⟩
    exact ⟨x,en.input_mem_of_pairMember xy,y,club.1.1 y (en.output_mem_of_pairMember xy),hp'⟩)
  have tr := v_transitive_l I rank
  let w : N.Domain := ⟨ω,wW⟩
  let a : N.Domain := ⟨A,aW⟩
  let α : N.Domain := ⟨δ,dW⟩
  have wn : N.IsOmega w := rt_omega_l tr nw Z.1 w hw
  have rfn (x : N.Domain) : Fn0_d (M := N) w w x ↔ Fn0_d (M := M) ω ω x.val := by
    let ρ : Env N 3 := ⟨Fin.cases w (Fin.cases w (fun _ => x)),fun _ => w⟩
    exact (fn0_sat_l zw.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
      ((rt_model_delta_l tr nw (fn0_delta_l (.bound 0 : Term 3) (.bound 1) (.bound 2)) ρ).trans
        (fn0_sat_l Z.1 _ (.bound 0) (.bound 1) (.bound 2)))
  have bn : Baire_d J w a := ⟨wn,fun x => (ba.2 x.val).trans
    ⟨fun h => fn0_function_l (ZF.modelsKP zw) ((rfn x).mpr (fn0_of_function_l (ZF.modelsKP Z) h)),
      fun h => fn0_function_l (ZF.modelsKP Z) ((rfn x).mp (fn0_of_function_l (ZF.modelsKP zw) h))⟩⟩
  have full (a : N.Domain) x : M.mem x a.val ↔ ∃ y : N.Domain, N.mem y a ∧ y.val = x :=
    ⟨fun h => ⟨⟨x,tr a.val a.property x h⟩,h,rfl⟩,fun ⟨y,h,eq⟩ => eq ▸ h⟩
  have regN : N.IsRegularCardinal J α :=
    image_regular_down_l zw Z Subtype.val (fun _ _ eq => Subtype.ext eq) full reg
  obtain ⟨b,eq,s'⟩ := Cr_sharp_at_d.in_transitive_l Z s tr zw wW aW dW hW gW
  refine ⟨w,a,α,b,rfl,rfl,rfl,eq,bn,⟨_,_,s'⟩,?_⟩
  obtain ⟨_,_,c',R',_,hw',ab',tc',_,_,lev',src',tasks',club',_,_,bp',ind'⟩ := s'
  intro r
  exact (cr_sharp_read_l zw hw' ab' regN tc' lev' src' club' ind' tasks' bp' r).trans
    (show M.mem r.val b.val ↔ M.mem r.val D by rw [eq])

/-- 原地面秩模型使用同一滤子得到实际名字商。商内固定高度的 sharp 公式
    在每一个查询码上读取全扩张里的同一个蓝图。 -/
theorem cr_rank_extension_sharp_l (CM : M.Models ZFC)
    {c X R ω m : M.Domain}
    (s : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c X R)
    (hw : M.IsOmega ω) (wm : M.mem ω m)
    (reg : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m)
    (strong : M.IsStrongLimitCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m)
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m X) (acc : Acc M.mem m) :
    let K := kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
    let N := smdl_structure_l K (R := R) s.1.2.1
    ∀ (ZN : N.Models ZF) {Q T z : N.Domain} (O : Cond_order_d N Q T z)
      {G : M.Domain → Prop} (g : Generic_d M Q.val T.val z.val G) {b : M.Domain}, G b →
    let E := extension_l M (ZFC.models_zf_l CM) Q.val T.val z.val G
    ∀ (e : M.Domain → E.Domain), Function.Injective e →
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) →
      (∀ a t, Check_d M b a t → Qval_d M Q.val T.val z.val G t (e a)) →
    let OM := image_cond_order_l (ZF.modelsKP ZN) (ZFC.models_zf_l CM).1 Subtype.val
      (fun _ _ eq => Subtype.ext eq) (smem_full_l K s (v_transitive_l K rank)) O
    let ZE := preserves_zf_l OM (ZFC.models_zf_l CM) g
    let L := extension_l N ZN Q T z (G ∘ Subtype.val)
    ∀ {α : M.Domain} {A D : E.Domain}, M.mem α m →
      E.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZE)) (e α) →
      Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e ω) A → Cr_sharp_club_d ZE (e ω) A (e α) D →
      ∃ ZL : L.Models ZF, ∃ (j : L.Domain → E.Domain) (w a α₀ : L.Domain),
        Function.Injective j ∧ j w = e ω ∧ j a = A ∧ j α₀ = e α ∧
        (∀ u y, E.mem y (j u) ↔ ∃ v, L.mem v u ∧ j v = y) ∧
        (∀ t x, Qval_d N Q T z (G ∘ Subtype.val) t x → Qval_d M Q.val T.val z.val G t.val (j x)) ∧
        (∀ t x, Gval_d N Q T z (G ∘ Subtype.val) t x → j x = e t.val) ∧
        Baire_d (kp_pair_l (ZF.modelsKP ZL)) w a ∧
        ∀ r, Cr_sharp_d ZL w a α₀ r ↔ E.mem (j r) D := by
  dsimp only
  intro ZN Q T z O G g b gb e ei ef ec α A D αm regα ba sharp
  let ZM := ZFC.models_zf_l CM
  let K := kp_pair_l (ZF.modelsKP ZM)
  let N := smdl_structure_l K (R := R) s.1.2.1
  let E := extension_l M ZM Q.val T.val z.val G
  let L := extension_l N ZN Q T z (G ∘ Subtype.val)
  have full := smem_full_l K s (v_transitive_l K rank)
  have vi : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  let OM := image_cond_order_l (ZF.modelsKP ZN) ZM.1 Subtype.val vi full O
  let ZE := preserves_zf_l OM ZM g
  let J := kp_pair_l (ZF.modelsKP ZE)
  let ZL := preserves_zf_l O ZN (g.ground_pull_l (ZF.modelsKP ZN) ZM.1 Subtype.val vi full)
  obtain ⟨Y,_,rY,j,ji,jY,jf,jv,_,_⟩ := cr_rank_extension_l CM s hw wm reg strong rank acc ZN O g gb e ei ef ec
  obtain ⟨μ,μm,size⟩ := ft_domain_small_l CM hw wm reg strong rank Q.property
  obtain ⟨re,st⟩ := small_inaccessible_l CM hw wm size μm reg strong OM g gb e ei ef ec
  have em {x y : M.Domain} : E.mem (e x) (e y) ↔ M.mem x y := @image_member_l M E e ei ef x y
  have we := em.mpr wm
  let ny : Nonempty {x // E.mem x Y} := ⟨⟨e ω,ZF.v_ordinal_mem_l J ZE rY we⟩⟩
  let Y₀ := rt_model_l Y ny
  let CE := preserves_zfc_l OM CM g
  have ωE : E.IsOmega (e ω) := ba.1
  obtain ⟨_,_,sy,theory⟩ := zc_inaccessible_l CE ωE we re st rY
  let ZY := ZFC.models_zf_l (theory.membership_l J ZE ωE sy ny)
  obtain ⟨w,a,d,_,eqw,eqa,eqd,_,by₀,_,read⟩ :=
    cr_sharp_rank_l ZE rY re.isLimitOrdinal ZY (em.mpr αm) regα ba sharp
  have jy x : E.mem (j x) Y := (jY (j x)).mpr ⟨x,rfl⟩
  let f (x : L.Domain) : Y₀.Domain := ⟨j x,jy x⟩
  have onto : Function.Surjective f := fun x => by
    obtain ⟨y,hy⟩ := (jY x.val).mp x.property
    exact ⟨y,Subtype.ext hy⟩
  have mem x y : L.mem x y ↔ Y₀.mem (f x) (f y) := (@image_member_l L E j ji jf x y).symm
  obtain ⟨w₀,hw₀⟩ := onto w
  obtain ⟨a₀,ha₀⟩ := onto a
  obtain ⟨d₀,hd₀⟩ := onto d
  let ρ : Env L 2 := ⟨Fin.cases w₀ (fun _ => a₀),fun _ => w₀⟩
  let θ := baire_m (𝒞 := kpair_convention_l) (.bound 0 : Term 2) (.bound 1)
  have ba₀ : Baire_d (kp_pair_l (ZF.modelsKP ZL)) w₀ a₀ := by
    apply (baire_sat_l (kp_pair_l (ZF.modelsKP ZL)) ZL.1 ρ (.bound 0) (.bound 1)).mp
    exact (formula_image_l f onto mem θ ρ).mpr ((baire_sat_l (kp_pair_l (ZF.modelsKP ZY))
      ZY.1 (image_env_l f ρ) (.bound 0) (.bound 1)).mpr (by
        change Baire_d (kp_pair_l (ZF.modelsKP ZY)) (f w₀) (f a₀)
        simpa only [hw₀,ha₀] using by₀))
  refine ⟨ZL,j,w₀,a₀,d₀,ji,(congrArg Subtype.val hw₀).trans eqw,
    (congrArg Subtype.val ha₀).trans eqa,(congrArg Subtype.val hd₀).trans eqd,jf,jv,?_,ba₀,?_⟩
  · rintro t x ⟨p,u,hp,ct,ux⟩
    have hct := image_check_l Subtype.val vi full (ZF.modelsKP ZN) ZM.1 ct
    exact (gval_check_map_l OM ZM g gb e ec t.val (j x)).mp ⟨p.val,u.val,hp,hct,jv u x ux⟩ |>.symm
  intro r
  let σ : Env L 4 := ⟨fun i => [w₀,a₀,d₀,r].get i,fun _ => w₀⟩
  let φ := cr_sharp_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have h := (cr_sharp_sat_l ZL σ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((formula_image_l f onto mem φ σ).trans
      (cr_sharp_sat_l ZY (image_env_l f σ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)))
  change Cr_sharp_d ZL w₀ a₀ d₀ r ↔ Cr_sharp_d ZY (f w₀) (f a₀) (f d₀) (f r) at h
  rw [hw₀,ha₀,hd₀] at h
  exact h.trans (read (f r))

end YesMetaZFC.SetTheory.Stationary
