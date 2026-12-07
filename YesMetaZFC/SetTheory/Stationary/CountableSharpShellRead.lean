import YesMetaZFC.SetTheory.Stationary.CountableSharp
import YesMetaZFC.Model.Forcing.Ground.RankExtension
import YesMetaZFC.SetTheory.Descriptive.Topology.Space
import YesMetaZFC.Model.Forcing.Ground.Regularity
import YesMetaZFC.Model.Forcing.Ground.Inaccessible
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsoluteness
import YesMetaZFC.Model.Forcing.Ground.LocalExtension

section _merged_0_CountableSharpRankRead
/-! # 完整实数 sharp 在实际秩层上的逐码读取 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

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
  obtain_dep ⟨H,g,s⟩ := d
  have h := s
  obtain_dep ⟨S,X,c,R,J₀,hw,wδ,tc,real,ne,lev,src,tasks,club,en,inc,bp,ind⟩ := h
  have ab := lim.1.transitive δ dm ω wδ
  have wW := ZF.v_ordinal_mem_l I Z rank ab
  have dW := ZF.v_ordinal_mem_l I Z rank dm
  have aW := ZF.v_function_space_mem_l I Z rank lim wW (fun _ h => h) ba.2
  have hW := v_subset_mem_l I rank dW club.1.1
  have gW := v_relation_mem_l I rank lim dW (fun p hp => by
    obtain_dep ⟨x,y,hp'⟩ := en.1.1 p hp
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
  obtain_dep ⟨b,eq,s'⟩ := Cr_sharp_at_d.in_transitive_l Z s tr zw wW aW dW hW gW
  refine_pack ⟨w,a,α,b,rfl,rfl,rfl,eq,bn,⟨_,_,s'⟩,?_⟩
  obtain_dep ⟨_,_,c',R',_,hw',ab',tc',_,_,lev',src',tasks',club',_,_,bp',ind'⟩ := s'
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
    (rank : V_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) m X) :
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
  obtain_dep ⟨Y,_,rY,j,ji,jY,jf,jv,_,_⟩ := rank_extension_l CM s hw wm reg strong rank ZN O g gb e ei ef ec
  obtain_dep ⟨μ,μm,size⟩ := ZFC.inaccessible_member_small_l CM hw wm reg strong rank Q.property
  obtain_dep ⟨re,st⟩ := small_inaccessible_l CM hw wm size μm reg strong OM g gb e ei ef ec
  have em {x y : M.Domain} : E.mem (e x) (e y) ↔ M.mem x y := @image_member_l M E e ei ef x y
  have we := em.mpr wm
  let ny : Nonempty {x // E.mem x Y} := ⟨⟨e ω,ZF.v_ordinal_mem_l J ZE rY we⟩⟩
  let Y₀ := rt_model_l Y ny
  let CE := preserves_zfc_l OM CM g
  have ωE : E.IsOmega (e ω) := ba.1
  obtain_dep ⟨_,_,sy,theory⟩ := zc_inaccessible_l CE ωE we re st rY
  let ZY := ZFC.models_zf_l (theory.membership_l J ZE ωE sy ny)
  obtain_dep ⟨w,a,d,_,eqw,eqa,eqd,_,by₀,_,read⟩ :=
    cr_sharp_rank_l ZE rY re.isLimitOrdinal ZY (em.mpr αm) regα ba sharp
  have jy x : E.mem (j x) Y := (jY (j x)).mpr ⟨x,rfl⟩
  let f (x : L.Domain) : Y₀.Domain := ⟨j x,jy x⟩
  have onto : Function.Surjective f := fun x => by
    obtain_dep ⟨y,hy⟩ := (jY x.val).mp x.property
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
  refine_pack ⟨ZL,j,w₀,a₀,d₀,ji,(congrArg Subtype.val hw₀).trans eqw,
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
end _merged_0_CountableSharpRankRead

section _merged_1_CountableSharpShellRead
/-! # 同一小滤子下的塌缩壳 sharp 读取 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
local_alias "Ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 壳商与秩商使用同一个滤子。任一侧的值具有任务资格时，以固定低秩名字
    比较两个实际值。因此任意查询名的任务资格和 sharp 真值都双向保持。 -/
theorem cr_small_shell_read_l {c X R d W S ω m α χ V : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (dst : Smem_d I d W S) (hw : M.IsOmega ω) (wm : M.mem ω m)
    (reg : M.IsRegularCardinal I m) (str : M.IsStrongLimitCardinal I m)
    (rank : V_d I m W) (αm : M.mem α m)
    (wχ : M.mem ω χ) (regχ : M.IsRegularCardinal I χ) (strχ : M.IsStrongLimitCardinal I χ)
    (rV : V_d I χ V) (sub : M.MemberSubset V X) :
    let N := smdl_structure_l I (R := R) src.1.2.1
    let K := smdl_structure_l I (R := S) dst.1.2.1
    ∀ (ZN : N.Models ZF) (_ZK : K.Models ZF) (e : N.Domain → K.Domain) (_el : Pe_d e)
      {Q T : N.Domain} (O : Cond_order_d N Q T Q) {G : M.Domain → Prop},
    M.mem Q.val V → M.mem T.val V →
    (∀ p, M.mem p.val V → (e p).val = p.val) →
    ∀ (g : Generic_d M Q.val T.val Q.val G) {b : M.Domain}, G b →
    let L := Ext N ZN Q T Q (G ∘ Subtype.val)
    let E := Ext M Z Q.val T.val Q.val G
    let OM := image_cond_order_l (ZF.modelsKP ZN) Z.1 Subtype.val (fun _ _ eq => Subtype.ext eq)
      (smem_full_l I src tr) O
    let ZE := preserves_zf_l OM Z g
    ∀ (k : M.Domain → E.Domain), Function.Injective k →
      (∀ a y, E.mem y (k a) ↔ ∃ x, M.mem x a ∧ k x = y) →
      (∀ a u, Check_d M b a u → Qval_d M Q.val T.val Q.val G u (k a)) →
    ∀ {A D J : E.Domain}, E.IsRegularCardinal (kp_pair_l (ZF.modelsKP ZE)) (k α) →
      Baire_d (kp_pair_l (ZF.modelsKP ZE)) (k ω) A → Cr_sharp_club_d ZE (k ω) A (k α) D →
      Cr_task_domain_d (kp_pair_l (ZF.modelsKP ZE)) (k ω) A J →
    ∀ (ZL : L.Models ZF) (w₀ α₀ τ : N.Domain) (w a h r J₀ : L.Domain),
      (e w₀).val = ω → (e α₀).val = α →
      Gval_d N Q T Q (G ∘ Subtype.val) w₀ w →
      Gval_d N Q T Q (G ∘ Subtype.val) α₀ h →
      Baire_d (kp_pair_l (ZF.modelsKP ZL)) w a →
      Cr_task_domain_d (kp_pair_l (ZF.modelsKP ZL)) w a J₀ →
      Qval_d N Q T Q (G ∘ Subtype.val) τ r →
      ∀ x, Qval_d M Q.val T.val Q.val G τ.val x →
        (L.mem r J₀ ↔ E.mem x J) ∧ (Cr_sharp_d ZL w a h r ↔ Cr_sharp_d ZE (k ω) A (k α) x) := by
  dsimp only
  intro ZN ZK e el Q T O G qV tV fix g b gb k ki kf kc A D J regα ba cert tasks ZL w₀ α₀ τ w a h r J₀
  intro ew eα gw gh b₀ dom tr₀ x tx
  let N := smdl_structure_l I (R := R) src.1.2.1
  let K := smdl_structure_l I (R := S) dst.1.2.1
  let E := Ext M Z Q.val T.val Q.val G
  let L := Ext N ZN Q T Q (G ∘ Subtype.val)
  have eQ := fix Q qV
  have eT := fix T tV
  let q : K.Domain := ⟨Q.val,eQ ▸ (e Q).property⟩
  let t : K.Domain := ⟨T.val,eT ▸ (e T).property⟩
  have qeq : e Q = q := Subtype.ext eQ
  have teq : e T = t := Subtype.ext eT
  let L' := Ext K ZK q t q (G ∘ Subtype.val)
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have ti : Function.Injective (Subtype.val : K.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have nf := smem_full_l I src tr
  have tf := smem_full_l I dst (v_transitive_l I rank)
  have U : Cond_order_d K q t q := by simpa only [qeq,teq] using em_order_l ZN.1 ZK.1 e el O
  have gn := g.ground_pull_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf
  have gk : Generic_d K q t q (G ∘ Subtype.val) := g.ground_pull_l (ZF.modelsKP ZK) Z.1 Subtype.val ti tf
  let OM := image_cond_order_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf O
  let ZE := preserves_zf_l OM Z g
  have kg a := (gval_check_map_l OM Z g gb k kc a (k a)).mpr rfl
  obtain_dep ⟨_,_,i,_,ii,_,_,iv,_⟩ := local_ground_extension_l Z src tr ZN O g k ki kf kg
  have ix : i r = x := qval_unique_l (iv τ r tr₀) tx
  have same p (hp : (G ∘ Subtype.val) p) : (G ∘ Subtype.val) (e p) := by
    change G (e p).val
    have pQ := (image_member_l Subtype.val ni nf).mpr (gn.proper p hp).1
    rw [fix p (v_transitive_l I rV Q.val qV p.val pQ)]
    exact hp
  obtain_dep ⟨f,fi,fe,fv,_⟩ := em_lift_same_l ZN ZK e el qeq teq qeq O gn gk same
  -- 用实际秩商的取值图和原小偏序的值识别两侧参数。
  obtain_dep ⟨Z',j,w',a',h',ji,jw,ja,jh,jfull,jv,jg,bb,read⟩ :=
    cr_rank_extension_sharp_l CM dst hw wm reg str rank ZK U g gb k ki kf kc αm regα ba cert
  have fg {u : N.Domain} {y : L.Domain} (h : Gval_d N Q T Q (G ∘ Subtype.val) u y) :
      Gval_d K q t q (G ∘ Subtype.val) (e u) (f y) := by
    obtain_dep ⟨p,v,hp,c,vy⟩ := h
    exact ⟨e p,e v,same p hp,(em_check_l ZN.1 ZK.1 e el).mp c,fv v y vy⟩
  have fw : f w = w' := ji ((jg (e w₀) (f w) (fg gw)).trans (by rw [ew,jw]))
  have fh : f h = h' := ji ((jg (e α₀) (f h) (fg gh)).trans (by rw [eα,jh]))
  let ρ : Env L 2 := ⟨Fin.cases w (fun _ => a),fun _ => w⟩
  have bf : Baire_d (kp_pair_l (ZF.modelsKP Z')) (f w) (f a) :=
    (baire_sat_l (kp_pair_l (ZF.modelsKP Z')) Z'.1 (image_env_l f ρ) (.bound 0) (.bound 1)).mp
      ((fe (baire_m (.bound (0 : Fin 2)) (.bound 1)) (baire_free_l _ _ rfl rfl) ρ).mp
        ((baire_sat_l (kp_pair_l (ZF.modelsKP ZL)) ZL.1 ρ (.bound 0) (.bound 1)).mpr b₀))
  have fa := baire_unique_l (kp_pair_l (ZF.modelsKP Z')) Z'.1 (fw ▸ bf) bb
  let ξ : Env L 3 := ⟨Fin.cases w (Fin.cases a (fun _ => J₀)),fun _ => w⟩
  let ψ := cr_tasks_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have move := (cr_tasks_sat_l Z' (image_env_l f ξ) (.bound 0) (.bound 1) (.bound 2)).mp
    ((fe ψ (cr_tasks_m_freeClosed _ _ _ rfl rfl rfl) ξ).mp
      ((cr_tasks_sat_l ZL ξ (.bound 0) (.bound 1) (.bound 2)).mpr dom))
  change Cr_task_domain_d (kp_pair_l (ZF.modelsKP Z')) (f w) (f a) (f J₀) at move
  rw [fw,fa] at move
  have ba' : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (j w') (j a') := by simpa only [jw,ja] using ba
  have tasks' : Cr_task_domain_d (kp_pair_l (ZF.modelsKP ZE)) (j w') (j a') J := by
    simpa only [jw,ja] using tasks
  have task : L.mem r J₀ ↔ E.mem (j (f r)) J :=
    (em_member_l f fe r J₀).trans (move.image_mem_iff_l Z' ZE j ji jfull bb ba' tasks' (f r)).symm
  obtain_dep ⟨μ,μχ,size⟩ := ZFC.inaccessible_member_small_l CM hw wχ regχ strχ rV qV
  obtain_dep ⟨regE,_⟩ := small_inaccessible_l CM hw wχ size μχ regχ strχ OM g gb k ki kf kc
  let K₀ := kp_pair_l (ZF.modelsKP ZE)
  obtain_dep ⟨V',rV'⟩ := ZF.v_exists_l K₀ ZE regE.isCardinal.1
  have hwV := ZF.v_ordinal_mem_l K₀ ZE rV' ((@image_member_l M E k ki kf ω χ).mpr wχ)
  have hAV := ZF.v_function_space_mem_l K₀ ZE rV' regE.isLimitOrdinal hwV (fun _ h => h) ba.2
  have jV : E.mem J V' := by
    obtain_dep ⟨C,Q₀,T₀,codes,params,labels,full⟩ := tasks
    have hc := scode_rank_mem_l ZE ba.1 regE.isLimitOrdinal rV' hwV codes
    have hq := ZF.v_fseq_mem_l K₀ ZE rV' regE.isLimitOrdinal ba.1 hwV hAV params
    exact ZF.v_product_mem_l K₀ ZE rV' regE.isLimitOrdinal
      (ZF.v_product_mem_l K₀ ZE rV' regE.isLimitOrdinal hc hwV labels) hq full
  have low {z : E.Domain} (zJ : E.mem z J) : ∃ y, i y = z ∧ j (f y) = z := by
    obtain_dep ⟨u,uV,uval⟩ := rank_name_cover_l CM hw wχ regχ strχ rV qV OM g gb k ki kf kc rV'
      z (v_transitive_l K₀ rV' J jV _ zJ)
    obtain_dep ⟨S₀,sV,us,supp⟩ := np_small_support_l Z rV regχ.isLimitOrdinal uV (qval_name_l uval)
    let v : N.Domain := ⟨u,sub _ uV⟩
    let S₁ : N.Domain := ⟨S₀,sub _ sV⟩
    have vn : Name_d N Q v := ⟨S₁,(@image_member_l N M Subtype.val ni nf v S₁).mp us,
      (image_supp_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf).mpr supp⟩
    obtain_dep ⟨y,yv⟩ := name_value_l (R := T) (z := Q) (U := G ∘ Subtype.val) vn
    have other := jv (e v) (f y) (fv v y yv)
    rw [fix v uV] at other
    exact ⟨y,qval_unique_l (iv v y yv) uval,qval_unique_l other uval⟩
  have fromShell (h : L.mem r J₀) : j (f r) = x := by
    obtain_dep ⟨y,iy,jfy⟩ := low (task.mp h)
    have eq : y = r := fi (ji jfy)
    rw [eq] at iy
    exact iy.symm.trans ix
  have fromExt (h : E.mem x J) : j (f r) = x := by
    obtain_dep ⟨y,iy,jfy⟩ := low h
    exact (congrArg (j ∘ f) (ii (ix.trans iy.symm))).trans jfy
  have eligible : L.mem r J₀ ↔ E.mem x J :=
    ⟨fun h => fromShell h ▸ task.mp h,fun h => task.mpr (by rw [fromExt h]; exact h)⟩
  let σ : Env L 4 := ⟨fun i => [w,a,h,r].get i,fun _ => w⟩
  let φ := cr_sharp_m (.bound (0 : Fin 4)) (.bound 1) (.bound 2) (.bound 3)
  have look := (cr_sharp_sat_l ZL σ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).symm.trans
    ((fe φ (cr_sharp_m_freeClosed _ _ _ _ rfl rfl rfl rfl) σ).trans
      (cr_sharp_sat_l Z' (image_env_l f σ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)))
  change Cr_sharp_d ZL w a h r ↔ Cr_sharp_d Z' (f w) (f a) (f h) (f r) at look
  rw [fw,fa,fh] at look
  have inSharp {z : E.Domain} (h : E.mem z D) : E.mem z J := by
    obtain_dep ⟨_,_,_,_,_,_,J',_,_,_,_,_,_,_,t,_,_,_,bp,_⟩ := cert
    exact (t.unique_l ZE.1 tasks) ▸ ((bp z).mp h).1
  refine ⟨eligible,⟨fun h => ?_,fun h => ?_⟩⟩
  · have hit := (read (f r)).mp (look.mp h)
    exact (cert.read_l ZE regα x).mpr (fromShell (task.mpr (inSharp hit)) ▸ hit)
  · have hit := (cert.read_l ZE regα x).mp h
    exact look.mpr ((read (f r)).mpr ((fromExt (inSharp hit)).symm ▸ hit))

end YesMetaZFC.SetTheory.Stationary
end _merged_1_CountableSharpShellRead
