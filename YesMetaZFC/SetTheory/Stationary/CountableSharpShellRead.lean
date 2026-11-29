import YesMetaZFC.SetTheory.Stationary.CountableSharpRankRead
import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsoluteness
import YesMetaZFC.Model.Forcing.Ground.LocalExtension

/-! # 同一小滤子下的塌缩壳 sharp 读取 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l CM
local notation "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))
local notation "Ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 壳商与秩商使用同一个滤子。任一侧的值具有任务资格时，以固定低秩名字
    比较两个实际值。因此任意查询名的任务资格和 sharp 真值都双向保持。 -/
theorem cr_small_shell_read_l {c X R d W S ω m α χ V : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X) (xacc : Acc M.mem X)
    (dst : Smem_d I d W S) (hw : M.IsOmega ω) (wm : M.mem ω m)
    (reg : M.IsRegularCardinal I m) (str : M.IsStrongLimitCardinal I m)
    (rank : V_d I m W) (acc : Acc M.mem m) (αm : M.mem α m)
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
  obtain ⟨_,_,i,_,ii,_,_,iv,_⟩ := local_ground_extension_l Z src tr ZN O g k ki kf kg xacc
  have ix : i r = x := qval_unique_l (iv τ r tr₀) tx
  have same p (hp : (G ∘ Subtype.val) p) : (G ∘ Subtype.val) (e p) := by
    change G (e p).val
    have pQ := (image_member_l Subtype.val ni nf).mpr (gn.proper p hp).1
    rw [fix p (v_transitive_l I rV Q.val qV p.val pQ)]
    exact hp
  obtain ⟨f,fi,fe,fv,_⟩ := em_lift_same_l ZN ZK e el qeq teq qeq O gn gk same
  -- 用实际秩商的取值图和原小偏序的值识别两侧参数。
  obtain ⟨Z',j,w',a',h',ji,jw,ja,jh,jfull,jv,jg,bb,read⟩ :=
    cr_rank_extension_sharp_l CM dst hw wm reg str rank acc ZK U g gb k ki kf kc αm regα ba cert
  have fg {u : N.Domain} {y : L.Domain} (h : Gval_d N Q T Q (G ∘ Subtype.val) u y) :
      Gval_d K q t q (G ∘ Subtype.val) (e u) (f y) := by
    obtain ⟨p,v,hp,c,vy⟩ := h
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
  obtain ⟨μ,μχ,size⟩ := ft_domain_small_l CM hw wχ regχ strχ rV qV
  obtain ⟨regE,_⟩ := small_inaccessible_l CM hw wχ size μχ regχ strχ OM g gb k ki kf kc
  let K₀ := kp_pair_l (ZF.modelsKP ZE)
  obtain ⟨V',rV'⟩ := ZF.v_exists_l K₀ ZE regE.isCardinal.1
  have hwV := ZF.v_ordinal_mem_l K₀ ZE rV' ((@image_member_l M E k ki kf ω χ).mpr wχ)
  have hAV := ZF.v_function_space_mem_l K₀ ZE rV' regE.isLimitOrdinal hwV (fun _ h => h) ba.2
  have jV : E.mem J V' := by
    obtain ⟨C,Q₀,T₀,codes,params,labels,full⟩ := tasks
    have hc := scode_rank_mem_l ZE ba.1 regE.isLimitOrdinal rV' hwV codes
    have hq := ZF.v_fseq_mem_l K₀ ZE rV' regE.isLimitOrdinal ba.1 hwV hAV params
    exact ZF.v_product_mem_l K₀ ZE rV' regE.isLimitOrdinal
      (ZF.v_product_mem_l K₀ ZE rV' regE.isLimitOrdinal hc hwV labels) hq full
  have low {z : E.Domain} (zJ : E.mem z J) : ∃ y, i y = z ∧ j (f y) = z := by
    obtain ⟨u,uV,uval⟩ := cr_rank_name_cover_l CM hw wχ regχ strχ rV qV OM g gb k ki kf kc rV'
      z (v_transitive_l K₀ rV' J jV _ zJ)
    obtain ⟨S₀,sV,us,supp⟩ := np_small_support_l Z rV regχ.isLimitOrdinal uV (qval_name_l uval)
    let v : N.Domain := ⟨u,sub _ uV⟩
    let S₁ : N.Domain := ⟨S₀,sub _ sV⟩
    have vn : Name_d N Q v := ⟨S₁,(@image_member_l N M Subtype.val ni nf v S₁).mp us,
      (image_supp_l (ZF.modelsKP ZN) Z.1 Subtype.val ni nf).mpr supp⟩
    obtain ⟨y,yv⟩ := name_value_l (R := T) (z := Q) (U := G ∘ Subtype.val) vn
    have other := jv (e v) (f y) (fv v y yv)
    rw [fix v uV] at other
    exact ⟨y,qval_unique_l (iv v y yv) uval,qval_unique_l other uval⟩
  have fromShell (h : L.mem r J₀) : j (f r) = x := by
    obtain ⟨y,iy,jfy⟩ := low (task.mp h)
    have eq : y = r := fi (ji jfy)
    rw [eq] at iy
    exact iy.symm.trans ix
  have fromExt (h : E.mem x J) : j (f r) = x := by
    obtain ⟨y,iy,jfy⟩ := low h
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
    obtain ⟨_,_,_,_,_,_,J',_,_,_,_,_,_,_,t,_,_,_,bp,_⟩ := cert
    exact (t.unique_l ZE.1 tasks) ▸ ((bp z).mp h).1
  refine ⟨eligible,⟨fun h => ?_,fun h => ?_⟩⟩
  · have hit := (read (f r)).mp (look.mp h)
    exact (cert.read_l ZE regα x).mpr (fromShell (task.mpr (inSharp hit)) ▸ hit)
  · have hit := (cert.read_l ZE regα x).mp h
    exact look.mpr ((read (f r)).mpr ((fromExt (inSharp hit)).symm ▸ hit))

end YesMetaZFC.SetTheory.Stationary
