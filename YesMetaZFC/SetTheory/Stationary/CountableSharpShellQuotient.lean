import YesMetaZFC.SetTheory.Stationary.CountableSharpAbsoluteness
import YesMetaZFC.Model.Forcing.Boolean.NameQuotient
import YesMetaZFC.Model.Forcing.Boolean.QuotientBasisMap
import YesMetaZFC.Model.Forcing.Ground.ProductProjection

/-! # 好壳反例中实际小泛型的中间商 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP z)
local_alias "ext" => YesMetaZFC.Model.Forcing.Internal.extension_l

/-- 由原大扩张中实际读出的滤子构造中间商。商的稠密集来自原大偏序的正条件，
    两次扩张与原大扩张的同构逐个固定地面参数。 -/
theorem cr_shell_quotient_l {P R Q T b τ κ : M.Domain}
    (O : Cond_order_d M P R P) (OQ : Cond_order_d M Q T Q)
    (oκ : M.IsOrdinal κ) (size : M.CardinalLessOrEqual I P κ)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (gb : G b)
    (i : M.Domain → (ext M z P R P G).Domain)
    (ii : Function.Injective i)
    (ifull : ∀ a x, (ext M z P R P G).mem x (i a) ↔ ∃ s, M.mem s a ∧ i s = x)
    (ic : ∀ a t, Check_d M b a t → Qval_d M P R P G t (i a))
    {Y : (ext M z P R P G).Domain} (ty : Qval_d M P R P G τ Y)
    (bound : (ext M z P R P G).MemberSubset Y (i Q))
    (small : Generic_d M Q T Q (fun q => (ext M z P R P G).mem (i q) Y)) :
    let H := fun q => (ext M z P R P G).mem (i q) Y
    let E := ext M z Q T Q H
    let ZE := preserves_zf_l OQ z small
    ∃ c, H c ∧ ∃ k : M.Domain → E.Domain, Function.Injective k ∧
      (∀ a x, E.mem x (k a) ↔ ∃ b, M.mem b a ∧ k b = x) ∧
      (∀ a t, Check_d M c a t → Qval_d M Q T Q H t (k a)) ∧
      (∀ a, Gval_d M Q T Q H a (k a)) ∧
      ∃ D U t A : E.Domain, ∃ L : E.Domain → Prop,
        Cond_order_d E D U D ∧ Generic_d E D U D L ∧ L t ∧
        (∀ x, E.mem x D → Entry_d E x t U) ∧
        Dense_set_d E D U D A ∧ E.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZE)) A (k κ) ∧
        Miso_over_d (ext E ZE D U D L) (ext M z P R P G)
          (fun a => Gval_d E D U D L (k a)) (Gval_d M P R P G) := by
  obtain_dep ⟨p,𝒟,K,S,e,C,L,V,d,F,hp,nh,_⟩ := gn_value_complete_l z O OQ g gb ty i ii ifull ic small bound
  obtain_dep ⟨H,h,filter,A,J,_,_,_,_,_,_,B,_,_,c,hc,k,ki,kf,kc,D,read,_,_,_,Γ,fn,basis,tr,ξ,ν,_,_,_,
    b',W,C',S',U,_,_,_,edge,OU,hU,_,_,_,_,_,_,_,iso⟩ := nh.quotient_l z g hp
  have eq : H = (fun q => (ext M z P R P G).mem (i q) Y) := by
    funext q
    apply propext
    apply (filter q).trans
    constructor
    · rintro ⟨t,ct,hit⟩
      exact (qval_mem_forcing_l O z g (ic q t ct) ty).mp hit
    · intro hq
      obtain_dep ⟨t,ct,_,_⟩ := zf_check_l M z (g.proper b gb).1 q
      exact ⟨t,ct,(qval_mem_forcing_l O z g (ic q t ct) ty).mpr hq⟩
  subst H
  let E := ext M z Q T Q (fun q => (ext M z P R P G).mem (i q) Y)
  let ZE := preserves_zf_l OQ z small
  let J₀ := kp_pair_l (ZF.modelsKP ZE)
  have old x (hx : E.mem x D) : ∃ v, M.mem v L ∧ k v = x := by
    obtain_dep ⟨a,ha,_,eq,_⟩ := (read x).mp hx
    exact ⟨a,ha,eq⟩
  have cL := (nh.localFamily C).mpr ⟨nh.cone,fun _ h => h⟩
  have cne : C ≠ d := fun eq => nh.localEmpty p (eq ▸ nh.point)
  have below a (ha : M.mem a L) : Entry_d M a C V :=
    (nh.localOrder a C ha cL).mpr ((nh.localFamily a).mp ha).2
  obtain_dep ⟨x,hx⟩ := hU.inhabited
  obtain_dep ⟨a,ha,ha0,eq,good⟩ := (read x).mp (hU.proper x hx).1
  have cD : E.mem (k C) D := (read _).mpr ⟨C,cL,cne,rfl,fun u y hu hit uy => by
    obtain_dep ⟨r,hr,hy⟩ := good u y hu hit uy
    exact ⟨r,⟨hr.1,hr.2.1,nh.target.order.trans r a C hr.1 ha cL hr.2.2 (below a ha)⟩,hy⟩⟩
  have entry := image_entry_iff_l k ki kf (KP.exists_pair (ZF.modelsKP z)) ZE.1
  have top y (hy : E.mem y D) : Entry_d E y (k C) U := by
    obtain ⟨v,hv,rfl⟩ := old y hy
    exact (edge _ _).mpr ⟨hy,cD,(entry _ _ _).mp (below v hv)⟩
  have ht := hU.upward x (k C) hx cD (top x (hU.proper x hx).1)
  have subC {a} (ha : M.mem a C) : M.mem a P := (nh.cone.1 a ha).1
  have OC : Preord_d M C R :=
    ⟨fun a ha => O.refl a (subC ha),fun a b c ha hb hc => O.trans a b c (subC ha) (subC hb) (subC hc)⟩
  obtain_dep ⟨B₀,U₀,F₀,basis₀,_,mapFn⟩ := quotient_basis_l z ZE k ki kf OC fn D
  have map := basis₀.map_l z ZE ki kf O nh.cone nh.localFamily nh.localOrder fn basis old edge mapFn tr
  obtain ⟨A₀,ran⟩ := ZF.exists_range_of_setFunction ZE J₀ mapFn.1 mapFn.2.1
  have sub : E.MemberSubset A₀ D := fun a ha => by
    obtain_dep ⟨q,qa⟩ := (ran a).mp ha
    exact mapFn.output_mem_of_pairMember qa
  have dense : Dense_set_d E D U D A₀ :=
    ⟨fun a ha => ⟨sub a ha,fun eq => KP.mem_irrefl_d (ZF.modelsKP ZE) D (eq ▸ sub a ha)⟩,
      fun a ha ne => by
        obtain_dep ⟨p,q,pq,qa⟩ := map.dense a ha ne
        exact ⟨q,⟨(map.domain p q pq).2.1,(map.domain p q pq).2.2,qa⟩,(ran q).mpr ⟨p,pq⟩⟩⟩
  have f : E.IsSetFunctionFromTo J₀ F₀ B₀ A₀ :=
    ⟨mapFn.1,mapFn.2.1,fun a ha => (mapFn.2.2 a ha).imp fun q h => ⟨(ran q).mpr ⟨a,h.2⟩,h.2⟩⟩
  have sur : E.IsSetSurjectiveOnto J₀ F₀ B₀ A₀ := fun a ha => by
    obtain_dep ⟨p,pa⟩ := (ran a).mp ha
    exact ⟨p,mapFn.input_mem_of_pairMember pa,pa⟩
  have sm := basis₀.size_l z ZE ki kf (fun p hp => (nh.cone.1 p hp).1) size
  have ord := image_ordinal_l k ki kf z.1 (internal_foundation_l OQ z small) oκ
  exact_pack ⟨c,hc,k,ki,kf,kc,fun a => (gval_check_map_l OQ z small hc k kc a (k a)).mpr rfl,
    D,U,k C,A₀,_,OU,hU,ht,top,dense,ZF.ordinal_image_bound_l J₀ ZE ord sm f sur,iso.symm_l⟩

variable (zC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l zC
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- 在原大扩张内读取小泛型后，SH11 比较两边实际顶条件的真值。
    同一实际中间商及检查嵌入同时比较任意高度和全部查询码，包含第一步新增的实参数。 -/
theorem cr_shell_top_l {ω η B S W o κ μ P R Q T b τ : M.Domain}
    (hw : M.IsOmega ω) (height : M.IsSetFunctionFromTo J η ω W)
    (empty : ∀ x, ¬ M.mem x o) (row : Entry_d M o κ η)
    (card : M.IsUncountableCardinal J ω κ) (p : Fp_product_d Z ω η B S)
    (O : Cond_order_d M P R P) (OQ : Cond_order_d M Q T Q)
    (size : M.CardinalLessOrEqual J P κ)
    (hμ : M.mem μ κ) (qsize : M.CardinalLessOrEqual J Q μ)
    {G : M.Domain → Prop} (g : Generic_d M P R P G) (gb : G b)
    (i : M.Domain → (ext M Z P R P G).Domain)
    (ii : Function.Injective i)
    (ifull : ∀ a x, (ext M Z P R P G).mem x (i a) ↔ ∃ s, M.mem s a ∧ i s = x)
    (ic : ∀ a t, Check_d M b a t → Qval_d M P R P G t (i a))
    {Y : (ext M Z P R P G).Domain} (ty : Qval_d M P R P G τ Y)
    (within : (ext M Z P R P G).MemberSubset Y (i Q))
    (small : Generic_d M Q T Q (fun q => (ext M Z P R P G).mem (i q) Y)) :
    let F := ext M Z P R P G
    let E := ext M Z Q T Q (fun q => F.mem (i q) Y)
    let ZE := preserves_zf_l OQ Z small
    let ZF₀ := preserves_zf_l O Z g
    ∃ c, F.mem (i c) Y ∧
      ∃ k : M.Domain → E.Domain, Function.Injective k ∧
        (∀ a x, E.mem x (k a) ↔ ∃ d, M.mem d a ∧ k d = x) ∧
        (∀ a t, Check_d M c a t → Qval_d M Q T Q (fun q => F.mem (i q) Y) t (k a)) ∧
        ∃ l : E.Domain → F.Domain, Function.Injective l ∧
          (∀ a x, F.mem x (l a) ↔ ∃ d, E.mem d a ∧ l d = x) ∧
          (∀ a, l (k a) = i a) ∧
          ∃ n m, Rp_name_d ZE (k ω) (k η) (k B) n ∧ Rp_name_d ZF₀ (i ω) (i η) (i B) m ∧
            ∀ δ r, Cr_top_d (k ω) (k δ) (k B) (k S) n r ↔
              Cr_top_d (i ω) (i δ) (i B) (i S) m (l r) := by
  let F := ext M Z P R P G
  let E := ext M Z Q T Q (fun q => F.mem (i q) Y)
  let ZF₀ := preserves_zf_l O Z g
  let ZCE := preserves_zfc_l OQ zC small
  let ZE := ZFC.models_zf_l ZCE
  obtain_dep ⟨c,hc,k,ki,kf,kc,_,D,U,t,A,L,OU,hU,ht,top,dense,sz,iso⟩ :=
    cr_shell_quotient_l Z O OQ card.1.1 size g gb i ii ifull ic ty within small
  let V := ext E ZE D U D L
  let ZV := preserves_zf_l OU ZE hU
  obtain_dep ⟨e,ec,ef,ei⟩ := check_map_l OU ZE hU ht
  have eg x := (gval_check_map_l OU ZE hU ht e ec x (e x)).mpr rfl
  obtain_dep ⟨f,fm,fi,fo,fg⟩ := iso
  have base a : f (e (k a)) = i a :=
    ((fg a _).mp (eg (k a))).unique_l O Z g ((gval_check_map_l O Z g gb i ic a (i a)).mpr rfl)
  have ff a x : F.mem x (f a) ↔ ∃ b, V.mem b a ∧ f b = x := by
    obtain ⟨b,rfl⟩ := fo x
    constructor
    · intro h
      exact ⟨b,(fm b a).mpr h,rfl⟩
    · rintro ⟨d,h,eq⟩
      exact eq ▸ (fm d a).mp h
  have full a x : F.mem x (f (e a)) ↔ ∃ b, E.mem b a ∧ f (e b) = x := by
    rw [ff]
    exact ⟨fun ⟨b,hb,eq⟩ => by
      obtain ⟨c,hc,rfl⟩ := (ef a b).mp hb
      exact ⟨c,hc,eq⟩,fun ⟨b,hb,eq⟩ => ⟨e b,(ef a _).mpr ⟨b,hb,rfl⟩,eq⟩⟩
  have ωE := image_omega_l (hEN := ZE.1) k ki kf Z (internal_foundation_l OQ Z small) hw
    (fun t => KP.difference_exists_d (ZF.modelsKP ZE) t (k ω))
  have ωF := image_omega_l (hEN := ZF₀.1) i ii ifull Z (internal_foundation_l O Z g) hw
    (fun t => KP.difference_exists_d (ZF.modelsKP ZF₀) t (i ω))
  have ωV := image_omega_l (hEN := ZV.1) e ei ef ZE (internal_foundation_l OU ZE hU) ωE
    (fun t => KP.difference_exists_d (ZF.modelsKP ZV) t (e (k ω)))
  have cardE : E.IsUncountableCardinal (kp_pair_l (ZF.modelsKP ZE)) (k ω) (k κ) :=
    ⟨small_cardinal_l OQ zC small hw card.2 hμ qsize hc k ki kf kc card.1,
      (image_member_l k ki kf).mpr card.2⟩
  have funE : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) (k η) (k ω) (k W) :=
    image_function_l k ki kf height
  have funF : F.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZF₀)) (i η) (i ω) (i W) :=
    image_function_l i ii ifull height
  have funV : V.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZV)) (e (k η)) (e (k ω)) (e (k W)) :=
    image_function_l e ei ef funE
  have pE := p.ground_image_l Z ZE k ki kf hw ωE height
  have pF := p.ground_image_l Z ZF₀ i ii ifull hw ωF height
  have pV := pE.ground_image_l ZE ZV e ei ef ωE ωV funE
  have emptyE x (hx : E.mem x (k o)) : False := by
    obtain_dep ⟨a,ha,_⟩ := (kf o x).mp hx
    exact empty a ha
  have rowE := (image_entry_iff_l k ki kf (KP.exists_pair (ZF.modelsKP Z)) ZE.1 o κ η).mp row
  obtain_dep ⟨n,hn⟩ := rp_name_exists_l ZE ωE funE pE
  obtain_dep ⟨m,hm⟩ := rp_name_exists_l ZF₀ ωF funF pF
  obtain_dep ⟨u,hu⟩ := rp_name_exists_l ZV ωV funV pV
  let ρ : Env V 4 := ⟨fun j => [e (k ω),e (k η),e (k B),u].get j,fun _ => u⟩
  have huF : Rp_name_d ZF₀ (i ω) (i η) (i B) (f u) := by
    let ψ := rp_name_m (.bound 0 : Term 4) (.bound 1) (.bound 2) (.bound 3)
    have a : Formula.satisfies ρ ψ := (rp_name_sat_l ZV ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr hu
    have sat := (rp_name_sat_l ZF₀ (image_env_l f ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp
      ((formula_image_l f fo fm ψ ρ).mp a)
    change Rp_name_d ZF₀ (f (e (k ω))) (f (e (k η))) (f (e (k B))) (f u) at sat
    simpa only [base] using sat
  have eq := (huF.unique_l ZF₀ hm)
  refine_pack ⟨c,hc,k,ki,kf,kc,f ∘ e,fi.comp ei,full,base,n,m,hn,hm,?_⟩
  intro δ r
  have smallTruth := cr_small_dense_top_l ZCE (δ := k δ) (r := r)
    ωE funE emptyE rowE cardE sz pE hn OU top dense hU ht e eg hu
  let ρ' : Env V 6 := ⟨fun j => [e (k ω),e (k δ),e (k B),e (k S),u,e r].get j,fun _ => u⟩
  let φ := cr_top_m (.bound 0 : Term 6) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
  have first : Formula.satisfies ρ' φ ↔ Cr_top_d (e (k ω)) (e (k δ)) (e (k B)) (e (k S)) u (e r) := cr_top_sat_l ZV ρ' ..
  have last : Formula.satisfies (image_env_l f ρ') φ ↔ Cr_top_d
      (f (e (k ω))) (f (e (k δ))) (f (e (k B))) (f (e (k S))) (f u) (f (e r)) :=
    cr_top_sat_l ZF₀ (image_env_l f ρ') ..
  rw [base,base,base,base,eq] at last
  exact smallTruth.trans (first.symm.trans ((formula_image_l f fo fm φ ρ').trans last))

end YesMetaZFC.SetTheory.Stationary
