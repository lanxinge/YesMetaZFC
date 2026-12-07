import YesMetaZFC.Model.Forcing.Collapse.FirstBlockCoherence

/-! # 联合积与逐步扩张的同构保留原前缀名字 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel
universe u
variable {M : Structure.{u}}
local_alias "ext" => Internal.extension_l

private theorem curry_prefix_l (hZF : M.Models ZF) {B C D x t : M.Domain}
    (n : Name_d M C x) (n' : Name_d M D x) (c : Curry_d M B C x t) : Curry_d M B D x t := by
  obtain_dep ⟨S,hx,supp⟩ := n
  obtain_dep ⟨H,hH,ht⟩ := c
  let ρ : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  let φ : UnarySchema 1 := {code := closedₛ name_m (.bound 1) .newest}
  obtain_dep ⟨S',hs⟩ := ZF.separation_exists_d hZF φ ρ S
  have keep a : M.mem a S' ↔ M.mem a S ∧ Name_d M D a :=
    (hs a).trans (and_congr_right fun _ => readₛ name_sat_l M hZF.1 ..)
  obtain_dep ⟨J,cut⟩ := ZF.exists_restriction hZF (kp_pair_l (ZF.modelsKP hZF)) H S'
  refine ⟨J,⟨cut.1,?_⟩,(cut.2 x t).mpr ⟨(keep x).mpr ⟨hx,n'⟩,ht⟩⟩
  intro a b ab
  obtain_dep ⟨ha,ab'⟩ := (cut.2 a b).mp ab
  obtain_dep ⟨haS,haD⟩ := (keep a).mp ha
  obtain_dep ⟨deps,read⟩ := hH.2 a b ab'
  have kept {u c} (uc : Entry_d M u c a) : M.mem u S' :=
    (keep u).mpr ⟨(supp_entry_l M supp haS uc).1,(name_entry_l M haD uc).1⟩
  refine ⟨fun u p up => ?_,fun v => ?_⟩
  · obtain_dep ⟨w,uw⟩ := deps u p up
    exact ⟨w,(cut.2 u w).mpr ⟨kept up,uw⟩⟩
  · constructor
    · intro hv
      obtain_dep ⟨u,c,w,p,s,k,uc,hc,cp,uw,hk,vk⟩ := (read v).mp hv
      exact_pack ⟨u,c,w,p,s,k,uc,(name_entry_l M haD uc).2,cp,(cut.2 u w).mpr ⟨kept uc,uw⟩,hk,vk⟩
    · rintro ⟨u,c,w,p,s,k,uc,_,cp,uw,hk,vk⟩
      exact (read v).mpr ⟨u,c,w,p,s,k,uc,(supp_entry_l M supp haS uc).2,cp,((cut.2 u w).mp uw).2,hk,vk⟩

/-- 同一个二次扩张中，短联合积原名与全联合积原名先变成同一个第二步名称，
    再沿原有限前缀的正则包含取到相同的全层值。 -/
theorem Prod_d.step_prefix_l (hZF : M.Models ZF) {ω η W Q T b P R J U : M.Domain}
    (hw : M.IsOmega ω) (heights : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP hZF)) η ω W)
    (O : Cond_order_d M Q T Q) (top : ∀ q, M.mem q Q → Entry_d M q b T)
    (product : Fp_product_d hZF ω η P R) (joint : Prod_d hZF Q T P R J U) (OJ : Cond_order_d M J U J)
    {g : M.Domain → Prop} (hg : Generic_d M Q T Q g) (hb : g b)
    (j : M.Domain → (ext M hZF Q T Q g).Domain)
    (ji : Function.Injective j) (jf : ∀ a y, (ext M hZF Q T Q g).mem y (j a) ↔ ∃ x, M.mem x a ∧ j x = y)
    (checks : ∀ a t, Check_d M b a t → Qval_d M Q T Q g t (j a))
    {K : (ext M hZF Q T Q g).Domain → Prop}
    (k : Generic_d (ext M hZF Q T Q g) (j P) (j R) (j P) K) :
    let E := ext M hZF Q T Q g
    let ZE := preserves_zf_l O hZF hg
    let F := Prod_generic_d hZF J j K
    let X := ext M hZF J U J F
    let Y := ext E ZE (j P) (j R) (j P) K
    Generic_d M J U J F ∧ ∃ f : X.Domain → Y.Domain,
      (∀ a b, X.mem a b ↔ Y.mem (f a) (f b)) ∧ Function.Injective f ∧ Function.Surjective f ∧
      (∀ (x : M.Domain) (a : X.Domain), Gval_d M J U J F x a ↔ Gval_d E (j P) (j R) (j P) K (j x) (f a)) ∧
      ∀ m C S D V : M.Domain, M.mem m ω → Fp_prefix_d hZF ω η m C S →
        Prod_d hZF Q T C S D V → Cond_order_d M D V D →
        let H : M.Domain → Prop := fun p => M.mem p D ∧ F p
        let L : E.Domain → Prop := fun p => E.mem p (j C) ∧ K p
        let Xn := ext M hZF D V D H
        let Yn := ext E ZE (j C) (j S) (j C) L
        ∃ e : Xn.Domain → Yn.Domain,
          (∀ a b, Xn.mem a b ↔ Yn.mem (e a) (e b)) ∧ Function.Injective e ∧ Function.Surjective e ∧
          (∀ x a, Gval_d M D V D H x a ↔ Gval_d E (j C) (j S) (j C) L (j x) (e a)) ∧
          ∀ x y, (∃ τ, Qval_d M D V D H τ x ∧ Qval_d M J U J F τ y) ↔
            ∃ σ, Qval_d E (j C) (j S) (j C) L σ (e x) ∧ Qval_d E (j P) (j R) (j P) K σ (f y) := by
  let E := ext M hZF Q T Q g
  let ZE := preserves_zf_l O hZF hg
  let F := Prod_generic_d hZF J j K
  let OP := product.order_l hZF
  have omega : E.IsOmega (j ω) := image_omega_l (hEN := ZE.1) j ji jf hZF
    (internal_foundation_l O hZF hg) hw (fun t => KP.difference_exists_d (ZF.modelsKP ZE) t (j ω))
  have heights' : E.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP ZE)) (j η) (j ω) (j W) :=
    image_function_l j ji jf heights
  have p' := product.ground_image_l hZF ZE j ji jf hw omega heights
  have hh := joint.extension_values_l hZF O OP OJ top hg hb j checks (fun _ _ _ _ => Iff.rfl) (p'.order_l ZE) k
  obtain_dep ⟨gF,D₀,F₀,edge₀,lab₀,f,fm,fi,fo,fg,fv⟩ := hh
  refine_pack ⟨gF,f,fm,fi,fo,fg,?_⟩
  intro m C S D V hm stage short OD
  let H := fun p => M.mem p D ∧ F p
  let L := fun p => E.mem p (j C) ∧ K p
  let OS := stage.order_l hZF
  have hi := (image_member_l j ji jf).mpr hm
  have stage' := stage.ground_image_l hZF ZE j ji jf hw omega heights hm
  obtain_dep ⟨lk,v,vi,_,vv,_⟩ := stage'.extension_l ZE p' omega hi heights' k
  obtain_dep ⟨_,a,ai,_,av⟩ := joint.prefix_extension_l hZF short stage product hw hm heights O OJ OD (hg.proper b hb).1 top gF
  have subC {p} (hp : M.mem p C) : M.mem p P := ((stage.product_read_l hZF product hm).1 p).mp hp |>.1
  have subD {p} (hp : M.mem p D) : M.mem p J := by
    obtain_dep ⟨q,hq,s,hs,pair⟩ := (short.pair p).mp hp
    exact (joint.pair p).mpr ⟨q,hq,s,subC hs,pair⟩
  have same : Prod_generic_d hZF D j L = H := by
    funext p
    apply propext
    constructor
    · rintro ⟨hp,q,s,qs,hq,_,ks⟩
      exact_pack ⟨hp,subD hp,q,s,qs,hq,ks⟩
    · rintro ⟨hp,_,q,s,qs,hq,ks⟩
      exact_pack ⟨hp,q,s,qs,hq,(image_member_l j ji jf).mpr (short.components_l hZF hp qs).2,ks⟩
  have left := short.extension_values_l hZF O OS OD top hg hb j checks (fun _ _ _ _ => Iff.rfl) (stage'.order_l ZE) lk
  rw [same] at left
  obtain_dep ⟨_,D₁,F₁,edge₁,lab₁,e,em,ei,eo,eg,ev⟩ := left
  have restriction p q : Entry_d M p q F₁ ↔ M.mem p D ∧ Entry_d M p q F₀ := by
    rw [edge₁,edge₀]
    exact ⟨fun ⟨hp,h⟩ => ⟨hp,subD hp,h⟩,fun ⟨hp,_,h⟩ => ⟨hp,h⟩⟩
  have commute x : v (e x) = f (a x) := by
    obtain_dep ⟨τ,nt,tv⟩ := value_name_l x
    obtain ⟨σ,ns⟩ := nmap_exists_l M hZF F₀ τ
    have n₁ := (nmap_restriction_l hZF restriction nt).mp ns
    obtain_dep ⟨d,u,cu,du,ue⟩ := ev x τ σ tv n₁
    have nσ := nmap_name_l M hZF (fun p q pq => lab₁ p q pq) n₁
    have nσ' := nmap_name_l M hZF (fun p q pq => lab₀ p q pq) ns
    have left : Curry_val_d M hZF Q T Q D₀ g (j P) (j R) K σ (v (e x)) :=
      ⟨d,u,curry_prefix_l hZF nσ nσ' cu,du,vv _ _ ue⟩
    exact curry_value_unique_l hZF left (fv _ _ _ (av _ _ tv) ns)
  refine_pack ⟨e,em,ei,eo,eg,fun x y => ?_⟩
  have lhs : (∃ τ, Qval_d M D V D H τ x ∧ Qval_d M J U J F τ y) ↔ a x = y :=
    ⟨fun ⟨τ,hτ,hy⟩ => qval_unique_l (av x τ hτ) hy,fun eq => by
      obtain_dep ⟨τ,_,hτ⟩ := value_name_l x
      exact ⟨τ,hτ,eq ▸ av x τ hτ⟩⟩
  have rhs : (∃ σ, Qval_d E (j C) (j S) (j C) L σ (e x) ∧ Qval_d E (j P) (j R) (j P) K σ (f y)) ↔
      v (e x) = f y := by
    constructor
    · rintro ⟨σ,hσ,hy⟩
      exact qval_unique_l (vv (e x) σ hσ) hy
    · intro eq
      obtain_dep ⟨σ,_,hσ⟩ := value_name_l (e x)
      exact ⟨σ,hσ,eq ▸ vv (e x) σ hσ⟩
  exact lhs.trans ((fi.eq_iff.symm.trans ((commute x).symm ▸ Iff.rfl)).trans rhs.symm)

end YesMetaZFC.Model.Forcing.Internal
