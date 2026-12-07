import YesMetaZFC.SetTheory.Stationary.FullBoundedGeneric
import YesMetaZFC.SetTheory.Stationary.FullDecisions
import YesMetaZFC.Model.SetTheory.Reflection.RankClosure

/-! # Woodin 高度的全塔传递坍塌

Woodin 基数以下的完全 Jónsson 基数构成无界族。原始商中 J(δ) 的全部前驱
由地面低序数的规范副本穷尽。把同一序数对应编入实际秩函数，在塔扩张中
坍塌目标秩片段，得到序数高度为 check(δ) 的传递 ZFC 模型。低秩地面集与
它们的泛型迹在同一个坍塌中实际存在。有界成员判定表与泛型迹一起重建
每个低序数的任意扩张子集。
-/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (ZC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l ZC
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

theorem fe_woodin_p_l {ω δ V P R : M.Domain} {G : M.Domain → Prop}
    (hw : M.IsOmega ω) (woodin : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ft_carrier_d I ω V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d a b)
    (g : Generic_d M P R P G) :
    let E := extension_l M Z P R P G
    ∃ e : M.Domain → E.Domain, Function.Injective e ∧
      (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
      (∀ a, Gval_d M P R P G a (e a)) ∧
      ∃ U, E.TransitiveSet U ∧ E.MemberSubset (e V) U ∧
        E.IsLimitOrdinal (e δ) ∧
        V_d (kp_pair_l (ZF.modelsKP (preserves_zf_l (ft_order_l Z carrier order) Z g))) (e δ) U ∧
        (∀ x, E.mem x U ∧ E.IsOrdinal x ↔ E.mem x (e δ)) ∧
        ∃ nU : Nonempty {x // E.mem x U}, (rt_model_l U nU).Models ZFC ∧
          (∀ D, M.mem D V → ∃ H, E.mem H U ∧ ∀ y, E.mem y H ↔ ∃ a, M.mem a D ∧ G a ∧ e a = y) ∧
          (∀ μ, M.mem μ δ → ∀ y, E.MemberSubset y (e μ) → E.mem y U) ∧
          ∃ A q C L f, Fe_quotient_d Z (G := G) e V A q C L ∧ Wc_iso_d C L U f := by
  have cofinal := ft_jonsson_woodin_l ZC hw woodin
  have ⟨w,_,ho,above,regular,strong,_,_⟩ := woodin
  have eq : w = ω := Z.1.eq_of_same_members w ω (fun x => ⟨ho.2 ω hw.1 x,hw.2 w ho.1 x⟩)
  subst w
  let O := ft_order_l Z carrier order
  let E := extension_l M Z P R P G
  obtain_dep ⟨e,inj,full,ground,A,q,C,L,U,f,quot,iso,nU,model⟩ :=
    fe_extension_model_l ZC hw rank carrier order g above regular strong cofinal O
  have hE := preserves_zf_l O Z g
  have height := fe_p_height_cofinal_l ZC hw rank carrier order g hE e inj full quot iso above regular strong cofinal
  have cover : E.MemberSubset (e V) U := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (full V y).mp hy
    exact fe_ground_cover_l ZC hw rank carrier order g above regular strong hE e inj full quot iso hx
  have traces D (hD : M.mem D V) : ∃ H, E.mem H U ∧ ∀ y, E.mem y H ↔ ∃ a, M.mem a D ∧ G a ∧ e a = y :=
    fe_inacc_bounded_generic_l ZC hw rank carrier order g hE e inj full quot iso above regular strong hD
  have subsets μ (μδ : M.mem μ δ) y (hy : E.MemberSubset y (e μ)) : E.mem y U := by
    obtain_dep ⟨D,K,dV,kV,read⟩ := ft_bounded_decisions_l ZC hw woodin rank carrier order g μδ e ground y
    obtain_dep ⟨H,hU,hH⟩ := traces K kV
    let N := rt_model_l U nU
    let ZN := ZFC.models_zf_l model
    let m : N.Domain := ⟨e μ,cover _ ((full V _).mpr ⟨μ,ZF.v_ordinal_mem_l I Z rank μδ,rfl⟩)⟩
    let l : N.Domain := ⟨e D,cover _ ((full V _).mpr ⟨D,dV,rfl⟩)⟩
    let h : N.Domain := ⟨H,hU⟩
    let ρ : Env N 2 := ⟨Fin.cases h (fun _ => l),fun _ => m⟩
    let φ : UnarySchema 2 := {code := closedₛ (Formula.existsMem (.bound 1) (rd_entry0_m (.bound 1) .newest (.bound 3)))}
    have sat x : φ.denote ρ x ↔ ∃ p, N.mem p h ∧ Rd_entry_d x p l := by
      simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l ZN.1]
      rfl
    obtain_dep ⟨s,sep⟩ := ZF.separation_exists_d ZN φ ρ m
    have inside x (hx : E.mem x (e μ)) : E.mem x U := iso.transitive (e μ) m.property x hx
    have entry := YesMetaZFC.SetTheory.Internal.rt_entry_l iso.transitive nU hE.1
    have old := image_entry_iff_l e inj full (KP.exists_pair (ZF.modelsKP Z)) hE.1
    have equation x (hx : E.mem x (e μ)) : φ.denote ρ ⟨x,inside x hx⟩ ↔ E.mem x y := by
      obtain ⟨n,hn,rfl⟩ := (full μ x).mp hx
      let t : N.Domain := ⟨e n,inside _ hx⟩
      have mat : (∃ p : N.Domain, N.mem p h ∧ Rd_entry_d t p l) ↔ ∃ a, M.mem a K ∧ G a ∧ Rd_entry_d n a D := by
        constructor
        · rintro ⟨p,hp,np⟩
          obtain_dep ⟨a,ak,ga,eq⟩ := (hH p.val).mp hp
          exact ⟨a,ak,ga,(old n a D).mpr (eq.symm ▸ (entry _ _ _).mp np)⟩
        · rintro ⟨a,ak,ga,na⟩
          have ah := (hH (e a)).mpr ⟨a,ak,ga,rfl⟩
          let p : N.Domain := ⟨e a,iso.transitive H hU (e a) ah⟩
          exact ⟨p,ah,(entry _ _ _).mpr ((old n a D).mp na)⟩
      exact (sat t).trans (mat.trans (read n hn).symm)
    have eq := hE.1.eq_of_same_members s.val y (fun x => ⟨fun hx => by
      let t : N.Domain := ⟨x,iso.transitive s.val s.property x hx⟩
      obtain_dep ⟨hm,hs⟩ := (sep t).mp hx
      exact (equation x hm).mp hs,fun hx => by
        have hm := hy x hx
        exact (sep ⟨x,inside x hm⟩).mpr ⟨hm,(equation x hm).mpr hx⟩⟩)
    exact eq ▸ s.property

  have lim := regular.isLimitOrdinal
  have δE : E.IsLimitOrdinal (e δ) := by
    have trans : E.TransitiveSet (e δ) := by
      intro x hx y hy
      obtain ⟨a,aδ,rfl⟩ := (full δ x).mp hx
      obtain ⟨b,ba,rfl⟩ := (full a y).mp hy
      exact (full δ _).mpr ⟨b,lim.1.transitive a aδ b ba,rfl⟩
    obtain ⟨α,αδ⟩ := lim.2.1
    refine ⟨KP.ordinal_of_transitive_l (ZF.modelsKP hE) trans (fun x hx => ((height x).mpr hx).2),
      ⟨e α,(full δ _).mpr ⟨α,αδ,rfl⟩⟩,fun x hx => ?_⟩
    obtain ⟨a,aδ,rfl⟩ := (full δ x).mp hx
    obtain_dep ⟨b,bδ,ab⟩ := lim.2.2 a aδ
    exact ⟨e b,(full δ _).mpr ⟨b,bδ,rfl⟩,(full b _).mpr ⟨a,ab,rfl⟩⟩
  have rU := rt_rank_of_ordinal_subsets_l hE iso.transitive nU model δE height (by
    intro a y ha oa sub
    obtain ⟨μ,μδ,rfl⟩ := (full δ a).mp ((height a).mp ⟨ha,oa⟩)
    exact subsets μ μδ y sub)
  exact_pack ⟨e,inj,full,ground,U,iso.transitive,cover,δE,rU,height,nU,model,traces,subsets,A,q,C,L,f,quot,iso⟩

end YesMetaZFC.SetTheory.Stationary
