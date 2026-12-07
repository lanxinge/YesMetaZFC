import YesMetaZFC.Model.Forcing.TwoStep.Names.Isomorphism
import YesMetaZFC.Model.Forcing.TwoStep.Names.Check
import YesMetaZFC.Model.Forcing.TwoStep.Generic.Recovery

/-! # 任意二步泛型在原地参数上的精确扩张分解 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project
universe u
variable {M : Structure.{u}} {B R z b A T W C S : M.Domain}

/-- 真实二步滤子分解后的扩张同构逐个保留地面检查值，第二阶段使用规范化后的关系。 -/
theorem two_step_factors_over_l (O : Cond_order_d M B R z) (Z : M.Models ZF)
    (h : Two_step_d M B R z b A T W C S) (L : Cond_order_d M C S C) (nT : Name_d M B T)
    (pre : Forces_d M B R z (preord_m (.bound 0) (.bound 1)) (ord_env_l M A T) b)
    {V : M.Domain → Prop} (g : Generic_d M C S C V) :
    let G := First_generic_d M B R V
    let E := extension_l M Z B R z G
    ∃ g₀ : Generic_d M B R z G, G b ∧
      ∃ Q D J : E.Domain, Qval_d M B R z G A Q ∧ Qval_d M B R z G T D ∧
        (∀ p q, Entry_d E p q J ↔ E.mem p Q ∧ E.mem q Q ∧ Entry_d E p q D) ∧
      let H := Second_generic_d M Z B R z G V Q D
      Cond_order_d E Q J Q ∧ Generic_d E Q J Q H ∧
      let F := extension_l E (preserves_zf_l O Z g₀) Q J Q H
      ∃ j : M.Domain → E.Domain,
        (∀ x t, Check_d M b x t → Qval_d M B R z G t (j x)) ∧
        (∀ a x, E.mem x (j a) ↔ ∃ b, M.mem b a ∧ j b = x) ∧ Function.Injective j ∧
        Miso_over_d (extension_l M Z C S C V) F (Gval_d M C S C V) (fun a => Gval_d E Q J Q H (j a)) := by
  let G := First_generic_d M B R V
  let E := extension_l M Z B R z G
  obtain_dep ⟨g₀,Q,D,J,hQ,hD,hJ,K,g₁,_⟩ := two_step_factors_l O Z h L nT pre g
  let H := Second_generic_d M Z B R z G V Q D
  obtain ⟨x,hx⟩ := g.inhabited
  obtain_dep ⟨p,s,ps,_,pb,_⟩ := (h.conditions x).mp (g.proper x hx).1
  have gb : G b := ⟨h.base,x,p,s,hx,ps,pb.2.2⟩
  obtain_dep ⟨j,checks,full,inj⟩ := check_map_l O Z g₀ gb
  have rel a c (ha : E.mem a Q) (hc : E.mem c Q) : Entry_d E a c D ↔ Entry_d E a c J :=
    ⟨fun h => (hJ a c).mpr ⟨ha,hc,h⟩,fun h => ((hJ a c).mp h).2.2⟩
  have same : V = Compose_generic_d M B R z C G H := funext fun x => propext (two_step_recover_l O Z h L g hQ hD x)
  have over (V' : M.Domain → Prop) (eq : V' = Compose_generic_d M B R z C G H) :
      Miso_over_d (extension_l M Z C S C V') (extension_l E (preserves_zf_l O Z g₀) Q J Q H)
        (Gval_d M C S C V') (fun a => Gval_d E Q J Q H (j a)) := by
    subst V'
    obtain_dep ⟨f,val,mem,fi,fo⟩ := two_step_iso_l O Z g₀ h L hQ hD rel K g₁ gb
    exact ⟨f,mem,fi,fo,curry_ground_l O Z g₀ h K g₁ (same ▸ g) f val fi gb j checks⟩
  exact_pack ⟨g₀,gb,Q,D,J,hQ,hD,hJ,K,g₁,j,checks,full,inj,over V same⟩

end YesMetaZFC.Model.Forcing.Internal
