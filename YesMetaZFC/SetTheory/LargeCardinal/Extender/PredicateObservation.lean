import YesMetaZFC.SetTheory.LargeCardinal.Extender.GeneratedEdge
import YesMetaZFC.SetTheory.LargeCardinal.Extender.Strength
import YesMetaZFC.SetTheory.LargeCardinal.Extender.NameRecognition

/-! # 用有界谓词截面核对超幂的常值与原子关系
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j d f f' g g' P P' x y a b δ A V n : M.Domain}
variable {z t h H D D' F u v u' v' B L Q s T U W Q' T' H' D₀ : M.Domain}

private set_predicate Ep_observed_d / ep_observed_m (D P Q A f g H) in M using (Extensional M) :=
  ⟪∀ s ∈ D, ∀ x ∈ P, ∀ y ∈ Q, rd_entry0_sat_l(s,x,f) → rd_entry0_sat_l(s,y,g) →
    (s ∈ H ↔ x ∈ y ∨ Formula.satisfies_extensionalEq_iff_eq(x,y) ∧ x ∈ A)⟫

private theoremₛ ep_observed_delta_l {l} (D P Q A f g H : Term l) :
    (ep_observed_m D P Q A f g H).IsDelta0 :=
  .forallMem _ (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
    (.imp (rd_entry0_delta_l ..) (.iff (.mem ..) (.disj (.mem ..) (.conj (.atom ..) (.mem ..))))))))

private theoremₛ ep_const_delta_l {l} (D x f : Term l) : (rs_const_m D x f).IsDelta0 :=
  .forallMem _ (rd_entry0_delta_l ..)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

/-- 只对有界的值域和源谓词截面取像。支撑处的原子真值可以由给定的
测度迹计算，不需要预先知道整张图保持含谓词的无界公式。 -/
theoremₛ Eg_edge_d.observe_l (hw : M.IsOmega ω) (rank : V_d I δ X)
    (edge : Eg_edge_d k ω X Y j d L F) (fam : Em_family_d ω d L F)
    (src : Spred_d I c X A R) (dst : Spred_d I e Y B S)
    (fin : Ra_fin_map_d k X A Y B j) : Ep_observe_d I ω d L X R F j Y S := by
  have map := edge.map
  have tr := edge.src.transitive
  have ty := edge.target
  haveₛ⟨b,crit,low⟩ := edge.critical
  refine ⟨map.inject.1,?_,?_⟩
  · intro D a f x y z dx sf const xz value
    haveₛ⟨_,P,px,fn⟩ := sf
    haveₛ⟨f',ff,ay⟩ := value
    haveₛ⟨D',_,dd⟩ := map.inject.1.2.2 _ dx
    haveₛ⟨P',_,pp⟩ := map.inject.1.2.2 _ px
    have high : Fn0_d D' P' f' := by
      transferₛ from fn via map.delta using [dd,pp,ff,fn0_delta_l] reading fn0_sat_l
    have all : Rs_const_d D' z f' := by
      transferₛ from const via map.delta using [dd,xz,ff,ep_const_delta_l] reading rs_const_sat_l
    exact (fn0_function_l k high).1.2 _ _ _ ay (all _ (high.bound_l ay).1)
  intro n D a U f g y z nw inj sp au sf sg value value'
  haveₛ⟨_,P,px,fn⟩ := sf
  haveₛ⟨_,Q,qx,gn⟩ := sg
  haveₛ⟨f',ff,ay⟩ := value
  haveₛ⟨g',gg,az⟩ := value'
  haveₛ⟨D₀,D',dx,sp₀,dd,sp'⟩ := edge.src.spaces_l Z hw map crit.image nw
  obtain rfl := Z.1.eq_of_same_members D D₀ fun t => (sp _).trans (sp₀ t).symm
  haveₛ⟨P',py,pp⟩ := map.inject.1.2.2 _ px
  haveₛ⟨Q',qy,qq⟩ := map.inject.1.2.2 _ qx
  haveₛ⟨T,cut⟩ := ra_cut_exists_l k A P
  have tx := v_subset_mem_l I rank px (B := T) (fun _ h => (cut.1 _ h).1)
  haveₛ⟨T',_,tt⟩ := map.inject.1.2.2 _ tx
  have full := fin.cut pp tt cut
  obtainₛ H,spec := ⟪s ∈ D | Rp_atom_d[false] (X,R,f,g,s)⟫ using I
  have hd : M.MemberSubset H D := fun _ h => ((spec _).mp h).1
  have hx := v_subset_mem_l I rank dx hd
  haveₛ⟨H',_,hh⟩ := map.inject.1.2.2 _ hx
  have small : Ep_observed_d D P Q T f g H := by
    intro s sd u up v vq su sv
    have ux := tr _ px _ up
    have vx := tr _ qx _ vq
    have test : M.mem s H ↔ Rd_entry_d u v R := by
      refine ⟨fun sh => ?_,fun h => (spec _).mpr ⟨sd,u,ux,v,vx,su,sv,h⟩⟩
      haveₛ⟨_,u',_,v',_,su',sv',h⟩ := (spec _).mp sh
      exact (fn0_function_l k fn).1.2 _ _ _ su' su ▸ (fn0_function_l k gn).1.2 _ _ _ sv' sv ▸ h
    exact test.trans ((src.2.2 _ _).trans ((and_iff_right ux).trans ((and_iff_right vx).trans
      (or_congr Iff.rfl (and_congr Iff.rfl ((ra_cut_iff_l.mp cut _).trans (and_iff_right up)).symm)))))
  have big : Ep_observed_d D' P' Q' T' f' g' H' := by
    transferₛ from small via map.delta using [dd,pp,qq,tt,ff,gg,hh,ep_observed_delta_l] reading ep_observed_sat_l
  have fn' : Fn0_d D' P' f' := by
    transferₛ from fn via map.delta using [dd,pp,ff,fn0_delta_l] reading fn0_sat_l
  have gn' : Fn0_d D' Q' g' := by
    transferₛ from gn via map.delta using [dd,qq,gg,fn0_delta_l] reading fn0_sat_l
  have yp := (fn'.bound_l ay).2
  have zq := (gn'.bound_l az).2
  have value := big a (fn'.bound_l ay).1 y yp z zq ay az
  have read : M.mem a H' ↔ Rd_entry_d y z S := value.trans
    ((or_congr Iff.rfl (and_congr Iff.rfl ((ra_cut_iff_l.mp full _).trans (and_iff_right yp)))).trans
      ((dst.2.2 _ _).trans ((and_iff_right (ty _ py _ yp)).trans (and_iff_right (ty _ qy _ zq)))).symm)
  have hit := edge.trace n nw a ((co_inj0_iff_l k).mpr inj) H hx
  have seen : M.mem H U ↔ M.mem a H' := by
    constructor
    · intro hu
      haveₛ⟨_,W,hW,aw⟩ := hit.mp ⟨U,au,hu⟩
      exact map.inject.1.1.2 _ _ _ hW hh ▸ aw
    intro ah
    haveₛ⟨V,av,hv⟩ := hit.mpr ⟨fun _ h => (sp _).mp (hd _ h),H',hh,ah⟩
    exact fam.function _ _ _ av au ▸ hv
  have ultra := fam.at_l Z.1 au (fn0_of_function_l k inj.1) sp
  refine Iff.trans ?_ (seen.trans read)
  refine ⟨?_,fun hu => ⟨H,hu,fun _ h => ((spec _).mp h).2⟩⟩
  rintro ⟨V,vu,ok⟩
  have vd := ultra.1.1 V vu
  exact ultra.1.2.2.1 _ _ vu (fun _ h => (spec _).mpr ⟨vd _ h,ok _ h⟩) hd

end YesMetaZFC.SetTheory.LargeCardinal
