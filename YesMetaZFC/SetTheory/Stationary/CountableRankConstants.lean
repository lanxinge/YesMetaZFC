import YesMetaZFC.SetTheory.Stationary.CountableLimitGround
import YesMetaZFC.SetTheory.Stationary.FullGroundTable

/-! # 地面常值像在低塔坍塌中的实际图 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}} (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h

/-- 从地面常值代表表经实际商、因子逆图及坍塌读出整个小集合上的常值像。 -/
theorem cr_rank_constant_map_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (lim : M.IsLimitOrdinal m) {A q C S j D F : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b : (N).Domain} (ib : Cr_image_d hZFC h W b)
    (rel : Cr_rank_iso_d hZFC h e q j F D b) {T : M.Domain}
    (hT : M.mem T W) (tr : M.TransitiveSet T) :
    ∃ H, Fn0_d (e T) D H ∧ ∀ x y, Rd_entry_d x y H ↔
      ∃ z p, M.mem z T ∧ e z = x ∧ Cr_image_d hZFC h z p ∧ Cr_rank_copy_d hZFC h e q j F p y := by
  let z := ZF.modelsKP hE
  obtain_dep ⟨H,hH,readH⟩ := fe_ground_image_map_l hZFC h.omega lim h.rank h.carrier h.order
    h.generic hE e inj full quot hT tr
  let ψ : BinarySchema 3 := { code := closedₛ .existsE (.existsE
    (.conj (rd_entry0_m (.bound 3) (.bound 1) (.bound 4))
      (.conj (rd_entry0_m .newest (.bound 1) (.bound 5)) (rd_entry0_m .newest (.bound 2) (.bound 6))))) }
  let Ξ : Env E 3 := ⟨fun i => [H,j,F].get i,fun _ => H⟩
  have sat x y : ψ.denote Ξ x y ↔ ∃ b a, Rd_entry_d x b H ∧ Rd_entry_d a b j ∧ Rd_entry_d a y F := by
    simp only [ψ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l hE.1]
    rfl
  have row x y (hx : E.mem x (e T)) : ψ.denote Ξ x y ↔
      ∃ z p, M.mem z T ∧ e z = x ∧ Cr_image_d hZFC h z p ∧ Cr_rank_copy_d hZFC h e q j F p y := by
    obtain ⟨v,hv,rfl⟩ := (full T x).mp hx
    obtain_dep ⟨B,_,vB⟩ := hH.2.1 (e v) hx
    obtain_dep ⟨r,ir,rB⟩ := readH v hv B vB
    constructor
    · rintro hvy
      obtain_dep ⟨B',a,vB',aB',ay⟩ := (sat _ _).mp hvy
      have same := (fn0_function_l z hH).1.2 (e v) B B' vB vB'
      subst B'
      obtain_dep ⟨p,ip⟩ := cr_image_total_l hZFC h v
      have eq := (ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) ir ip).mpr rfl
      exact_pack ⟨v,p,hv,rfl,ip,a,⟨B,aB',eq ▸ rB⟩,ay⟩
    · rintro ⟨s,p,_,eq,ip,a,⟨b,ab,pb⟩,ay⟩
      cases inj eq
      have eq := (rB.equality_l Z h.order h.generic quot pb).mp
        ((ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) ir ip).mpr rfl)
      exact (sat _ _).mpr ⟨b,a,eq ▸ vB,ab,ay⟩
  have uniq x (hx : E.mem x (e T)) y y' (hy : ψ.denote Ξ x y) (hy' : ψ.denote Ξ x y') : y = y' := by
    obtain_dep ⟨v,p,_,ex,ip,py⟩ := (row x y hx).mp hy
    obtain_dep ⟨w,r,_,ew,ir,rz⟩ := (row x y' hx).mp hy'
    cases inj (ex.trans ew.symm)
    exact (rel.compare p r y y' py rz).1.mp (cr_to_high_injective_l Z h.order h.generic ω η
      ((ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) ip ir).mpr rfl))
  obtain_dep ⟨F',fn,read⟩ := ZF.exists_setFunctionFromTo_of_denote hE (kp_pair_l z) ψ Ξ
    (source := e T) (target := D)
    (fun x hx => by
      obtain ⟨v,hv,rfl⟩ := (full T x).mp hx
      obtain_dep ⟨p,ip⟩ := cr_image_total_l hZFC h v
      obtain_dep ⟨y,py⟩ := (rel.left p).mp ((cr_image_member_l hZFC h ip ib).mpr (v_transitive_l I h.rank T hT v hv))
      exact ⟨y,(row _ _ hx).mpr ⟨v,p,hv,rfl,ip,py⟩⟩)
    uniq (fun x y hx hxy => by
      obtain_dep ⟨_,p,_,_,_,py⟩ := (row x y hx).mp hxy
      exact (rel.right y).mpr ⟨p,py⟩)
  refine ⟨F',fn0_of_function_l z fn,fun x y => (read x y).trans ⟨?_,?_⟩⟩
  · exact fun ⟨hx,hxy⟩ => (row x y hx).mp hxy
  · rintro ⟨v,p,hv,rfl,ip,py⟩
    have hx : E.mem (e v) (e T) := (image_member_l e inj full).mpr hv
    exact ⟨hx,(row _ _ hx).mpr ⟨v,p,hv,rfl,ip,py⟩⟩

end YesMetaZFC.SetTheory.Stationary
