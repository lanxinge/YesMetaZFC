import YesMetaZFC.SetTheory.Stationary.CountableRankConstants

/-! # 低塔极限逐点固定检查自然数 -/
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
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)

/-- 在扩张的实际常值图上作内部 ω 归纳，故结论也适用于非标准自然数。 -/
theorem cr_rank_omega_point_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ x y, E.mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y)
    (lim : M.IsLimitOrdinal m) (above : M.mem ω m)
    {A q C S j D F : E.Domain} (quot : Fe_quotient_d Z (G := G) e W A q C S)
    {b : (N).Domain} (ib : Cr_image_d hZFC h W b) (tb : (N).TransitiveSet b)
    (td : E.TransitiveSet D) (rel : Cr_rank_iso_d hZFC h e q j F D b) :
    ∀ n p, M.mem n ω → Cr_image_d hZFC h n p → Cr_rank_copy_d hZFC h e q j F p (e n) := by
  obtain_dep ⟨H,fn,read⟩ := cr_rank_constant_map_l hZFC h hE e inj full lim quot ib rel
    (ZF.v_ordinal_mem_l I Z h.rank above) (h.omega.transitive (ZF.modelsKP Z))
  let u := ZF.modelsKP hE
  have hw := image_omega_l (hEN := hE.1) e inj full Z (fun _ => KP.mem_minimal_exists_d u) h.omega
    (fun T => KP.difference_exists_d u T (e ω))
  have ⟨n₀,_,hn₀⟩ := hw.1.1
  obtain_dep ⟨y₀,yD,n₀y₀⟩ := fn.2.1 n₀ hn₀
  obtain_dep ⟨_,p₀,_,_,_,p₀y₀⟩ := (read _ _).mp n₀y₀
  let nb : Nonempty {p // (N).mem p b} := ⟨⟨p₀,(rel.left _).mpr ⟨_,p₀y₀⟩⟩⟩
  let nd : Nonempty {x // E.mem x D} := ⟨⟨y₀,yD⟩⟩
  have fixed : ∀ x, E.mem x (e ω) → Rd_entry_d x x H := by
    apply hw.induction (fun x => Rd_entry_d x x H)
    · let φ : UnarySchema 1 := { code := closedₛ rd_entry0_m .newest .newest (.bound 1) }
      let τ : Env E 1 := ⟨fun _ => H,fun _ => H⟩
      obtain_dep ⟨Y,hY⟩ := ZF.separation_exists_d hE φ τ (e ω)
      exact ⟨Y,fun x => (hY x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l hE.1 ..)⟩
    · intro x hx
      obtain_dep ⟨o,empty,ho⟩ := h.omega.1.1
      have eq : e o = x := hE.1.eq_of_same_members _ _ fun z =>
        ⟨fun hz => ((full o z).mp hz).elim fun a ha => (empty a ha.1).elim,fun hz => (hx z hz).elim⟩
      obtain_dep ⟨y,_,oy⟩ := fn.2.1 (e o) ((image_member_l e inj full).mpr ho)
      obtain_dep ⟨a,p,_,ea,ip,py⟩ := (read _ _).mp oy
      cases inj ea
      let φ : Formula 1 1 := Formula.forallMem .newest .falsum
      have cl : φ.FreeClosed := by decide
      let σ : Env M 1 := ⟨fun _ => o,fun _ => o⟩
      let τ : Env (N) 1 := ⟨fun _ => p,fun _ => p⟩
      let ν : Env E 1 := ⟨fun _ => y,fun _ => y⟩
      have ht : Formula.satisfies σ φ := (Formula.satisfies_forallMem_iff σ _ _).mpr
        (fun z hz => (empty z hz).elim)
      have he := (rel.delta_l hZFC h tb td nb nd φ cl (.forallMem _ .falsum) τ ν (fun _ => py)).mp
        ((cr_ground_elementary_l hZFC h φ cl σ τ (fun _ => ip)).mp ht)
      have ey : y = e o := hE.1.eq_of_same_members _ _ fun z =>
        ⟨fun hz => ((Formula.satisfies_forallMem_iff ν _ _).mp he z hz).elim,
          fun hz => ((full o z).mp hz).elim fun a ha => (empty a ha.1).elim⟩
      exact eq ▸ ey ▸ oy
    · intro x hx xx y sy
      obtain_dep ⟨v,sv,hv⟩ := hw.1.2 x hx
      have vy := Structure.SuccessorOf.eq hE.1 sv sy
      subst y
      obtain_dep ⟨y,_,vy⟩ := fn.2.1 v hv
      obtain_dep ⟨n,p,_,rfl,ip,px⟩ := (read x x).mp xx
      obtain_dep ⟨s,r,_,rfl,ir,ry⟩ := (read v y).mp vy
      let σ : Env M 2 := ⟨Fin.cases s (fun _ => n),fun _ => n⟩
      let τ : Env (N) 2 := ⟨Fin.cases r (fun _ => p),fun _ => p⟩
      let ν : Env E 2 := ⟨Fin.cases y (fun _ => e n),fun _ => e n⟩
      let φ : Formula 1 2 := KP.succ0_m (.bound 0) (.bound 1)
      have cl : φ.FreeClosed := KP.succ0_m_freeClosed _ _ rfl rfl
      have d := KP.succ0_delta_l (.bound (0 : Fin 2)) (.bound 1)
      have hs := (delta0_image_l e inj full d σ).mpr
        ((KP.succ0_sat_l hE.1 (image_env_l e σ) (.bound 0) (.bound 1)).mpr sv)
      have ht := (cr_ground_elementary_l hZFC h φ cl σ τ (Fin.cases ir (fun _ => ip))).mp hs
      have he := (KP.succ0_sat_l hE.1 ν (.bound 0) (.bound 1)).mp
        ((rel.delta_l hZFC h tb td nb nd φ cl d τ ν (Fin.cases ry (fun _ => px))).mp ht)
      exact Structure.SuccessorOf.eq hE.1 he sv ▸ vy
  intro n p hn ip
  obtain_dep ⟨v,r,_,eq,ir,rv⟩ := (read (e n) (e n)).mp (fixed (e n) ((image_member_l e inj full).mpr hn))
  cases inj eq
  have same := cr_to_high_injective_l Z h.order h.generic ω η
    ((ft_image_eq_l Z h.order h.generic (fun _ hq => ft_generic_point_l Z h.carrier h.generic hq) ir ip).mpr rfl)
  exact same ▸ rv

end YesMetaZFC.SetTheory.Stationary
