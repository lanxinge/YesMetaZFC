import YesMetaZFC.SetTheory.Stationary.CountableRankConstants
import YesMetaZFC.SetTheory.Stationary.FullPHeight

/-! # 低塔秩段的精确序数高度 -/
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {E : Structure.{v}}

private theorem cr_ord_le_l (z : E.Models ZF) {A B F : E.Domain}
    (a : E.IsOrdinal A) (b : E.IsOrdinal B) (fn : Fn0_d A B F)
    (inc : ∀ i j x y, E.mem i j → Rd_entry_d i x F → Rd_entry_d j y F → E.mem x y) :
    E.MemberSubset A B := by
  let s : Env E 1 := ⟨fun _ => F,fun _ => F⟩
  let φ : UnarySchema 1 := { code := closedₛ .existsE (.conj (rd_entry0_m (.bound 1) .newest (.bound 2)) (.mem .newest (.bound 1))) }
  obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d z φ s A
  have read i : E.mem i D ↔ E.mem i A ∧ ∃ x, Rd_entry_d i x F ∧ E.mem x i := by
    apply (hD i).trans
    simp only [schema_read, φ,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,
      rd_entry0_sat_l z.1,Formula.satisfies_mem_iff]
    rfl
  have no i (hi : E.mem i D) : False := by
    obtain_dep ⟨j,hj,least⟩ := a.wellOrder.least D (fun i hi => ((read i).mp hi).1) ⟨i,hi⟩
    obtain_dep ⟨hjA,x,jx,hx⟩ := (read j).mp hj
    have hxA := a.transitive j hjA x hx
    obtain_dep ⟨y,_,xy⟩ := fn.2.1 x hxA
    have hxD := (read x).mpr ⟨hxA,y,xy,inc x j y x hx xy jx⟩
    rcases least x hxD with same | jt
    · exact KP.mem_irrefl_d (ZF.modelsKP z) x ((same x).mp hx)
    · exact KP.mem_irrefl_d (ZF.modelsKP z) x (a.wellOrder.linear.trans x hxA j hjA x hxA hx jt)
  intro i hi
  obtain_dep ⟨x,hx,ix⟩ := fn.2.1 i hi
  rcases Structure.IsOrdinal.trichotomy z.1 (a.mem hi) (b.mem hx)
    (KP.difference_exists_d (ZF.modelsKP z)) (KP.intersection_exists_d (ZF.modelsKP z) i x) with eq | lt | gt
  · exact (z.1.eq_of_same_members _ _ eq).symm ▸ hx
  · exact b.transitive x hx i lt
  · exact (no i ((read i).mpr ⟨hi,x,ix,gt⟩)).elim

variable (hZFC : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l hZFC
local_alias "I" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l hZFC))
variable {ω m W P R a U K η L ρ : M.Domain} {G : M.Domain → Prop}
  (h : Cr_context_d hZFC ω m W P R a U K η L ρ G)
local_alias "N" => cr_structure_l hZFC h
local_alias "NZ" => ZFC.models_zf_l (cr_models_zfc_l hZFC h)
local_alias "k" => cr_to_high_l (ZFC.models_zf_l hZFC) h.order h.generic ω η

/-- 序数判断在真实秩坍塌中绝对。 -/
theorem Cr_rank_iso_d.ordinal_l {e : M.Domain → E.Domain} {q j F D : E.Domain} {b : (N).Domain}
    (rel : Cr_rank_iso_d hZFC h e q j F D b) (hE : E.Models KP) (tb : (N).TransitiveSet b)
    (td : E.TransitiveSet D) {p x} (px : Cr_rank_copy_d hZFC h e q j F p x) :
    (N).IsOrdinal p ↔ E.IsOrdinal x := by
  let p₀ := (rel.left p).mpr ⟨x,px⟩
  let x₀ := (rel.right x).mpr ⟨p,px⟩
  let nb : Nonempty {p // (N).mem p b} := ⟨⟨p,p₀⟩⟩
  let nd : Nonempty {x // E.mem x D} := ⟨⟨x,x₀⟩⟩
  let σ : Env (N) 1 := ⟨fun _ => p,fun _ => p⟩
  let τ : Env E 1 := ⟨fun _ => x,fun _ => x⟩
  exact (KP.ord0_sat_l (ZF.modelsKP NZ) σ .newest).symm.trans
    ((rel.delta_l hZFC h tb td nb nd _ (KP.ord0_m_freeClosed _ rfl) (KP.ord0_delta_l _)
      σ τ (fun _ => px)).trans (KP.ord0_sat_l hE τ .newest))

/-- 低塔常值序数在内部形成保序图，故低塔高度达到上方坍塌的精确高度。 -/
theorem cr_rank_height_l (hE : E.Models ZF)
    (e : M.Domain → E.Domain) (inj : Function.Injective e)
    (full : ∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (meas : Measurable_d I m) {A q C S V f C₀ S₀ j D F : E.Domain}
    (quot : Fe_quotient_d Z (G := G) e W A q C S) (iso : Wc_iso_d C S V f)
    (lo : Wc_iso_d C₀ S₀ D F) (map : E.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP hE)) j C₀ C)
    {b : (N).Domain} (ib : Cr_image_d hZFC h W b) (rel : Cr_rank_iso_d hZFC h e q j F D b) :
    ∀ x, E.mem x D ∧ E.IsOrdinal x ↔ E.mem x (e m) := by
  let u := ZF.modelsKP hE
  let J := kp_pair_l u
  have fj := measurable_fully_jonsson_l hZFC h.omega meas
  obtain_dep ⟨w,iw⟩ := cr_image_total_l hZFC h ω
  obtain_dep ⟨t,it⟩ := cr_image_total_l hZFC h m
  obtain_dep ⟨_,tb,_,_⟩ := cr_rank_model_l hZFC h iw it ib fj.2.1 fj.2.2.1 fj.2.2.2.1
  obtain_dep ⟨_,trans,_,_⟩ := ft_rank_model_l hZFC h.omega h.rank h.carrier h.order h.generic meas it ib
  have height := fe_p_height_l hZFC h.omega h.rank h.carrier h.order h.generic hE e inj full quot iso meas
  let σ : Env M 1 := ⟨fun _ => m,fun _ => m⟩
  have hm : E.IsOrdinal (e m) := (KP.ord0_sat_l u (image_env_l e σ) .newest).mp
    ((delta0_image_l e inj full (KP.ord0_delta_l .newest) σ).mp
      ((KP.ord0_sat_l (ZF.modelsKP Z) σ .newest).mpr meas.1.1))
  obtain_dep ⟨O,hO⟩ := ZF.separation_exists_d hE ({ code := closedₛ KP.ord0_m .newest } : UnarySchema 0)
    ⟨Fin.elim0,fun _ => D⟩ D
  have ord x : E.mem x O ↔ E.mem x D ∧ E.IsOrdinal x :=
    (hO x).trans (and_congr_right fun _ => readₛ KP.ord0_sat_l u ..)
  have ho : E.IsOrdinal O := (KP.ord0_iff_l u).mp
    ⟨fun x hx y hy => (ord y).mpr ⟨lo.transitive x ((ord x).mp hx).1 y hy,((ord x).mp hx).2.mem hy⟩,
      fun x hx => ((ord x).mp hx).2.transitive,fun x hx y hy =>
        (Structure.IsOrdinal.trichotomy hE.1 ((ord x).mp hx).2 ((ord y).mp hy).2
          (KP.difference_exists_d u) (KP.intersection_exists_d u x y)).imp_left (hE.1.eq_of_same_members _ _)⟩
  obtain_dep ⟨F',fn',read'⟩ := ZF.exists_inverseBijectionWithPairs hE J
    (show E.IsSetBijectionFromTo J F C₀ D from
      ⟨⟨fn0_function_l u lo.function,fun a b x ax bx =>
        lo.injective a (lo.function.bound_l ax).1 b (lo.function.bound_l bx).1 x
          (lo.function.bound_l ax).2 ax bx⟩,lo.onto⟩)
  have invertF x y : Rd_entry_d x y F' ↔ Rd_entry_d y x F := read' x y
  have gF := fn0_of_function_l u fn'.1.1
  have gj := fn0_of_function_l u map.1
  obtain ⟨I₀,comp₀⟩ := cp0_exists_l u gF gj
  obtain ⟨I₁,comp₁⟩ := cp0_exists_l u comp₀.1 iso.function
  have readTop {p x y} (px : Cr_rank_copy_d hZFC h e q j F p x) :
      Rd_entry_d x y I₁ ↔ Fe_collapse_d Z h.order h.generic e W q f ((k) p) y := by
    obtain_dep ⟨r,⟨s,rs,ps⟩,rx⟩ := px
    have xs := (comp₀.value_l gF gj ((invertF x r).mpr rx)).mpr rs
    refine (comp₁.value_l comp₀.1 iso.function xs).trans ⟨fun sy => ⟨s,ps,sy⟩,?_⟩
    rintro ⟨t,pt,ty⟩
    exact ((ps.equality_l Z h.order h.generic quot pt).mp rfl).symm ▸ ty
  have topOrd {p x y} (px : Cr_rank_copy_d hZFC h e q j F p x) (xy : Rd_entry_d x y I₁) :
      E.IsOrdinal x ↔ E.IsOrdinal y := by
    let N₁ := ft_structure_l Z h.order h.generic
    let φ : Formula 1 1 := Formula.isOrdinal .newest
    let σ : Env (N) 1 := ⟨fun _ => p,fun _ => p⟩
    let τ : Env N₁ 1 := ⟨fun _ => (k) p,fun _ => (k) p⟩
    refine (rel.ordinal_l hZFC h u tb lo.transitive px).symm.trans ?_
    exact ((Formula.satisfies_isOrdinal_iff σ .newest).symm.trans
      ((cr_project_elementary_l hZFC h φ (by simp -implicitDefEqProofs [φ]) σ τ (fun _ => rfl)).symm.trans
        (Formula.satisfies_isOrdinal_iff τ .newest))).trans
      (((readTop px).mp xy).ordinal_l hZFC h.omega fj.2.1 fj.2.2.1 fj.2.2.2.1 h.rank h.carrier h.order
        h.generic quot iso ib trans u)
  have topBound {x y} (hx : E.mem x O) (xy : Rd_entry_d x y I₁) : E.mem y (e m) := by
    obtain_dep ⟨p,px⟩ := (rel.right x).mp ((ord x).mp hx).1
    exact (height y).mp ⟨(comp₁.1.bound_l xy).2,(topOrd px xy).mp ((ord x).mp hx).2⟩
  let ψ : BinarySchema 1 := { code := closedₛ rd_entry0_m (.bound 1) .newest (.bound 2) }
  let ρ : Env E 1 := ⟨fun _ => I₁,fun _ => I₁⟩
  have entry x y : ψ.denote ρ x y ↔ Rd_entry_d x y I₁ := readₛ rd_entry0_sat_l hE.1 ..
  obtain_dep ⟨F₁,fn₁,read₁⟩ := ZF.exists_setFunctionFromTo_of_denote hE J ψ ρ
    (source := O) (target := e m)
    (fun x hx => (comp₁.1.2.1 x ((ord x).mp hx).1).imp fun y h => (entry x y).mpr h.2)
    (fun x _ y z xy xz => (fn0_function_l u comp₁.1).1.2 x y z ((entry x y).mp xy) ((entry x z).mp xz))
    (fun x y hx xy => topBound hx ((entry x y).mp xy))
  have sub := cr_ord_le_l hE ho hm (fn0_of_function_l u fn₁) (fun x y s t xy xs yt => by
    have hx := ((ord x).mp ((fn0_of_function_l u fn₁).bound_l xs).1).1
    have hy := ((ord y).mp ((fn0_of_function_l u fn₁).bound_l yt).1).1
    obtain_dep ⟨p,px⟩ := (rel.right x).mp hx
    obtain_dep ⟨r,ry⟩ := (rel.right y).mp hy
    have xs' := (entry x s).mp ((read₁ x s).mp xs).2
    have yt' := (entry y t).mp ((read₁ y t).mp yt).2
    exact ((readTop px).mp xs').member_l Z h.order h.generic quot iso ((readTop ry).mp yt') |>.mp
      ((cr_to_high_member_l Z h.order h.generic ω η p r).mpr ((rel.compare p r x y px ry).2.mpr xy)))
  suffices eq : O = e m by exact fun x => (ord x).symm.trans (eq ▸ Iff.rfl)
  rcases Structure.IsOrdinal.trichotomy hE.1 ho hm (KP.difference_exists_d u)
      (KP.intersection_exists_d u O (e m)) with eq | lt | gt
  · exact hE.1.eq_of_same_members _ _ eq
  · obtain_dep ⟨β,hβ,eq⟩ := (full m O).mp lt
    obtain_dep ⟨γ,hγ,hβγ⟩ := fj.2.2.1.isLimitOrdinal.2.2 β hβ
    have hg := (v_ordinal_l I h.rank).mem hγ
    obtain_dep ⟨T,fnT,readT⟩ := cr_rank_constant_map_l hZFC h hE e inj full fj.2.2.1.isLimitOrdinal quot ib rel
      (ZF.v_ordinal_mem_l I Z h.rank hγ) hg.transitive
    have ordT {x y} (xy : Rd_entry_d x y T) : E.mem y O := by
      obtain_dep ⟨z,p,hz,_,ip,py⟩ := (readT x y).mp xy
      let φ : Formula 1 1 := Formula.isOrdinal .newest
      let σ : Env M 1 := ⟨fun _ => z,fun _ => z⟩
      let τ : Env (N) 1 := ⟨fun _ => p,fun _ => p⟩
      have pOrd := (Formula.satisfies_isOrdinal_iff τ .newest).mp
        ((cr_ground_elementary_l hZFC h φ (by simp -implicitDefEqProofs [φ]) σ τ (fun _ => ip)).mp
          ((Formula.satisfies_isOrdinal_iff σ .newest).mpr (hg.mem hz)))
      exact (ord y).mpr ⟨(rel.right y).mpr ⟨p,py⟩,(rel.ordinal_l hZFC h u tb lo.transitive py).mp pOrd⟩
    have subT := cr_ord_le_l hE (hm.mem ((image_member_l e inj full).mpr hγ)) ho (fnT.retarget_l (fun _ _ => ordT))
      (fun x y s t xy xs yt => by
        obtain_dep ⟨v,p,_,ex,ip,ps⟩ := (readT x s).mp xs
        obtain_dep ⟨w,r,_,ew,ir,rt⟩ := (readT y t).mp yt
        exact (rel.compare p r s t ps rt).2.mp ((cr_image_member_l hZFC h ip ir).mpr
          ((image_member_l e inj full).mp (ex.symm ▸ ew.symm ▸ xy))))
    exact (KP.mem_irrefl_d u O (eq ▸ subT (e β) ((image_member_l e inj full).mpr hβγ))).elim
  · exact (KP.mem_irrefl_d u (e m) (sub _ gt)).elim

end YesMetaZFC.SetTheory.Stationary
