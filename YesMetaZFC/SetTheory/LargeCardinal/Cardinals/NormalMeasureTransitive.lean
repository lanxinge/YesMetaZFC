import YesMetaZFC.SetTheory.LargeCardinal.Cardinals.NormalMeasure
import YesMetaZFC.Model.SetTheory.Reflection.TransitiveSequence
import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace

/-! # 传递载体内的正规测度 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

/-- 若载体包含临界点的全部子集，原正规测度的每项性质都可在该载体中读取。 -/
theorem nm_measure_transitive_l (hE : Extensional M) {B κ U : M.Domain}
    (tr : M.TransitiveSet B) (hκ : M.mem κ B) (hU : M.mem U B)
    (subsets : ∀ x, M.MemberSubset x κ → M.mem x B) (h : Nm_measure_d κ U) :
    Nm_measure_d (M := rt_model_l B ⟨⟨κ,hκ⟩⟩) ⟨κ,hκ⟩ ⟨U,hU⟩ := by
  let nb : Nonempty {x // M.mem x B} := ⟨⟨κ,hκ⟩⟩
  let N := rt_model_l B nb
  let k : N.Domain := ⟨κ,hκ⟩
  let u : N.Domain := ⟨U,hU⟩
  have sub (a b : N.Domain) : N.MemberSubset a b ↔ M.MemberSubset a.val b.val :=
    ⟨fun p x hx => p ⟨x,tr a.val a.property x hx⟩ hx,fun p x hx => p x.val hx⟩
  have filter : FilterZF.IsFilter_d (ℳ := N) k u := by
    refine ⟨fun a ha => (sub a k).mpr (h.ultra.1.1 a.val ha),h.ultra.1.2.1,
      fun a b ha ab bk => h.ultra.1.2.2.1 a.val b.val ha ((sub a b).mp ab) ((sub b k).mp bk),?_⟩
    intro a b ha hb
    obtain_dep ⟨s,hs,sa,sb⟩ := h.ultra.1.2.2.2 a.val b.val ha hb
    let t : N.Domain := ⟨s,tr U hU s hs⟩
    exact ⟨t,hs,(sub t a).mpr sa,(sub t b).mpr sb⟩
  have proper : FilterZF.Proper_d (ℳ := N) u := fun a ha => by
    obtain_dep ⟨x,hx⟩ := h.ultra.2.1 a.val ha
    exact ⟨⟨x,tr a.val a.property x hx⟩,hx⟩
  refine ⟨⟨filter,proper,?_⟩,?_,?_,?_⟩
  · intro G filt prop ext a ha
    have upper : FilterZF.IsFilter_d (ℳ := M) κ G.val := by
      refine ⟨fun x hx => (sub ⟨x,tr G.val G.property x hx⟩ k).mp
        (filt.1 ⟨x,tr G.val G.property x hx⟩ hx),filt.2.1,?_,?_⟩
      · intro x y hx xy yk
        let x' : N.Domain := ⟨x,tr G.val G.property x hx⟩
        let y' : N.Domain := ⟨y,subsets y yk⟩
        exact filt.2.2.1 x' y' hx ((sub x' y').mpr xy) ((sub y' k).mpr yk)
      · intro x y hx hy
        let x' : N.Domain := ⟨x,tr G.val G.property x hx⟩
        let y' : N.Domain := ⟨y,tr G.val G.property y hy⟩
        obtain_dep ⟨s,hs,sx,sy⟩ := filt.2.2.2 x' y' hx hy
        exact ⟨s.val,hs,(sub s x').mp sx,(sub s y').mp sy⟩
    have proper' : FilterZF.Proper_d (ℳ := M) G.val := fun x hx => by
      obtain_dep ⟨y,hy⟩ := prop ⟨x,tr G.val G.property x hx⟩ hx
      exact ⟨y.val,hy⟩
    exact h.ultra.2.2 G.val upper proper' ((sub u G).mp ext) a.val ha
  · intro a s sg hs
    apply h.nonprincipal a.val s.val _ hs
    intro x
    constructor
    · intro hx
      let x' : N.Domain := ⟨x,tr s.val s.property x hx⟩
      exact congrArg Subtype.val ((sg x').mp hx)
    · intro e
      exact e.symm ▸ (sg a).mpr rfl
  · intro ν hν F fn
    obtain_dep ⟨r,hr,eq⟩ := h.complete ν.val hν F.val ((rt_fn_l tr nb hE ν u F).mp fn)
    refine ⟨⟨r,tr U hU r hr⟩,hr,fun x => (eq x.val).trans (and_congr_right fun _ => ?_)⟩
    exact ⟨fun p i hi a ha edge => p i.val hi a.val ha ((rt_entry_l tr nb hE i a F).mp edge),
      fun p i hi a ha edge =>
        p ⟨i,tr ν.val ν.property i hi⟩ hi ⟨a,tr U hU a ha⟩ ha
          ((rt_entry_l tr nb hE ⟨i,tr ν.val ν.property i hi⟩ ⟨a,tr U hU a ha⟩ F).mpr edge)⟩
  · intro A f hA fn reg
    have ff := (rt_fn_l tr nb hE k k f).mp fn
    obtain_dep ⟨b,S,hb,hS,fiber⟩ := h.normal A.val f.val hA ff (fun x y hx xy => by
      let x' : N.Domain := ⟨x,tr A.val A.property x hx⟩
      let y' : N.Domain := ⟨y,tr κ hκ y (ff.bound_l xy).2⟩
      exact reg x' y' hx ((rt_entry_l tr nb hE x' y' f).mpr xy))
    let b' : N.Domain := ⟨b,tr κ hκ b hb⟩
    exact ⟨b',⟨S,tr U hU S hS⟩,hb,hS,fun x =>
      (fiber x.val).trans (and_congr_right fun _ => (rt_entry_l tr nb hE x b' f).symm)⟩

/-- 搬运同一个模型内的正规测度及其临界点。 -/
theorem nm_measure_map_l (hZF : M.Models ZF) {ω c d X R Y S π : M.Domain}
    (hw : M.IsOmega ω) (xt : M.TransitiveSet X) (yt : M.TransitiveSet Y)
    (mx : Smem_d (kp_pair_l (ZF.modelsKP hZF)) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP hZF)) d Y S) (j : Smap_d (kp_pair_l (ZF.modelsKP hZF)) ω c d X Y π)
    {k u : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) mx.1.2.1).Domain}
    {k' u' : (smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := S) my.1.2.1).Domain}
    (kk : Rd_entry_d k.val k'.val π) (uu : Rd_entry_d u.val u'.val π) :
    Nm_measure_d k u ↔ Nm_measure_d k' u' := by
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := R) mx.1.2.1
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP hZF)) (R := S) my.1.2.1
  let ρ : Env N 2 := ⟨Fin.cases u (fun _ => k),fun _ => k⟩
  let η : Env L 2 := ⟨Fin.cases u' (fun _ => k'),fun _ => k'⟩
  let φ : Formula 1 2 := nm_measure_m (.bound 1) .newest
  exact (nm_measure_sat_l (smem_ext_l (kp_pair_l (ZF.modelsKP hZF)) mx.1 mx.2 xt hZF.1) ρ _ _).symm.trans
    ((smap_source_l (kp_pair_l (ZF.modelsKP hZF)) hZF hw mx.1 my.1 j φ (nm_measure_m_freeClosed _ _ rfl rfl) ρ η
      (Fin.cases uu (fun _ => kk))).trans (nm_measure_sat_l (smem_ext_l (kp_pair_l (ZF.modelsKP hZF)) my.1 my.2 yt hZF.1) η _ _))

section Base
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- 传递模型中的正规测度给出其实际代表族使用的滤基。 -/
theorem nm_base_trans_l {Y y K : M.Domain} (ty : M.TransitiveSet Y) (dst : Smem_d I y Y K)
    {k u : (smdl_structure_l I (R := K) dst.1.2.1).Domain}
    (measure : Nm_measure_d k u) : FilterZF.Base_d k.val u.val := by
  have base := measure.ultra.1.base_l
  have mem := smem_member_l I dst.1 dst.2
  have sub (a b : (smdl_structure_l I (R := K) dst.1.2.1).Domain) (s : (smdl_structure_l I (R := K) dst.1.2.1).MemberSubset a b) :
      M.MemberSubset a.val b.val := fun x hx => by
        let w : (smdl_structure_l I (R := K) dst.1.2.1).Domain := ⟨x,ty a.val a.property x hx⟩
        exact (mem w b).mp (s w ((mem w a).mpr hx))
  refine ⟨fun A hA => ?_,(mem k u).mp base.top,fun A B hA hB => ?_⟩
  · let a : (smdl_structure_l I (R := K) dst.1.2.1).Domain := ⟨A,ty u.val u.property A hA⟩
    exact sub a k (base.bounds a ((mem a u).mpr hA))
  · let a : (smdl_structure_l I (R := K) dst.1.2.1).Domain := ⟨A,ty u.val u.property A hA⟩
    let b : (smdl_structure_l I (R := K) dst.1.2.1).Domain := ⟨B,ty u.val u.property B hB⟩
    obtain_dep ⟨D,hD,da,db⟩ := base.meet a b ((mem a u).mpr hA) ((mem b u).mpr hB)
    exact ⟨D.val,(mem D u).mp hD,sub D a da,sub D b db⟩

end Base

end YesMetaZFC.SetTheory.LargeCardinal
