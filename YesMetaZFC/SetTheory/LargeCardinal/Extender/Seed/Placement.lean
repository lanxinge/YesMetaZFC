import YesMetaZFC.SetTheory.LargeCardinal.Extender.Seed.Family

/-! # 可数支撑并上的递增赋值
-/

namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}
variable {ω Y e j d g P i x y a n z t h H q p u v B J U : M.Domain}
variable {G τ ℓ : M.Domain}

variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
include CM

/-- 把任一可数的支撑并按原顺序放入 H。并集以外用一个固定值填满，
不要求整个 ℓ 都能严格递增地嵌入 d。 -/
theoremₛ eo_placement_l (ol : M.IsOrdinal ℓ)
    (sub : M.MemberSubset B ℓ) (size : M.CardinalLessOrEqual I B ω)
    (hd : M.MemberSubset H d) (card : M.IsCardinal I τ) (wt : M.mem ω τ)
    (fn : M.IsSetFunctionFromTo I g τ H) (inc : M.IsIncreasingOrdinalSequence I g τ) :
    ∃ e, Fn0_d ℓ d e ∧ ∀ a, (∀ i x, Rd_entry_d i x a → M.mem x B) → Eo_on_d d ℓ H a e := by
  haveₛ⟨p,fp,place⟩ := bl_place_exists_l CM card.1 wt card ol sub size fn inc
  haveₛ⟨z,zh,_⟩ := fn.2.2 _ wt
  obtainₛ e,fe,read := ⟪i ∈ ℓ ↦ x ∈ d | rd_entry0_sat_l(i,x,p) ∨ (i ∉ B ∧ x = z)⟫ using I
  case total =>
    intro i _
    by_cases ib : M.mem i B
    · haveₛ⟨x,_,ix⟩ := fp.2.2 i ib
      exact ⟨x,.inl ix⟩
    exact ⟨z,.inr ⟨ib,rfl⟩⟩
  case unique =>
    rintro i _ x y (ix | ⟨ib,rfl⟩) (iy | ⟨no,rfl⟩)
    · exact fp.1.2 i x y ix iy
    · exact (no (fp.input_mem_of_pairMember ix)).elim
    · exact (ib (fp.input_mem_of_pairMember iy)).elim
    · rfl
  case bound =>
    rintro i x _ (ix | ⟨_,rfl⟩)
    · exact hd _ (fp.output_mem_of_pairMember ix)
    exact hd _ zh
  have old i x (ib : M.mem i B) (ix : Rd_entry_d i x e) : Rd_entry_d i x p :=
    ((read _ _).mp ix).2.resolve_right (fun h => h.1 ib)
  have total := fn0_of_function_l k fe
  refine ⟨e,total,fun a cover => ⟨total,?_⟩⟩
  intro i x u ix xu
  have xu' := old _ _ (cover _ _ ix) xu
  exact ⟨fp.output_mem_of_pairMember xu',fun j y v jy yv xy =>
    place.2 x y u v xy xu' (old _ _ (cover _ _ jy) yv)⟩

/-- 一列恒为 H 的正集已经给出足够长的递增列。 -/
theoremₛ Nm_sample_d.on_l (hw : M.IsOmega ω) (ol : M.IsOrdinal ℓ)
    (sample : Nm_sample_d I ω d U) (nw : M.mem n ω) (fa : Fn0_d n ℓ a)
    (hu : M.mem H U) : ∃ e, Eo_on_d d ℓ H a e := by
  obtainₛ G,fg,vals := ⟪ω ↦ H⟫ using I
  have family := fn0_of_function_l k fg
  haveₛ⟨J,τ,g,jd,card,wt,fn,inc,meet⟩ := sample _ family
  haveₛ⟨z,_,zw⟩ := hw.1.1
  have jh := meet z H ((vals z H).mpr ⟨zw,rfl⟩)
  haveₛ⟨B,ran,⟨m,mw,q,bq⟩,sub⟩ := eg_range_l Z hw nw fa
  have size : M.CardinalLessOrEqual I B ω := ⟨q,bq.1.mono_target_l I (hw.transitive k _ mw),bq.2⟩
  haveₛ⟨e,_,on⟩ := eo_placement_l CM ol sub size jd card wt fn inc
  exact ⟨e,(on a (fun i x ix => (ran x).mpr ⟨i,ix⟩)).mono_l jh⟩

end YesMetaZFC.SetTheory.LargeCardinal
