import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterSlots
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateParameterDecoder

/-! # 单点扩张的赋值重排及逐槽等价
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω e j d P i x y a b δ n z t h F u v w α J Q s : M.Domain}
variable {G K l : M.Domain}

variable (o : Extensional M) in
set_predicate Rp_word_d / rp_word_m (α l s i x b J e d t) in M using o :=
  ⟪fn0_sat_l(d,α,t) ∧ ∀ j ∈ b, ∀ h ∈ e, rd_entry0_sat_l(j,h,J) →
    (h ∈ d ↔ Rp_live_d(l,i,j)) ∧
    (Formula.satisfies_extensionalEq_iff_eq(j,i) → rd_entry0_sat_l(h,x,t)) ∧
    (¬ Formula.satisfies_extensionalEq_iff_eq(j,i) → ∀ y ∈ α, rd_entry0_sat_l(j,y,s) → rd_entry0_sat_l(h,y,t))⟫

theoremₛ rp_word_delta_l {n} (α l s i x b J e d t : Term n) :
    (rp_word_m α l s i x b J e d t).IsDelta0 :=
  .conj (fn0_delta_l ..) <| .forallMem _ <| .forallMem _ <| .imp (rd_entry0_delta_l ..) <|
    .conj (.iff (.mem ..) (.disj (.mem ..) (.atom ..))) <|
    .conj (.imp (.atom ..) (rd_entry0_delta_l ..))
      (.imp (.neg (.atom ..)) (.forallMem _ (.imp (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

theoremₛ rp_word_l (fn : M.IsSetFunctionFromTo I s l α) (xa : M.mem x α)
    (slots : Sbc_slots_d b e J) (cut : ∀ j h, Rd_entry_d j h J → (M.mem h d ↔ Rp_live_d l i j)) :
    ∃ t, Rp_word_d α l s i x b J e d t := by
  have inj := (co_inj0_iff_l k).mp slots.2.1
  obtainₛ (point) t,tf,read := ⟪h ∈ d ↦ y ∈ α |
    (∃ j ∈ b, ¬ (j = i) ∧ rd_entry0_sat_l(j,h,J) ∧ rd_entry0_sat_l(j,y,s)) ∨
    (¬ (∃ j ∈ b, ¬ (j = i) ∧ j ∈ l ∧ rd_entry0_sat_l(j,h,J)) ∧ y = x)⟫ using I
  case value =>
    intro h hd
    by_cases hit : ∃ j, M.mem j b ∧ j ≠ i ∧ M.mem j l ∧ Rd_entry_d j h J
    · haveₛ⟨j,jb,ne,jl,jh⟩ := id hit
      haveₛ⟨y,ya,jy⟩ := fn.2.2 _ jl
      refine ⟨y,ya,.inl ⟨j,jb,ne,jh,jy⟩,?_⟩
      rintro z (⟨j',_,_,jh',jz⟩ | no)
      · obtain rfl := inj.2 _ _ _ jh jh'
        exact fn.1.2 _ _ _ jy jz
      exact (no.1 hit).elim
    refine ⟨x,xa,.inr ⟨hit,rfl⟩,?_⟩
    rintro z (⟨j,jb,ne,jh,jz⟩ | h)
    · exact (hit ⟨j,jb,ne,fn.input_mem_of_pairMember jz,jh⟩).elim
    exact h.2.symm
  refine ⟨t,fn0_of_function_l k tf,fun j jb h _ jh => ⟨cut _ _ jh,?_,?_⟩⟩
  · rintro rfl
    refine (read h x).mpr ⟨(cut _ _ jh).mpr (.inr rfl),.inr ⟨?_,rfl⟩⟩
    rintro ⟨_,_,ne,_,edge⟩
    exact ne (inj.2 _ _ _ edge jh)
  intro ne y _ jy
  exact (read h y).mpr ⟨(cut _ _ jh).mpr (.inl (fn.input_mem_of_pairMember jy)),.inl ⟨j,jb,ne,jh,jy⟩⟩

/-- 一次参数代换只需两条局部性质。原序数实参不动，
旧默认值 v 按给定的附加序数 δ 唯一解码为 u。 -/
structure Rp_shift_d (Δ : M.Domain → M.Domain → M.Domain → Prop) (α δ u v : M.Domain) : Prop where
  low : ∀ z, M.mem z α → ∀ x, Δ x z δ ↔ x = z
  param : ∀ x, Δ x v δ ↔ x = u

omit Z in
theoremₛ Rp_lift_d.shift_l {o : Bool} (k : M.Models KP) (ord : M.IsOrdinal α)
    (step : Rp_lift_d o u v δ) : Rp_shift_d (Rp_decode_d o) α δ u v :=
  ⟨fun _ h _ => rp_decode_ord_l k (ord.mem h),fun _ => step.decode_l k⟩

/-- 第 e 槽置入新参数 δ，原更新值 x 已经放在了独立高槽中。 -/
theoremₛ Rp_word_d.match_l (hw : M.IsOmega ω) (ew : M.mem e ω)
    (fn : M.IsSetFunctionFromTo I s l α) (xa : M.mem x α)
    (slots : Sbc_slots_d b e J) (word : Rp_word_d α l s i x b J e d t)
    {Δ : M.Domain → M.Domain → M.Domain → Prop} (step : Rp_shift_d Δ α δ u v)
    (fill : Senv_fill_d I ω u l s F) (up : Senv_update_d I F i x G)
    (fg : M.IsSetFunction I G) (fill' : Senv_fill_d I ω v d t P) (up' : Senv_update_d I P e δ Q) :
    Sbc_match_d Δ b J e G Q := by
  intro j h y w jb jh hy ew'
  have he := (slots.fresh_l jh).2.1
  have ne : h ≠ e := fun eq => KP.mem_irrefl_d k _ (eq ▸ he)
  have hp := (((up'.2 _ _).mp hy).resolve_left fun h => ne h.1).2
  obtain rfl := (((up'.2 _ _).mp ew').resolve_right fun h => h.1 rfl).2
  haveₛ⟨hd,same,other⟩ := word.2 _ jb _ he jh
  have jw := (hw.isOrdinal k).transitive _ ew _ (slots.1 _ jb)
  have eq {z} (hz : Rd_entry_d j z G) :
      ∀ a, Rd_entry_d j a G ↔ a = z :=
    fun a => ⟨fun h => fg.2 _ _ _ h hz,fun e => e.symm ▸ hz⟩
  intro a
  by_cases ji : j = i
  · have hit := (same ji)
    have ey := ((((fill'.2 _ _).mp hp).2).resolve_right fun h => h.1 (hd.mpr (.inr ji))).2
    obtain rfl := (fn0_function_l k word.1).1.2 _ _ _ hit ey
    exact (eq ((up.2 _ _).mpr (.inl ⟨ji,rfl⟩)) a).trans (step.low _ xa a).symm
  by_cases jl : M.mem j l
  · haveₛ⟨z,za,jz⟩ := fn.2.2 _ jl
    have ey := ((((fill'.2 _ _).mp hp).2).resolve_right fun h => h.1 (hd.mpr (.inl jl))).2
    obtain rfl := (fn0_function_l k word.1).1.2 _ _ _ (other ji z za jz) ey
    have jz' := (fill.2 j z).mpr ⟨jw,.inl ⟨jl,jz⟩⟩
    exact (eq ((up.2 _ _).mpr (.inr ⟨ji,jz'⟩)) a).trans (step.low _ za a).symm
  have out : ¬ M.mem h d := fun h => ji ((hd.mp h).resolve_left jl)
  have yv := ((((fill'.2 _ _).mp hp).2).resolve_left fun h => out h.1).2
  have ju := (fill.2 j u).mpr ⟨jw,.inr ⟨jl,rfl⟩⟩
  subst y
  exact (eq ((up.2 _ _).mpr (.inr ⟨ji,ju⟩)) a).trans (step.param a).symm

end YesMetaZFC.SetTheory.InnerModel
