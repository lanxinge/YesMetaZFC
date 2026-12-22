import YesMetaZFC.Model.SetTheory.LevyReflection.PredicateHull

/-! # 两个带谓词的传递结构的同时可数化

把共同部分作为集合参数放入壳。两张初等限制在它的整个原像上逐点相同，
额外参数仍由同一张逆坍塌图捕获。
-/

namespace YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} {ω μ χ θ P L C T X Y A B j N V f c R d S J U H e g t x y : M.Domain}
variable {Φ : List Lr_formula}
variable (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {B' U' E D Q ζ δ R' : M.Domain}

structure Lr_pair_d (l : M.Models KP) (ω μ X P Y Q E ζ j U D V B T δ f g : M.Domain) : Prop where
  first : Rd_entry_d U X j
  second : Rd_entry_d V Y j
  left_predicate : Rd_entry_d D P j
  right_predicate : Rd_entry_d B Q j
  segment : Rd_entry_d T E j
  point : Rd_entry_d δ ζ j
  left_trans : M.TransitiveSet U
  right_trans : M.TransitiveSet V
  left_size : M.CardinalLessOrEqual (kp_pair_l l) U μ
  right_size : M.CardinalLessOrEqual (kp_pair_l l) V μ
  left_restriction : M.IsRestrictionOf (kp_pair_l l) f j U
  right_restriction : M.IsRestrictionOf (kp_pair_l l) g j V
  left : Spred_emb_d (kp_pair_l l) ω U D X P f
  right : Spred_emb_d (kp_pair_l l) ω V B Y Q g
  index : M.mem δ T
  marked : Rd_entry_d δ ζ f
  common : ∀ x, M.mem x T → ∃ y, M.mem y E ∧ Rd_entry_d x y f ∧ Rd_entry_d x y g

theoremₛ ZFC.lr_pair_l (hw : M.IsOmega ω) (inf : M.IsInfiniteCardinal I ω μ)
    (size : M.CardinalLessOrEqual I A μ) (Φ : List Lr_formula)
    (tx : M.TransitiveSet X) (px : M.MemberSubset P X) (ty : M.TransitiveSet Y) (qy : M.MemberSubset Q Y)
    (ex : M.MemberSubset E X) (ey : M.MemberSubset E Y) (ze : M.mem ζ E) :
    ∃ N j U D V B T δ f g, Lr_map_d k ω N j Φ ∧ M.CardinalLessOrEqual I N μ ∧
      (∀ y, M.mem y A → ∃ x, Rd_entry_d x y j) ∧ Lr_sections_d k ω j ∧
      Lr_pair_d k ω μ X P Y Q E ζ j U D V B T δ f g := by
  let L₀ := [X,P,Y,Q,E,ζ]
  obtain_dep ⟨N,j,m,small,_,hit,sec⟩ := ZFC.lr_predicates_l CM hw inf size L₀ Φ
  obtain_dep ⟨U,ux⟩ := hit X (.inr (by simp [L₀]))
  obtain_dep ⟨D,dp⟩ := hit P (.inr (by simp [L₀]))
  obtain_dep ⟨V,vy⟩ := hit Y (.inr (by simp [L₀]))
  obtain_dep ⟨B,bq⟩ := hit Q (.inr (by simp [L₀]))
  obtain_dep ⟨T,te⟩ := hit E (.inr (by simp [L₀]))
  obtain_dep ⟨δ,dz⟩ := hit ζ (.inr (by simp [L₀]))
  obtain_dep ⟨f,fr,fe⟩ := sec ux dp ⟨ζ,ex _ ze⟩ px
  obtain_dep ⟨g,gr,ge⟩ := sec vy bq ⟨ζ,ey _ ze⟩ qy
  have delta {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed) := m.delta_l Z hw φ hc hd
  have bounded {Z₀ W₀} (zw : Rd_entry_d Z₀ W₀ j) : M.CardinalLessOrEqual I Z₀ μ := by
    obtain_dep ⟨_,inj⟩ := small
    obtainₛ r,sub := ⟪Z₀ ↪ N⟫ using I via (m.trans _ (m.src_l zw))
    exact ZF.exists_compositionInjection Z I sub inj
  refine ⟨N,j,U,D,V,B,T,δ,f,g,m,small,fun y h => hit y (.inl h),sec,ux,vy,dp,bq,te,dz,?_,?_,
    bounded ux,bounded vy,fr,gr,fe,ge,(m.mem_l Z hw dz te).mpr ze,
    (fr.2 _ _).mpr ⟨(m.mem_l Z hw dz ux).mpr (ex _ ze),dz⟩,?_⟩
  · transferₛ from tx via delta using [ux] reading Formula.satisfies_isTransitive_iff
  · transferₛ from ty via delta using [vy] reading Formula.satisfies_isTransitive_iff
  · intro x xt
    obtain_dep ⟨y,xy⟩ := m.value_l (m.trans _ (m.src_l te) _ xt)
    have ye := (m.mem_l Z hw xy te).mp xt
    exact ⟨y,ye,(fr.2 x y).mpr ⟨(m.mem_l Z hw xy ux).mpr (ex _ ye),xy⟩,
      (gr.2 x y).mpr ⟨(m.mem_l Z hw xy vy).mpr (ey _ ye),xy⟩⟩

end YesMetaZFC.SetTheory
