import YesMetaZFC.SetTheory.Pmax.Condition.ParameterOrder

/-! # 规范几乎不交族的单步选择与传递末行比较 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Relative Model.Forcing.Internal
universe u
variable {M : Structure.{u}}

set_predicate Co_ad_next0_d / co_ad_next0_m (ω F r) in M :=
  ⟪r ⊆ ω ∧ (∀ n ∈ ω, ∃ m ∈ r, n ∈ m) ∧
    ∀ y ∈ F, ∃ n ∈ ω, ∀ m ∈ r, m ∈ y → m ∈ n⟫

theorem co_ad_next0_delta_l {n} (ω F r : Term n) : (co_ad_next0_m ω F r).IsDelta0 :=
  .conj (.atom ..) (.conj (.forallMem _ (.existsMem _ (.mem ..)))
    (.forallMem _ (.existsMem _ (.forallMem _ (.imp (.mem ..) (.mem ..))))))

def co_ad_next_s : Delta0UnarySchema 2 := {
  code := closedₛ co_ad_next0_m (.bound 2) (.bound 1) .newest
  delta0 := deltaₛ co_ad_next0_delta_l .. }

def co_ad_env_l (ω F : M.Domain) : Env M 2 := ⟨Fin.cases F (fun _ => ω),fun _ => ω⟩

theorem co_ad_next_sat_l (ω F r : M.Domain) :
    co_ad_next_s.toUnarySchema.denote (co_ad_env_l ω F) r ↔ Co_ad_next0_d ω F r := by
  simp only [co_ad_next_s, schema_read]
  exact co_ad_next0_sat_l ..

/-- 取原相对构造类中与共同前缀几乎不交的最小实数。候选的性质是同一个有界公式。 -/
theorem co_ad_pick_l (K : M.Models KPi) (wf : WellFounded M.mem) (sep : Sep_schema_d M)
    {ω κ a x S F : M.Domain} (ord : M.IsOrdinal κ) (aκ : M.MemberSubset a κ) (xκ : M.MemberSubset x κ)
    (seed : Co_parameter_seed0_d κ a x S) (candidate : ∃ r, La_d S r ∧ Co_ad_next0_d ω F r) :
    ∃ R s r, Co_seed_order0_d κ a x S R ∧ KPair_d M s S R ∧
      Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l ω F) S s r := by
  let kp := (KPi.models_iff_l.mp K).1
  obtain ⟨R,order,wo⟩ := co_seed_order_l kp ord seed
  obtain ⟨s,tag⟩ := (kp_pair_l kp).total S R
  obtain ⟨r,least⟩ := ja_order_least_l K wf sep tag (co_parameter_seed_transitive_l ord aκ xκ seed) wo order.1
    co_ad_next_s.toUnarySchema (co_ad_env_l ω F) (candidate.imp fun r h => ⟨h.1,(co_ad_next_sat_l ω F r).mpr h.2⟩)
  exact ⟨R,s,r,order,tag,least⟩

section Image
variable {N : Structure.{u}} (k : M.Models KP) (l : N.Models KP)
    (e : M.Domain → N.Domain) (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ b, M.mem b a ∧ e b = y)
include ei ef k l

theorem co_ad_pick_image_l {ω κ a x S F R s r : M.Domain}
    (seed : Co_parameter_seed0_d κ a x S) (order : Co_seed_order0_d κ a x S R)
    (pair : KPair_d M s S R) (least : Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l ω F) S s r) :
    Co_parameter_seed0_d (e κ) (e a) (e x) (e S) ∧ Co_seed_order0_d (e κ) (e a) (e x) (e S) (e R) ∧
      KPair_d N (e s) (e S) (e R) ∧
      Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l (e ω) (e F)) (e S) (e s) (e r) := by
  obtain ⟨seed₀,ord₀⟩ := co_seed_order_image_l e ei ef k.1 l.1 seed order
  have env : image_env_l e (co_ad_env_l ω F) = co_ad_env_l (e ω) (e F) :=
    Env.mk.injEq .. |>.mpr ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
  exact ⟨seed₀,ord₀,image_kpair_l e ef pair,env ▸ ja_order_least_image_l k l e ei ef co_ad_next_s least⟩

end Image

/-- 两份实际末行对共同参数和共同前缀值域作一步选择。其原实数在共同背景中相等。 -/
theorem co_ad_pick_agree_l {L N : Structure.{u}} (K : M.Models KPi) (wf : WellFounded M.mem)
    (k : L.Models KP) (l : N.Models KP) (e : L.Domain → M.Domain) (f : N.Domain → M.Domain)
    (ei : Function.Injective e) (fi : Function.Injective f)
    (ef : ∀ a y, M.mem y (e a) ↔ ∃ b, L.mem b a ∧ e b = y)
    (ff : ∀ a y, M.mem y (f a) ↔ ∃ b, N.mem b a ∧ f b = y)
    {ω κ a x S F R s r : L.Domain} {w η b y T H V t q : N.Domain}
    (same : e ω = f w ∧ e κ = f η ∧ e a = f b ∧ e x = f y ∧ e F = f H)
    (ord : M.IsOrdinal (e κ)) (aκ : M.MemberSubset (e a) (e κ)) (xκ : M.MemberSubset (e x) (e κ))
    (seed : Co_parameter_seed0_d κ a x S) (order : Co_seed_order0_d κ a x S R)
    (tag : KPair_d L s S R) (least : Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l ω F) S s r)
    (seed' : Co_parameter_seed0_d η b y T) (order' : Co_seed_order0_d η b y T V)
    (tag' : KPair_d N t T V) (least' : Ja_order_least_d co_ad_next_s.toUnarySchema (co_ad_env_l w H) T t q) : e r = f q := by
  let kp := (KPi.models_iff_l.mp K).1
  obtain ⟨h₀,o₀,p₀,r₀⟩ := co_ad_pick_image_l k kp e ei ef seed order tag least
  obtain ⟨h₁,o₁,p₁,r₁⟩ := co_ad_pick_image_l l kp f fi ff seed' order' tag' least'
  obtain ⟨sw,sk,sa,sx,sF⟩ := same
  rw [←sk,←sa,←sx] at h₁ o₁
  have se := co_parameter_seed_unique_l kp.1 h₀ h₁
  rw [←se] at o₁ p₁ r₁
  have oe := co_seed_order_unique_l kp.1 o₀ o₁
  rw [←oe] at p₁
  have pe := (kp_pair_l kp).unique p₀ p₁
  rw [←pe,←sw,←sF] at r₁
  obtain ⟨G,o,w⟩ := co_seed_order_l kp ord h₀
  have eq := co_seed_order_unique_l kp.1 o o₀
  exact ja_order_least_unique_l K wf p₀ (co_parameter_seed_transitive_l ord aκ xκ h₀) (eq ▸ w) o₀.1 r₀ r₁

end YesMetaZFC.SetTheory.Pmax
