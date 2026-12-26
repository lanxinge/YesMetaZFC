import YesMetaZFC.SetTheory.InnerModel.Relative.DualQuery
open scoped YesMetaZFC.Tactic.Slim

/-! # 实数集见证的序数最小化

给定一个固定公式 θ，候选实数集 X 的见证是传递的 R，其中 θ(A,B,X) 成立。
固定呈示实参 a，按 (t,γ,q) 的字典序选择。t 同时界住 γ、q，
并要求 X 和 R 属于第 t 层。由此，所有较早的核验只需一份到 t 的层图。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive Internal
universe u
variable {M : Structure.{u}}

variable (θ : Formula 1 3) (hc : θ.FreeClosed) in
set_predicate Bg_witness_d / bg_witness_m (A B X R) in M using θ, hc :=
  ⟪X ⊆ B ∧ Formula.satisfies_isTransitive_iff(R) ∧ st_sat_l(R, rowₛ[A,B,X])⟫

theoremₛ bg_witness_delta_l {d} (θ : Formula 1 3) (A B X R : Term d) :
    (bg_witness_m θ A B X R).IsDelta0 :=
  .conj (.atom ..) (.conj (Formula.isTransitive_delta0 _) (st_formula_delta_l ..))

variable (θ : Formula 1 3) (hc : θ.FreeClosed) in
set_predicate Bg_test_d / bg_test_m (A B S a q U Y) in M using θ, hc, lr_payoff_m, lr_payoff_closed_l :=
  ⟪∃ X ∈ U, ∃ R ∈ U, Bg_witness_d(A, B, X, R) ∧ Jp_value_d (S, B, a, q, Y, X)⟫

theoremₛ bg_test_delta_l {d} (θ : Formula 1 3) (A B S a q U Y : Term d) :
    (bg_test_m θ A B S a q U Y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (bg_witness_delta_l ..) (jp_value_delta_l ..)))

variable (θ : Formula 1 3) (hc : θ.FreeClosed) in
set_predicate Bg_seek_d / bg_seek_m (A B S a t γ q) in M using θ, hc :=
  ⟪∃ U Y, ja_value_sat_l(S, t, U) ∧ ja_value_sat_l(S, γ, Y) ∧ Bg_test_d(A,B,S,a,q,U,Y)⟫

variable (θ : Formula 1 3) (hc : θ.FreeClosed) in
set_predicate Bg_pool_d / bg_pool_m (A B S a t) in M using θ, hc :=
  ⟪∃ γ ∈ t, ∃ q ∈ t, Bg_seek_d(A,B,S,a,t,γ,q)⟫

/-- 最小性由初段上的三个全称断言表示。 -/
structure Bg_least_d (θ : Formula 1 3) (A B S a t γ q : M.Domain) : Prop where
  ordinal : M.IsOrdinal t
  layer : M.mem γ t
  index : M.mem q t
  hit : Bg_seek_d θ A B S a t γ q
  height_min : ∀ b, M.mem b t → ¬ Bg_pool_d θ A B S a b
  layer_min : ∀ δ, M.mem δ γ → ∀ r, M.mem r t → ¬ Bg_seek_d θ A B S a t δ r
  index_min : ∀ r, M.mem r q → ¬ Bg_seek_d θ A B S a t γ r

variable (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)
include hZF

theoremₛ bg_min_l {θ : Formula 1 3} (hc : θ.FreeClosed) {A B S a t} (ord : M.IsOrdinal t)
    (pool : Bg_pool_d θ A B S a t) : ∃ b γ q, Bg_least_d θ A B S a b γ q := by
  let ρ : Env M 4 := envₛ[A,B,S,a]
  let test : UnarySchema 4 := {
    code := closedₛ[bg_pool_m_freeClosed θ _ _ _ _ _ hc rfl rfl rfl rfl rfl]
      bg_pool_m θ (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest }
  have sat b : test.denote ρ b ↔ Bg_pool_d θ A B S a b := readₛ bg_pool_sat_l θ hc ..
  obtain ⟨b,ob,ok,first⟩ := ZF.ordinal_min_l hZF test ρ ord ((sat t).mpr pool)
  obtain ⟨γ,hγ,q,hq,seek⟩ := (sat b).mp ok
  obtainₛ C, cs := ⟪δ ∈ b | ∃ r ∈ b, Bg_seek_d[θ] (A,B,S,a,b,δ,r)⟫
  obtain ⟨δ,hδ,second⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) ⟨γ,(cs γ).mpr ⟨hγ,q,hq,seek⟩⟩
  obtain ⟨δb,r,hr,seek'⟩ := (cs δ).mp hδ
  obtainₛ D, ds := ⟪k ∈ b | Bg_seek_d[θ] (A,B,S,a,b,δ,k)⟫
  obtain ⟨k,hk,third⟩ := KP.mem_minimal_exists_d (ZF.modelsKP hZF) ⟨r,(ds r).mpr ⟨hr,seek'⟩⟩
  obtain ⟨kb,last⟩ := (ds k).mp hk
  refine ⟨b,δ,k,ob,δb,kb,last,fun d hd h => first d hd ((sat d).mpr h),?_,?_⟩
  · intro y hy z hz h
    exact second y ((cs y).mpr ⟨ob.transitive δ δb y hy,z,hz,h⟩) hy
  · intro z hz h
    exact third z ((ds z).mpr ⟨ob.transitive k kb z hz,h⟩) hz

theoremₛ Bg_least_d.unique_l {θ} {A B S a t γ q u δ r : M.Domain}
    (h : Bg_least_d θ A B S a t γ q) (k : Bg_least_d θ A B S a u δ r) :
    t = u ∧ γ = δ ∧ q = r := by
  have kp := ZF.modelsKP hZF
  rcases KP.ordinal_trichotomy_l kp h.ordinal k.ordinal with rfl | tu | ut
  · rcases KP.ordinal_trichotomy_l kp (h.ordinal.mem h.layer) (h.ordinal.mem k.layer) with rfl | gd | dg
    · rcases KP.ordinal_trichotomy_l kp (h.ordinal.mem h.index) (h.ordinal.mem k.index) with e | qr | rq
      · exact ⟨rfl,rfl,e⟩
      · exact (k.index_min _ qr h.hit).elim
      · exact (h.index_min _ rq k.hit).elim
    · exact (k.layer_min _ gd _ h.index h.hit).elim
    · exact (h.layer_min _ dg _ k.index k.hit).elim
  · exact (k.height_min _ tu ⟨γ,h.layer,q,h.index,h.hit⟩).elim
  · exact (h.height_min _ ut ⟨δ,k.layer,r,k.index,k.hit⟩).elim

end YesMetaZFC.SetTheory.InnerModel.Relative

namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive Internal
universe u
variable {M : Structure.{u}} (hZF : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP hZF)

noncomputable def Bg_select_d (θ : Formula 1 3) (A B S a X : M.Domain) : Prop :=
  ∃ t γ q Y, Bg_least_d θ A B S a t γ q ∧ Ja_value_d S γ Y ∧ Jp_value_d lr_payoff_m S B a q Y X

include hZF

theoremₛ Bg_select_d.unique_l {θ} {A B S a X X' : M.Domain}
    (h : Bg_select_d θ A B S a X) (k : Bg_select_d θ A B S a X') : X = X' := by
  obtain ⟨t,γ,q,Y,min,layer,value⟩ := h
  obtain ⟨u,δ,r,Y',min',layer',value'⟩ := k
  obtain ⟨rfl,rfl,rfl⟩ := min.unique_l hZF min'
  have eq := ja_value_unique_l S (ZF.models_kpi_l hZF) layer layer'
  subst Y'
  exact value.unique_l hZF.1 value'

/-- 在自身的相对 Jensen 并类中选择，故被选中的实数集和新见证都仍在其中。 -/
theoremₛ bg_select_l {ω A B S} (base : Lar_seed_d hZF ω A B S) (sub : M.MemberSubset A B)
    (all : ∀ x, La_d S x) {θ : Formula 1 3} (hc : θ.FreeClosed)
    {X R} (h : Bg_witness_d θ A B X R) :
    ∃ a X' R', M.mem a B ∧ Bg_select_d θ A B S a X' ∧ Bg_witness_d θ A B X' R' := by
  let L := ZF.models_kpi_l hZF
  obtain ⟨a,c,ha,_,γ,q,Y,code,layer,_,_,_,_,members⟩ :=
    jp_presentation_l hZF base sub ⟨X,all X⟩ h.1
  have value : Jp_value_d lr_payoff_m S B a q Y X :=
    ⟨h.1,fun x hx => (members x).trans (and_iff_right hx)⟩
  obtain ⟨b,V,v,inV⟩ := la_finite_bound_l S L ([X,R].get) (fun i => all _)
  -- 取同时超过 b、γ、q 的序数。无需内部自然数是标准的。
  obtain ⟨P,cover⟩ := kp_finite_cover_l (ZF.modelsKP hZF) [b,γ,q]
  obtain ⟨T,tr,pt⟩ := KPi.transitive_cover_l L P
  obtain ⟨t,ot,ord⟩ := KP.ordinal_part_l (ZF.modelsKP hZF) tr
  have lt z (hz : z ∈ [b,γ,q]) (oz : M.IsOrdinal z) := (ord z).mpr ⟨tr P pt z (cover z hz).2,oz⟩
  obtain ⟨U,u⟩ := ja_value_exists_l S L t
  have inc := ja_mono_l S L (ot.transitive b (lt b (by simp) v.1)) v.2 u
  have ok : Bg_pool_d θ A B S a t := ⟨γ,lt γ (by simp) layer.1,
    q,lt q (by simp) (oc_pair_types_l I hZF code).2.1,U,Y,u,layer.2,X,inc _ (inV 0),R,inc _ (inV 1),h,value⟩
  obtain ⟨t',γ',q',least⟩ := bg_min_l hZF hc ot ok
  obtain ⟨_,Y',_,layer',X',_,R',_,witness,present⟩ := least.hit
  exact ⟨a,X',R',ha,⟨t',γ',q',Y',least,layer',present⟩,witness⟩

end YesMetaZFC.SetTheory.InnerModel.Relative
