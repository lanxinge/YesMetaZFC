import YesMetaZFC.SetTheory.InnerModel.Relative.BasisMinimum
open scoped YesMetaZFC.Tactic.Slim

/-! # 单份 Jensen 递归图的最小见证证书

早于选中三元组的每个比较都在 t 或其元素内进行。
传递见证 R 和候选集合 X 的量词则限制在图中相应的层内。
-/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive Internal
universe u
variable {M : Structure.{u}}

variable (hE : Extensional M) (θ : Formula 1 3) (hc : θ.FreeClosed) in
set_predicate Bg_local_d / bg_local_m (A B S a t γ q H W) in M using hE, θ, hc :=
  ⟪∃ U ∈ W, ∃ Y ∈ W, rd_entry0_sat_l(t,U,H) ∧ rd_entry0_sat_l(γ,Y,H) ∧ Bg_test_d(A,B,S,a,q,U,Y)⟫

theoremₛ bg_local_delta_l {d} (θ : Formula 1 3) (A B S a t γ q H W : Term d) :
    (bg_local_m θ A B S a t γ q H W).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (bg_test_delta_l ..))))

variable (hKP : M.Models KP) (θ : Formula 1 3) (hc : θ.FreeClosed) in
set_predicate Bg_check_d / bg_check_m (A B S a t γ q D H W Y X) in M using hKP, hKP.1, θ, hc,
    lr_payoff_m, lr_payoff_closed_l :=
  ⟪KP.ord0_sat_l(t) ∧ γ ∈ t ∧ q ∈ t ∧ ja_cert_sat_l(S,D,H,W) ∧ t ∈ D ∧
    rd_entry0_sat_l(γ,Y,H) ∧ Jp_value_d(S,B,a,q,Y,X) ∧ Bg_local_d(A,B,S,a,t,γ,q,H,W) ∧
    (∀ b ∈ t, ∀ δ ∈ b, ∀ r ∈ b, ¬ Bg_local_d(A,B,S,a,b,δ,r,H,W)) ∧
    (∀ δ ∈ γ, ∀ r ∈ t, ¬ Bg_local_d(A,B,S,a,t,δ,r,H,W)) ∧
    (∀ r ∈ q, ¬ Bg_local_d(A,B,S,a,t,γ,r,H,W))⟫

theoremₛ bg_check_delta_l {d} (θ : Formula 1 3) (A B S a t γ q D H W Y X : Term d) :
    (bg_check_m θ A B S a t γ q D H W Y X).IsDelta0 := by
  refine .conj (KP.ord0_delta_l _) (.conj (.mem ..) (.conj (.mem ..) (.conj (ja_cert_delta_l ..)
    (.conj (.mem ..) (.conj (rd_entry0_delta_l ..) (.conj (jp_value_delta_l ..) (.conj
      (bg_local_delta_l ..) (.conj ?_ (.conj ?_ ?_)))))))))
  · exact .forallMem _ (.forallMem _ (.forallMem _ (.neg (bg_local_delta_l ..))))
  · exact .forallMem _ (.forallMem _ (.neg (bg_local_delta_l ..)))
  · exact .forallMem _ (.neg (bg_local_delta_l ..))

variable (hZF : M.Models ZF)
include hZF

theoremₛ bg_cert_entry_l {S D H W t U}
    (cert : Rc_cert_d ja_op_s (ja_env_l S) D H W) (ht : M.mem t D) (val : Ja_value_d S t U) :
    M.mem U W ∧ Rd_entry_d t U H := by
  chaseₛ [cert.function] at t as ⟨V,hV,edge⟩
  have v : Ja_value_d S t V := (rc_value_sat_l hZF.1 ..).mpr (cert.value_l edge)
  exact ja_value_unique_l S (ZF.models_kpi_l hZF) v val ▸ And.intro hV edge

theoremₛ bg_local_iff_l {θ A B S a t γ q D H W}
    (cert : Rc_cert_d ja_op_s (ja_env_l S) D H W) (ht : M.mem t D) (hg : M.mem γ t) :
    Bg_local_d θ A B S a t γ q H W ↔ Bg_seek_d θ A B S a t γ q := by
  constructor
  · rintro ⟨U,_,Y,_,tu,gy,yes⟩
    exact ⟨U,Y,(rc_value_sat_l hZF.1 ..).mpr (cert.value_l tu),(rc_value_sat_l hZF.1 ..).mpr
      (cert.value_l gy),yes⟩
  · rintro ⟨U,Y,u,y,yes⟩
    obtain ⟨hu,tu⟩ := bg_cert_entry_l hZF cert ht u
    obtain ⟨hy,gy⟩ := bg_cert_entry_l hZF cert (cert.hereditary t ht γ hg) y
    exact ⟨U,hu,Y,hy,tu,gy,yes⟩

theoremₛ Bg_select_d.check_l {θ} {A B S a X : M.Domain} (h : Bg_select_d θ A B S a X) :
    ∃ t γ q D H W Y, Bg_check_d θ A B S a t γ q D H W Y X := by
  obtain ⟨t,γ,q,Y,least,layer,value⟩ := h
  obtain ⟨D,H,W,cert,ht⟩ := ja_initial_certificate_l (ZF.models_kpi_l hZF) S t
  have edge := (bg_cert_entry_l hZF cert (cert.hereditary t ht γ least.layer) layer).2
  refine ⟨t,γ,q,D,H,W,Y,least.ordinal,least.layer,least.index,cert,ht,edge,value,
    (bg_local_iff_l hZF cert ht least.layer).mpr least.hit,?_,?_,?_⟩
  · intro b hb δ hd r hr hit
    exact least.height_min b hb ⟨δ,hd,r,hr,(bg_local_iff_l hZF cert (cert.hereditary t ht b hb) hd).mp hit⟩
  · intro δ hd r hr hit
    exact least.layer_min δ hd r hr ((bg_local_iff_l hZF cert ht (least.ordinal.transitive γ least.layer δ hd)).mp hit)
  · intro r hr hit
    exact least.index_min r hr ((bg_local_iff_l hZF cert ht least.layer).mp hit)

theoremₛ Bg_check_d.sound_l {θ} {A B S a t γ q D H W Y X : M.Domain}
    (h : Bg_check_d θ A B S a t γ q D H W Y X) : Bg_select_d θ A B S a X := by
  obtain ⟨ord,hg,hq,cert,ht,edge,value,hit,first,second,third⟩ := h
  have layer : Ja_value_d S γ Y := (rc_value_sat_l hZF.1 ..).mpr (cert.value_l edge)
  refine ⟨t,γ,q,Y,⟨ord,hg,hq,(bg_local_iff_l hZF cert ht hg).mp hit,?_,?_,?_⟩,layer,value⟩
  · rintro b hb ⟨δ,hd,r,hr,h⟩
    exact first b hb δ hd r hr ((bg_local_iff_l hZF cert (cert.hereditary t ht b hb) hd).mpr h)
  · intro δ hd r hr h
    exact second δ hd r hr ((bg_local_iff_l hZF cert ht (ord.transitive γ hg δ hd)).mpr h)
  · intro r hr h
    exact third r hr ((bg_local_iff_l hZF cert ht hg).mpr h)

end YesMetaZFC.SetTheory.InnerModel.Relative
