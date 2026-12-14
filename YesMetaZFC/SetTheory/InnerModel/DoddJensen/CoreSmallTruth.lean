import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoreWindowModel
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverElementary

/-! # K 的正则遗传片段容纳每个成员的有限真值表

程序码选在一个传递可数集中。有限赋值和真值图都保留在同一遗传片段中，
所以初等图的限制不需要外部良基假设。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω χ E X : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω)
include hw

def Dj_small_truth_d (p : M.Models KP) (ω X E : M.Domain) : Prop :=
  ∃ P L G A J T c R f, M.IsCartesianProduct (kp_pair_l p) P ω ω ∧
    M.IsCartesianProduct (kp_pair_l p) L ω P ∧ Scode_d (kp_pair_l p) ω G ∧
    M.TransitiveSet A ∧ M.IsSetInjectionFromTo (kp_pair_l p) f A ω ∧
    M.mem ω A ∧ M.mem L A ∧ M.mem G A ∧ Smem_d (kp_pair_l p) c X R ∧
    Sft_truth_d p ω X R L G J T ∧ M.mem A E ∧ M.mem J E ∧ M.mem T E ∧ M.mem R E ∧ M.mem f E

theoremₛ dj_small_truth_l (reg : M.IsRegularCardinal I χ) (wc : M.mem ω χ) (h : H_d I χ E)
    (xe : M.mem X E) (ne : ∃ x, M.mem x X) : Dj_small_truth_d k ω X E := by
  obtain_dep ⟨t,nt⟩ := ZF.exists_hartogsNumber Z I ω
  obtain_dep ⟨P,L,G,A,prod,ops,codes,tr,⟨f,inj⟩,wa,la,ga⟩ := scode_container_l C hw
    ⟨ZF.omega_cardinal_l I Z hw,ZF.exists_inclusionInjection Z I (fun _ h => h)⟩ nt
  have ae := (h A).mpr (ZF.hmem_of_subset_l I Z reg.isLimitOrdinal tr (fun _ h => h) wc ⟨f,inj⟩)
  have ge := ZF.h_transitive_l I Z h A ae G ga
  obtain_dep ⟨c,R,m⟩ := smdl_membership_l I Z ne
  obtain_dep ⟨J,je,space⟩ := ZFC.h_fseq_l C hw reg wc h xe
  obtain_dep ⟨T,bound,table⟩ := sft_table_l Z ω X R G J
  have truth : Sft_truth_d k ω X R L G J T :=
    ⟨(sft_fseq_iff_l Z hw).mpr space,bound,fun _ _ _ _ _ _ _ _ _ _ prog =>
      sft_chart_l Z hw prog codes space table⟩
  refine ⟨P,L,G,A,J,T,c,R,f,prod,ops,codes,tr,inj,wa,la,ga,m,truth,ae,je,
    ZFC.h_relation_l C hw reg wc h ge je bound,ZFC.h_relation_l C hw reg wc h xe xe ?_,?_⟩
  · intro p pr
    obtain_dep ⟨x,y,xX,yX,_,tag⟩ := (dj_membership_l Z m p).mp pr
    exact ⟨x,xX,y,yX,tag⟩
  exact ZFC.h_function_l C hw reg wc h ae
    (inj.1.mono_target_l I (ZF.h_transitive_l I Z h ω (ZF.h_transitive_l I Z h A ae ω wa)))

local_alias "D" => dj_core_model_l Z ω
local_alias "W" => dj_core_zf_l Z hw
local_alias "l" => ZF.modelsKP W
local_alias "J" => kp_pair_l l
local_alias "e" => (Subtype.val : D.Domain → M.Domain)
local_alias "o" => (⟨ω,dj_core_ordinal_l Z ω (hw.isOrdinal k)⟩ : D.Domain)

theoremₛ dj_h_truth_l {t H} (reg : D.IsRegularCardinal J t) (wt : M.mem ω t.val)
    (h : H_d J t H) (xh : M.mem X H.val) (ne : ∃ x, M.mem x X) :
    Dj_small_truth_d k ω X H.val := by
  let x : D.Domain := ⟨X,H.property.transitive_l Z xh⟩
  have ho := dj_core_omega_l Z hw
  have im := dj_core_inner_l Z ω
  obtain_dep ⟨u,ux⟩ := ne
  obtain_dep ⟨P,L,G,A,B,T,c,R,f,prod,ops,codes,tr,inj,wa,la,ga,m,truth,ae,be,te,re,fe⟩ :=
    dj_small_truth_l (dj_core_zfc_l C hw) ho reg wt h (X := x) xh ⟨⟨u,x.property.transitive_l Z ux⟩,ux⟩
  let ρ : Env D 7 := ⟨fun i => [o,x,R,L,G,B,T].get i,fun _ => o⟩
  let φ := sft_truth_m (.newest : Term 7) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)
  have eq := delta0_image_l e im.inj im.full (φ := φ) (sft_truth_delta_l ..) ρ
  have pair {a b p : D.Domain} := Model.Forcing.Internal.image_product_l (hEM := l.1)
    (hPM := KP.exists_pair l) (hEN := Z.1) (hPN := KP.exists_pair k)
    e im.inj im.full (X := a) (Y := b) (P := p)
  exact ⟨P.val,L.val,G.val,A.val,B.val,T.val,c.val,R.val,f.val,pair prod,pair ops,
    image_scode_l e im.inj im.full W Z ho hw codes,image_transitive_l e im.full tr,
    KP.kp_injection_image_l l k e im.inj im.full inj,wa,la,ga,image_smem_l e im.inj im.full l k m,
    (sft_truth_sat_l k _ _ _ _ _ _ _ _).mp (eq.mp ((sft_truth_sat_l l ρ _ _ _ _ _ _ _).mpr truth)),
    ae,be,te,re,fe⟩

end YesMetaZFC.SetTheory.InnerModel
