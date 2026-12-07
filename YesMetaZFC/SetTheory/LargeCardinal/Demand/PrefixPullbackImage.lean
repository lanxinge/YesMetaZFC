import YesMetaZFC.SetTheory.LargeCardinal.Demand.PrefixPullbackProjection
import YesMetaZFC.SetTheory.LargeCardinal.Demand.MeasureForcingFinite

/-! # 有限前缀图和原拉回树沿满成员嵌入精确保持 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Descriptive Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (z : M.Models ZF) (z' : N.Models ZF)
variable (e : M.Domain → N.Domain) (ei : Function.Injective e)
  (ef : ∀ a x, N.mem x (e a) ↔ ∃ b, M.mem b a ∧ e b = x)
local_alias "I" => kp_pair_l (ZF.modelsKP z)
local_alias "J" => kp_pair_l (ZF.modelsKP z')

include z z' ei ef in
theorem pf_map_image_l {ω F g : M.Domain} (r : Pf_map_d I ω F g) : Pf_map_d J (e ω) (e F) (e g) := by
  refine ⟨image_function_l (hEN := z'.1) (hPN := KP.exists_pair (ZF.modelsKP z')) e ei ef r.function,?_,?_⟩
  · intro s t n st nw fs
    obtain_dep ⟨s₀,t₀,st₀,rfl,rfl⟩ := (image_entries_l e ef r.function.1.1 s t).mp st
    obtain ⟨n₀,nw₀,rfl⟩ := (ef ω n).mp nw
    have ft := r.length s₀ t₀ n₀ st₀ nw₀ ((rq_fn_image_l z z' e ei ef n₀ ω s₀).mpr fs)
    exact (rq_fn_image_l z z' e ei ef n₀ ω t₀).mp ft
  · intro s t u v st uv sub
    obtain_dep ⟨s₀,t₀,st₀,rfl,rfl⟩ := (image_entries_l e ef r.function.1.1 s t).mp st
    obtain_dep ⟨u₀,v₀,uv₀,rfl,rfl⟩ := (image_entries_l e ef r.function.1.1 u v).mp uv
    exact (image_subset_iff_l e ei ef).mpr (r.mono s₀ t₀ u₀ v₀ st₀ uv₀ ((image_subset_iff_l e ei ef).mp sub))

include z z' ei ef in
/-- 拉回树的像仍由原有限表的像定义。任意有限标签词都有地面原像，
    因而新背景中的节点检验不会增加额外见证。 -/
theorem Tp_prefix_pull_d.image_l {ω P Q F K g T R : M.Domain} (pull : Tp_prefix_pull_d ω P Q F g T R)
    (hw : M.IsOmega ω) (hw' : N.IsOmega (e ω)) (map : Pf_map_d I ω K g) (space : Fseq_space_d I ω Q F) :
    Tp_prefix_pull_d (e ω) (e P) (e Q) (e F) (e g) (e T) (e R) := by
  let kp := ZF.modelsKP z
  let kp' := ZF.modelsKP z'
  have en := image_entry_iff_l e ei ef (KP.exists_pair kp) z'.1
  have em {a b : M.Domain} : N.mem (e a) (e b) ↔ M.mem a b := image_member_l e ei ef
  have rel {n A s : M.Domain} (f : Fn0_d n A s) := (fn0_function_l kp f).1.1
  have node (b : M.Domain) (bF : M.mem b F) :
      Tp_pull_node_d ω P Q g T b ↔ Tp_pull_node_d (e ω) (e P) (e Q) (e g) (e T) (e b) := by
    obtain_dep ⟨k,_,bf⟩ := (space b).mp bF
    constructor
    · rintro ⟨n,nw,s,t,v,w,fs,ft,fv,fw,st,wT,zip,zip'⟩
      exact_pack ⟨e n,em.mpr nw,e s,e t,e v,e w,(rq_fn_image_l z z' e ei ef n ω s).mp fs,
        (rq_fn_image_l z z' e ei ef n ω t).mp ft,(rq_fn_image_l z z' e ei ef n P v).mp fv,
        (rq_fn_image_l z z' e ei ef n Q w).mp fw,(en s t g).mp st,em.mpr wT,
        (rq_zip_image_l z z' e ei ef (rel fs) (rel fv) bf.1.1).mp zip,
        (rq_zip_image_l z z' e ei ef (rel ft) (rel fv) (rel fw)).mp zip'⟩
    · rintro ⟨n,nw,s,t,v,w,fs,ft,fv,fw,st,wT,zip,zip'⟩
      obtain ⟨n₀,nw₀,rfl⟩ := (ef ω n).mp nw
      obtain_dep ⟨s₀,t₀,st₀,rfl,rfl⟩ := (image_entries_l e ef map.function.1.1 s t).mp st
      obtain ⟨w₀,wT₀,rfl⟩ := (ef T w).mp wT
      obtain_dep ⟨l,v₀,_,fv₀,eq,rfl⟩ := image_finite_function_pull_l z z' e ei ef hw hw' nw (fn0_function_l kp' fv)
      have el := ei eq
      subst l
      have fs₀ := (rq_fn_image_l z z' e ei ef n₀ ω s₀).mpr fs
      have ft₀ := (rq_fn_image_l z z' e ei ef n₀ ω t₀).mpr ft
      have fw₀ := (rq_fn_image_l z z' e ei ef n₀ Q w₀).mpr fw
      exact_pack ⟨n₀,nw₀,s₀,t₀,v₀,w₀,fs₀,ft₀,fn0_of_function_l kp fv₀,fw₀,st₀,wT₀,
        (rq_zip_image_l z z' e ei ef (rel fs₀) fv₀.1.1 bf.1.1).mpr zip,
        (rq_zip_image_l z z' e ei ef (rel ft₀) fv₀.1.1 (rel fw₀)).mpr zip'⟩
  intro b
  constructor
  · intro bR
    obtain ⟨b₀,br,rfl⟩ := (ef R b).mp bR
    obtain_dep ⟨bF,h⟩ := (pull b₀).mp br
    exact ⟨em.mpr bF,(node b₀ bF).mp h⟩
  · rintro ⟨bF,h⟩
    obtain ⟨b₀,bF₀,rfl⟩ := (ef F b).mp bF
    exact em.mpr ((pull b₀).mpr ⟨bF₀,(node b₀ bF₀).mpr h⟩)

end YesMetaZFC.SetTheory.LargeCardinal
