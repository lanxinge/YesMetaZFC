import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CorePredicateSeed

/-! # 小谓词 Jensen 层在不可数基数处的精确截断

壳固定谓词和待判定集合。反射给出一个较低的层号，反向则在遗传片段内
重作一切真初段。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω θ A x Y H : M.Domain} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (wt : M.mem ω θ) (ct : M.IsCardinal I θ) (ha : Hmem_d I θ A)
include hw wt ct ha

theoremₛ ja_predicate_bound_l (lev : Ja_value_d A θ Y) :
    M.mem x Y ↔ Hmem_d I θ x ∧ Ja_member_d A x := by
  have inf : M.IsInfiniteCardinal I ω θ :=
    ⟨ct,ZF.exists_inclusionInjection Z I (ct.1.transitive ω wt)⟩
  have lim := ZF.infiniteCardinal_isLimitOrdinal Z I hw (ZF.omega_cardinal_l I Z hw) inf
  constructor
  · intro xy
    obtain_dep ⟨b,bt,B,lb,xb⟩ := (ja_limit_l K lim lev x).mp xy
    obtain_dep ⟨U,hh⟩ := ZF.h_exists_l I Z ct
    have au := (hh A).mpr ha
    have bu := ZF.h_ordinal_l I Z lim hh bt
    have tr := ZF.h_transitive_l I Z hh
    let ne : Nonempty {z // M.mem z U} := ⟨⟨A,au⟩⟩
    let N := rt_model_l U ne
    obtain_dep ⟨T,lt⟩ := ja_value_exists_l (rt_h_kpi_l C hw lim wt hh ne) ⟨A,au⟩ ⟨b,bu⟩
    have image : Ja_value_d A b T.val :=
      Ja_value_d.image_l (M := N) (N := M) Subtype.val (fun _ _ h => Subtype.ext h)
        (rt_model_full_l tr ne) (A := ⟨A,au⟩) (a := ⟨b,bu⟩) (Y := T) lt
    obtain rfl := ja_value_unique_l K lb image
    exact ⟨(hh x).mp (tr T.val T.property x xb),θ,Y,ct.1,lev,xy⟩
  rintro ⟨hx,build⟩
  let φ : Lr_formula := ⟨2,ja_member_m .newest (.bound 1),by simp -implicitDefEqProofs⟩
  obtain_dep ⟨μ,B,j,mt,m,⟨_,inj⟩,aa,xx⟩ := dj_parameter_pair_l C hw wt ct ha hx [φ]
  let N := rt_model_l B m.ne_l
  let l := (KPi.models_iff_l.mp m.native).1
  let a : N.Domain := ⟨A,m.src_l aa⟩
  let u : N.Domain := ⟨x,m.src_l xx⟩
  let ρ : Env N 2 := ⟨Fin.cases a (fun _ => u),fun _ => a⟩
  let η : Env M 2 := ⟨Fin.cases A (fun _ => x),fun _ => A⟩
  have eq := m.sat_l Z hw (show φ ∈ [φ] from List.mem_cons_self ..) ρ η
    (Fin.cases aa (fun _ => xx))
  have local' : Ja_member_d a u := (ja_member_sat_l l ρ .newest (.bound 1)).mp
    (eq.mpr ((ja_member_sat_l k η .newest (.bound 1)).mpr build))
  obtain_dep ⟨b,X,ob,lb,ux⟩ := local'
  have ord := (rt_ordinal_iff_l m.trans m.ne_l k b).mp ob
  obtainₛ _,inc := ⟪b.val ↪ B⟫ using I via (m.trans _ b.property)
  have sm := ZF.exists_compositionInjection Z I inc inj
  have bt : M.mem b.val θ := by
    rcases KP.ordinal_trichotomy_l k ord ct.1 with eq | lt | gt
    · exact (ZF.cardinal_not_le_member_l I Z ct mt (eq ▸ sm)).elim
    · exact lt
    · obtainₛ _,sub := ⟪θ ↪ b.val⟫ using I via (ord.transitive θ gt)
      obtain_dep ⟨_,f⟩ := sm
      exact (ZF.cardinal_not_le_member_l I Z ct mt (ZF.exists_compositionInjection Z I sub f)).elim
  have image : Ja_value_d A b.val X.val := Ja_value_d.image_l (M := N) (N := M)
    Subtype.val (fun _ _ h => Subtype.ext h) (rt_model_full_l m.trans m.ne_l) (A := a) (a := b) (Y := X) lb
  exact (ja_limit_l K lim lev x).mpr ⟨b.val,bt,X.val,image,ux⟩

end YesMetaZFC.SetTheory.InnerModel
