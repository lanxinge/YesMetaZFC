import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateMissingRowCode
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateProductSurjection

/-! # 把全部界上的行包含关系压成一张三元表
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y e S j P P' x y a r δ V n t h D q β η E E' : M.Domain}
variable {B Q s T U G ζ V' U' a' G' K t' : M.Domain}

variable (e : Extensional M) in
set_predicate Rmf_mark_d / rmf_mark_m (S U V P) in M using e :=
  ⟪∃ t ∈ S, rd_triple0_sat_l(t,U,V,P)⟫

theoremₛ rmf_mark_delta_l {n} (S U V P : Term n) : (rmf_mark_m S U V P).IsDelta0 :=
  .existsMem _ (rd_triple0_delta_l ..)

/-- 只用 S 记下每个截面对目标真理论的包含测试。U,V 是截面关系的码。 -/
def Rmf_trace_d (ω ζ G j S T : M.Domain) : Prop :=
  ∀ {a a' U V P P'}, Rd_entry_d a a' j → M.mem U G → M.mem V G → M.mem P G →
    Rd_entry_d P P' j → Rmf_code_d ω ζ G a U V →
      (Rmf_mark_d S U V P ↔ Rmf_le_d ω a' P' T)

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 在目标中一次分离所有三元组。目标可使用 j(ζ) 及 T 作参数，
即使 T 的实际界只是 sup j[ζ]。把分离结果沿旧三元组取迹即可。 -/
theoremₛ rmf_trace_l (tr : M.TransitiveSet X)
    (ob : M.IsOrdinal β) (ly : Ja_value_d B β Y)
    (map : Ra_delta_map_d k X Y j) (num : Rd_entry_d ω ω j)
    (zz : Rd_entry_d ζ δ j) (gg : Rd_entry_d G G' j) (tg : M.mem T G')
    (square : M.IsCartesianProduct I D G G) (cube : M.IsCartesianProduct I E G D)
    (ex : M.mem E X) (trace : Ra_trace_d X Y j E) :
    ∃ S, M.mem S X ∧ Rmf_trace_d ω ζ G j S T := by
  have fn := map.inject.1
  haveₛ⟨E',ey,ee⟩ := fn.2.2 _ ex
  have gx := fn.input_mem_of_pairMember gg
  have gy := fn.output_mem_of_pairMember gg
  have ty := ja_value_trans_l K ly _ gy _ tg
  have dy := fn.output_mem_of_pairMember zz
  have wy := fn.output_mem_of_pairMember num
  let φ : Delta0UnarySchema 4 := {
    code := closedₛ set! (t ω δ G T) ⟪∃ U ∈ G, ∃ V ∈ G, ∃ P ∈ G,
      ⌜rd_triple0_m⌝ₚ(t,U,V,P) ∧ ⌜rmf_imp_m⌝ₚ(ω,δ,U,V,P,T)⟫
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _
      (.conj (rd_triple0_delta_l ..) (rmf_imp_delta_l ..)))) }
  let η := envₛ[ω,δ,G',T]
  have sat t : φ.toUnarySchema.denote η t ↔ ∃ U, M.mem U G' ∧ ∃ V, M.mem V G' ∧
      ∃ P, M.mem P G' ∧ Rd_triple_d t U V P ∧ Rmf_imp_d ω δ U V P T := by
    simp only [schema_read,φ,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_triple0_sat_l Z.1,rmf_imp_sat_l Z.1]
    rfl
  haveₛ⟨Q,qy,cut⟩ := ja_separation_l Z ob ly ey φ η (by rowₛ)
  haveₛ⟨S,sx,back⟩ := trace _ qy
  refine ⟨S,sx,?_⟩
  intro a a' U V P P' aa ug vg pg pp code
  haveₛ⟨U',_,uu⟩ := fn.2.2 _ (tr _ gx _ ug)
  haveₛ⟨V',_,vv⟩ := fn.2.2 _ (tr _ gx _ vg)
  have member {x y} (xy : Rd_entry_d x y j) (xg : M.mem x G) : M.mem y G' := by
    transferₛ from xg via map.delta using [xy,gg] reading Formula.satisfies_mem_iff
  have code' : Rmf_code_d ω δ G' a' U' V' := by
    transferₛ from code via map.delta using [num,zz,gg,aa,uu,vv,rmf_code_delta_l] reading rmf_code_sat_l
  haveₛ⟨r,vp⟩ := I.total V P
  haveₛ⟨t,ur⟩ := I.total U r
  have key : Rd_triple_d t U V P := ⟨r,vp,ur⟩
  have te := (cube _).mpr ⟨U,ug,r,(square _).mpr ⟨V,vg,P,pg,vp⟩,ur⟩
  haveₛ⟨t',_,tt⟩ := fn.2.2 _ (tr _ ex _ te)
  have te' : M.mem t' E' := by transferₛ from te via map.delta using [tt,ee] reading Formula.satisfies_mem_iff
  have key' : Rd_triple_d t' U' V' P' := by
    transferₛ from key via map.delta using [tt,uu,vv,pp,rd_triple0_delta_l] reading rd_triple0_sat_l
  have mark : Rmf_mark_d S U V P ↔ M.mem t S := by
    refine ⟨?_,fun h => ⟨t,h,key⟩⟩
    rintro ⟨s,ss,q,vp',uq⟩
    obtain rfl := I.unique vp vp'
    exact I.unique uq ur ▸ ss
  refine mark.trans ((back t t' te tt).trans ((cut _).trans ((and_iff_right te').trans
    ((sat _).trans (Iff.trans ?_ (code' _ (member pp pg) _ tg).symm)))))
  refine ⟨?_,fun h => ⟨U',member uu ug,V',member vv vg,P',member pp pg,key',h⟩⟩
  rintro ⟨_,_,_,_,_,_,other,h⟩
  obtain ⟨rfl,rfl,rfl⟩ := key'.unique_l other
  exact h

end YesMetaZFC.SetTheory.InnerModel
