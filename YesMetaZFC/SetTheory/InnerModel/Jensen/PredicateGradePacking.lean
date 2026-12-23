import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProjectum

/-! # 两批理论条目的共同编号
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {X e f g i x y a b r A n z t h q p u v w α η E : M.Domain}
variable {B T κ K z' t' : M.Domain}

variable (e : Extensional M) in
private set_predicate Rg_place_d / rg_place_m (T h a p b q w i) in M using e :=
  ⟪∃ z ∈ T, ∃ t ∈ T, rd_entry0_sat_l(t,i,h) ∧
    ((rd_triple0_sat_l(w,a,p,z) ∧ ra_tag_sat_l[0] (T,t,z)) ∨
     (rd_triple0_sat_l(w,b,q,z) ∧ ra_tag_sat_l[1] (T,t,z)))⟫

private theoremₛ rg_place_delta_l {n} (T h a p b q w i : Term n) :
    (rg_place_m T h a p b q w i).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..)
    (.disj (.conj (rd_triple0_delta_l ..) (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..))))
      (.conj (rd_triple0_delta_l ..) (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..)))))))

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 高参数 p 与 q 不必落入小域 T。只给每条记录的低输入加标号，再用原有
单射编号。两份外部参数相同时允许同一记录有两个可用标号。 -/
theoremₛ rg_pack_l (oa : M.IsOrdinal α) (lx : Ja_value_d A α X)
    (tx : M.mem T X) (ct : Rd_closed_d T) (rx : M.mem κ X)
    (hx : M.mem h X) (inj : M.IsSetInjectionFromTo I h T κ)
    (ax : M.mem a X) (px : M.mem p X) (bx : M.mem b X) (qx : M.mem q X) :
    ∃ E f, M.mem E X ∧ M.mem f X ∧ Co_inj0_d E κ f ∧
      (∀ z, M.mem z T → ∃ w, M.mem w E ∧ Rd_triple_d w a p z) ∧
      (∀ z, M.mem z T → ∃ w, M.mem w E ∧ Rd_triple_d w b q z) := by
  have cx := (ja_value_closed_l K oa lx).1
  haveₛ⟨u,ux,ap⟩ := cx.pair_l k ax px
  haveₛ⟨v,vx,bq⟩ := cx.pair_l k bx qx
  haveₛ⟨B,bx',both⟩ := cx.exists_l k .pair ux vx ux
  haveₛ⟨E,ex,rows⟩ := cx.exists_l k .last tx bx' tx
  let φ : Delta0BinarySchema 6 := {
    code := closedₛ set! (w i T h a p b q) ⟪⌜rg_place_m⌝ₚ(T,h,a,p,b,q,w,i)⟫
    delta0 := deltaₛ rg_place_delta_l .. }
  let η := envₛ[T,h,a,p,b,q]
  have read i w : φ.denote η i w ↔ Rg_place_d T h a p b q w i := readₛ rg_place_sat_l Z.1 ..
  haveₛ⟨f,fx,fn,place⟩ := ja_uniform_l Z oa lx ex rx φ η (by rowₛ) (by
    intro w we
    haveₛ⟨x,y,z,zt,⟨r,key,rb⟩,tag⟩ := (rows w).mp we
    rcases (both r).mp rb with rfl | rfl
    · obtain ⟨rfl,rfl⟩ := I.injective key ap
      haveₛ⟨t,tt,tz⟩ := ct.tag_l k 0 zt
      haveₛ⟨i,ir,ti⟩ := inj.1.2.2 _ tt
      exact ⟨i,ir,(read i w).mpr ⟨z,zt,t,tt,ti,.inl ⟨tag,tz⟩⟩⟩
    obtain ⟨rfl,rfl⟩ := I.injective key bq
    haveₛ⟨t,tt,tz⟩ := ct.tag_l k 1 zt
    haveₛ⟨i,ir,ti⟩ := inj.1.2.2 _ tt
    exact ⟨i,ir,(read i w).mpr ⟨z,zt,t,tt,ti,.inr ⟨tag,tz⟩⟩⟩)
  refine ⟨E,f,ex,fx,(co_inj0_iff_l k).mpr ⟨fn0_function_l k fn,?_⟩,?_,?_⟩
  · intro x y i xi yi
    haveₛ⟨z,_,t,_,ti,left⟩ := (read i x).mp (place _ _ xi)
    haveₛ⟨z',_,t',_,ti',right⟩ := (read i y).mp (place _ _ yi)
    obtain rfl := inj.2 _ _ _ ti ti'
    rcases left with ⟨h,tz⟩ | ⟨h,tz⟩ <;> rcases right with ⟨g,tz'⟩ | ⟨g,tz'⟩
    · obtain rfl := (tz.unique_l k tz').2
      exact pn_triple_unique_l Z.1 h g
    · cases (tz.unique_l k tz').1
    · cases (tz.unique_l k tz').1
    · obtain rfl := (tz.unique_l k tz').2
      exact pn_triple_unique_l Z.1 h g
  · intro z zt
    haveₛ⟨w,key⟩ := pc_triple_exists_l k a p z
    exact ⟨w,(rows w).mpr ⟨a,p,z,zt,⟨u,ap,(both _).mpr (.inl rfl)⟩,key⟩,key⟩
  intro z zt
  haveₛ⟨w,key⟩ := pc_triple_exists_l k b q z
  exact ⟨w,(rows w).mpr ⟨b,q,z,zt,⟨v,bq,(both _).mpr (.inr rfl)⟩,key⟩,key⟩

end YesMetaZFC.SetTheory.InnerModel
