import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSmallFamily
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateAcceptability
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple

/-! # 相对 Jensen 层内的有限运算保持编号界

输入集合不要求传递。先在一个传递容器中形成全部候选，再把参数限制到
已有编号的集合，用运算图的值域编号。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A a X κ D B U f z : M.Domain}

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (oa : M.IsOrdinal a) (lx : Ja_value_d A a X) (kx : M.mem κ X)
include oa lx kx

namespace Ra_small_d
variable (s : Ra_small_d k κ X D)
include s

theoremₛ cuts_l : ∃ R, Ra_small_d k κ X R ∧ ∀ y, M.mem y R ↔ Ra_value_d A D y := by
  have cl := ja_value_closed_l K oa lx
  obtain_dep ⟨T,tx,tr,dt⟩ := ja_transitive_enclosure_l Z lx s.1
  obtain_dep ⟨P,px,p⟩ := ra_cut_family_l k cl tx tr
  obtain_dep ⟨V,cut⟩ := ra_cut_exists_l k A T
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ ra_cut_m (.bound 2) .newest (.bound 1)
    delta0 := deltaₛ ra_cut_delta_l .. }
  let e : Env M 1 := ⟨fun _ => V,fun _ => V⟩
  have sat y x : φ.denote e y x ↔ Ra_cut_d V x y := readₛ ra_cut_sat_l ..
  have same x (xd : M.mem x D) y : Ra_cut_d A x y ↔ Ra_cut_d V x y := by
    rw [ra_cut_iff_l,ra_cut_iff_l]
    exact forall_congr' fun t => iff_congr Iff.rfl (and_congr_right fun xt =>
      ((ra_cut_iff_l.mp cut t).trans (and_iff_right (tr x (tr D dt x xd) t xt))).symm)
  obtain_dep ⟨f,fx,fn,read⟩ := ja_uniform_l Z oa lx s.1 px φ e (fun _ => cl.2 T tx V cut) (by
    intro x xd
    obtain_dep ⟨y,c⟩ := ra_cut_exists_l k A x
    exact ⟨y,(p y).mpr ⟨x,tr D dt x xd,c⟩,(sat y x).mpr ((same x xd y).mp c)⟩)
  obtain_dep ⟨R,r,small⟩ := s.image_l Z oa lx kx fx fn
  have good {x y} (xy : Rd_entry_d x y f) :=
    (same x (fn.bound_l xy).1 y).mpr ((sat y x).mp (read x y xy))
  refine ⟨R,small,fun y => (r y).trans (Iff.symm ?_)⟩
  constructor
  · rintro ⟨x,xd,h⟩
    obtain_dep ⟨v,_,xv⟩ := fn.2.1 x xd
    exact ⟨x,ra_cut_unique_l Z.1 (good xv) h ▸ xv⟩
  · rintro ⟨x,xy⟩
    exact ⟨x,(fn.bound_l xy).1,good xy⟩

variable (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal κ)
include hw lim

theoremₛ product_l (t : Ra_small_d k κ X B) :
    ∃ Q, M.IsCartesianProduct I Q D B ∧ Ra_small_d k κ X Q := by
  obtain_dep ⟨U,u,both⟩ := s.union_l Z oa lx kx hw lim t
  obtain_dep ⟨L,sq,_,_,fx,inj⟩ := both.square_l Z oa lx kx hw lim
  obtain_dep ⟨Q,qx,q⟩ := ja_prod_l k (ja_value_closed_l K oa lx).1 s.1 t.1
  refine ⟨Q,q,qx,ja_restrict_injection_l Z oa lx fx qx kx inj ?_⟩
  intro p pq
  obtain_dep ⟨x,xd,y,yb,tag⟩ := (q p).mp pq
  exact (sq p).mpr ⟨x,(u x).mpr (.inl xd),y,(u y).mpr (.inr yb),tag⟩

theoremₛ operation_l (op : Rd_sym) :
    ∃ R, Ra_small_d k κ X R ∧ ∀ y, M.mem y R ↔
      ∃ u v w, M.mem u D ∧ M.mem v D ∧ M.mem w D ∧ Rd_fun_d op u v w y := by
  obtain_dep ⟨Q,sq,q⟩ := s.square_l Z oa lx kx hw lim
  obtain_dep ⟨B,prod,b⟩ := s.product_l Z oa lx kx hw lim q
  obtain_dep ⟨T,tx,tr,dt⟩ := ja_transitive_enclosure_l Z lx s.1
  obtain_dep ⟨E,ex,vals⟩ := rd_family_image_l k (ja_value_closed_l K oa lx).1 tx tr op
  let φ : Delta0BinarySchema 1 := {
    code := closedₛ Formula.existsMem (.bound 2) (Formula.existsMem (.bound 3) (Formula.existsMem (.bound 4)
      (.conj (rd_triple0_m (.bound 3) (.bound 2) (.bound 1) .newest)
        (rd_graph_m op (.bound 2) (.bound 1) .newest (.bound 4)))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (rd_triple0_delta_l ..) (rd_graph_delta_l ..)))) }
  let e : Env M 1 := ⟨fun _ => D,fun _ => D⟩
  have sat y p : φ.denote e y p ↔ ∃ u, M.mem u D ∧ ∃ v, M.mem v D ∧ ∃ w, M.mem w D ∧
      Rd_triple_d p u v w ∧ Rd_fun_d op u v w y := by
    simp only [φ,schema_read,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      rd_triple0_sat_l Z.1,rd_graph_sat_l k]
    rfl
  obtain_dep ⟨f,fx,fn,read⟩ := ja_uniform_l Z oa lx b.1 ex φ e (fun _ => s.1) (by
    intro p pb
    obtain_dep ⟨u,ud,r,rq,ur⟩ := (prod p).mp pb
    obtain_dep ⟨v,vd,w,wd,vw⟩ := (sq r).mp rq
    obtain_dep ⟨y,op'⟩ := rd_fun_exists_l k op u v w
    exact ⟨y,(vals y).mpr ⟨u,v,w,tr D dt _ ud,tr D dt _ vd,tr D dt _ wd,op'⟩,
      (sat y p).mpr ⟨u,ud,v,vd,w,wd,⟨r,vw,ur⟩,op'⟩⟩)
  obtain_dep ⟨R,ran,sm⟩ := b.image_l Z oa lx kx fx fn
  refine ⟨R,sm,fun y => (ran y).trans ⟨?_,?_⟩⟩
  · rintro ⟨p,py⟩
    obtain_dep ⟨u,ud,v,vd,w,wd,_,val⟩ := (sat y p).mp (read p y py)
    exact ⟨u,v,w,ud,vd,wd,val⟩
  · rintro ⟨u,v,w,ud,vd,wd,val⟩
    obtain_dep ⟨r,vw⟩ := I.total v w
    obtain_dep ⟨p,ur⟩ := I.total u r
    obtain_dep ⟨z,_,pz⟩ := fn.2.1 p ((prod p).mpr ⟨u,ud,r,(sq r).mpr ⟨v,vd,w,wd,vw⟩,ur⟩)
    obtain_dep ⟨u',_,v',_,w',_,tag,op'⟩ := (sat z p).mp (read p z pz)
    have src : Rd_triple_d p u v w := ⟨r,vw,ur⟩
    obtain ⟨rfl,rfl,rfl⟩ := src.unique_l tag
    exact ⟨p,rd_fun_unique_l Z.1 op' val ▸ pz⟩

/-- 单次相对 rudimentary 扩张给出下一个同样可编号的集合。 -/
theoremₛ step_l : ∃ R, Ra_small_d k κ X R ∧ Ra_step_d A D R := by
  have collect (L : List Rd_sym) : ∃ T, Ra_small_d k κ X T ∧ ∀ y, M.mem y T ↔
      M.mem y D ∨ ∃ op ∈ L, ∃ u v w, M.mem u D ∧ M.mem v D ∧ M.mem w D ∧ Rd_fun_d op u v w y := by
    induction L with
    | nil => exact ⟨D,s,fun _ => by simp⟩
    | cons op L ih =>
      obtain_dep ⟨T,t,read⟩ := ih
      obtain_dep ⟨R,r,val⟩ := s.operation_l Z oa lx kx hw lim op
      obtain_dep ⟨U,un,sm⟩ := t.union_l Z oa lx kx hw lim r
      refine ⟨U,sm,fun y => (un y).trans ?_⟩
      simp only [read y,val y,List.mem_cons,exists_eq_or_imp,or_assoc]
      exact or_congr_right or_comm
  obtain_dep ⟨T,t,read⟩ := collect rd_menu_l
  obtain_dep ⟨R,r,val⟩ := s.cuts_l Z oa lx kx
  obtain_dep ⟨U,un,sm⟩ := t.union_l Z oa lx kx hw lim r
  have spec y : M.mem y T ↔ M.mem y D ∨ Rd_value_d D y := (read y).trans (or_congr_right
    ⟨fun ⟨op,_,e⟩ => ⟨op,e⟩,fun ⟨op,e⟩ => ⟨op,rd_menu_mem_l op,e⟩⟩)
  exact ⟨U,sm,fun y => (un y).trans ((or_congr (spec y) (val y)).trans or_assoc)⟩

end Ra_small_d
end YesMetaZFC.SetTheory.InnerModel
