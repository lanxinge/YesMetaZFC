import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseCatalog
import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverMouseReserve
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSpanRanks

/-! # 传递小壳给出的序型列在背景中仍正确

迭代站由实际历史核验。程序表和生成壳分别附带内部有限推导秩，
因而不必把小壳中量化所有闭集的最小性直接向上传递。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal LargeCardinal
universe u
variable {M : Structure.{u}} {ω B s i d X U b A J N C c p : M.Domain}

section
variable (k : M.Models KP)
set_predicate Dj_catalog_code_d / dj_catalog_code_m (ω b A J N p C) in M using k,k.1 :=
  ⟪∃ W ∈ A, ∃ L ∈ A, ∃ H ∈ A, ∃ n ∈ A, ∃ s ∈ A, ∃ q ∈ A, ∃ r ∈ A, ∃ v ∈ A,
    Rd_triple_d(r,W,L,H) ∧ Rd_triple_d(v,n,s,q) ∧ kpair0_sat_l(p,r,v) ∧
    ∃ P E f D g, Ra_op_cert_d(ω,b,J,W,A,L,H,P,E,f) ∧ Ra_span_cert_d(ω,b,W,A,P,n,s,q,N,C,D,g)⟫

set_predicate Dj_projected_seq_d / dj_projected_seq_m (ω s i c) in M using k :=
  ⟪∃ d X U b A J N, Dj_mouse_at_d(s,i,d,X,U) ∧ Dj_omega_column_d(ω,d,X,U,b,A,J,N) ∧
    ∃ p ∈ A, ∃ C, Dj_catalog_code_d(ω,b,A,J,N,p,C) ∧ Dj_enum_seq_d(ω,N,C,c)⟫
end

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z

include Z in
theoremₛ Dj_catalog_d.code_l (hw : M.IsOmega ω) (h : Dj_catalog_d ω b A J N p C) :
    Dj_catalog_code_d ω b A J N p C := by
  obtain_dep ⟨W,wa,L,la,H,ha,n,na,s,sa,q,qa,r,ra,v,va,t,u,pair,P,ops,span⟩ := h
  obtain_dep ⟨E,f,op⟩ := ops.cert_l Z hw
  obtain_dep ⟨D,g,hg⟩ := span.cert_l Z hw ops
  exact ⟨W,wa,L,la,H,ha,n,na,s,sa,q,qa,r,ra,v,va,t,u,pair,P,E,f,D,g,op,hg⟩

variable (tr : M.TransitiveSet B) (ne : Nonempty {x // M.mem x B})
local_alias "M₀" => rt_model_l B ne
variable (l : M₀.Models KP)
local_alias "e" => (Subtype.val : M₀.Domain → M.Domain)
include Z tr l

theoremₛ Dj_catalog_code_d.image_l {o a T V K p C : M₀.Domain}
    (hw : M.IsOmega o.val) (col : Fn0_d o.val a.val K.val)
    (h : Dj_catalog_code_d (M := M₀) o a T V K p C) :
    Dj_catalog_d o.val a.val T.val V.val K.val p.val C.val := by
  obtain_dep ⟨W,wa,L,la,H,ha,n,na,s,sa,q,qa,r,ra,v,va,t,u,pair,P,E,f,D,g,op,hg⟩ := h
  have pr : KPair_d M p.val r.val v.val := by transferₛ from pair via tr
  have a₀ : Ra_op_cert_d o.val a.val V.val W.val T.val L.val H.val P.val E.val f.val := by
    transferₛ from op via tr using [l.1,Z.1,ra_op_cert_delta_l]
  have b₀ : Ra_span_cert_d o.val a.val W.val T.val P.val n.val s.val q.val K.val C.val D.val g.val := by
    transferₛ from hg via tr using [l,k,ra_span_cert_delta_l]
  have ops := a₀.ops_l Z hw
  exact ⟨W.val,wa,L.val,la,H.val,ha,n.val,na,s.val,sa,q.val,qa,r.val,ra,v.val,va,
    rt_triple_image_l tr ne t,rt_triple_image_l tr ne u,pr,P.val,ops,b₀.span_l Z hw ops col⟩

theoremₛ Dj_omega_column_d.image_l {o d X U a Y V N : M₀.Domain}
    (h : Dj_omega_column_d l o d X U a Y V N) :
    Dj_omega_column_d k o.val d.val X.val U.val a.val Y.val V.val N.val := by
  have ei : Function.Injective e := fun _ _ he => Subtype.ext he
  have full := rt_model_full_l tr ne
  refine ⟨h.1.image_l l k e ei full,(rt_fn_l tr ne Z.1 o a N).mp h.2.1,?_⟩
  intro i iw
  let j : M₀.Domain := ⟨i,tr o.val o.property i iw⟩
  obtain_dep ⟨z,za,iz,T,W,run⟩ := h.2.2 j iw
  exact ⟨z.val,za,(rt_entry_l tr ne Z.1 j z N).mp iz,T.val,W.val,run.image_l l k e ei full⟩

theoremₛ Dj_enum_seq_d.image_l {o N C c : M₀.Domain} (h : Dj_enum_seq_d (M := M₀) o N C c) :
    Dj_enum_seq_d o.val N.val C.val c.val := by
  intro i iw
  let j : M₀.Domain := ⟨i,tr o.val o.property i iw⟩
  obtain_dep ⟨z,x,f,jz,jx,hf⟩ := h j iw
  refine ⟨z.val,x.val,f.val,(rt_entry_l tr ne Z.1 j z N).mp jz,(rt_entry_l tr ne Z.1 j x c).mp jx,?_⟩
  transferₛ from hf via tr using [l,k,dj_trace_enum_delta_l]

theoremₛ Dj_projected_seq_d.image_l {o t n c : M₀.Domain} (hw : M.IsOmega o.val)
    (h : Dj_projected_seq_d l o t n c) :
    ∃ d X U b A J N p C, Dj_mouse_at_d k t.val n.val d X U ∧ Dj_omega_column_d k o.val d X U b A J N ∧
      M.mem p A ∧ Dj_catalog_d o.val b A J N p C ∧ Dj_enum_seq_d o.val N C c.val := by
  obtain_dep ⟨d,X,U,b,A,J,N,⟨D,T,V,tag,run⟩,col,p,pa,C,code,seq⟩ := h
  have real := col.image_l Z tr ne l
  have m := run.image_l l k e (fun _ _ h => Subtype.ext h) (rt_model_full_l tr ne)
  exact ⟨d.val,X.val,U.val,b.val,A.val,J.val,N.val,p.val,C.val,⟨D.val,T.val,V.val,rt_triple_image_l tr ne tag,m⟩,
    real,pa,code.image_l Z tr ne l hw real.2.1,seq.image_l Z tr ne l⟩

end YesMetaZFC.SetTheory.InnerModel
