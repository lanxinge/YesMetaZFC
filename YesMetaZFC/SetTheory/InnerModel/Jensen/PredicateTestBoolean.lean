import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTestQuery

/-! # 原生查询和布尔运算的有限项

在本级重用原程序的任意 Σ₁ 根行。把额外的见证变量放在支撑以外，
于是单纯询问真值也可以使用规范选值。或非运算直接检查两个返回值是否都为空。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R n G H p q : M.Domain}

theoremₛ Ra_base_d.prefix_l (k : M.Models KP) (t : Ra_base_d X) (px : M.mem p X) (qx : M.mem q X) :
    ∃ r, M.mem r X ∧ ∀ ⦃F x u y⦄, Ra_tm_d k X F q x u → KPair_d M y p u → Ra_tm_d k X F r x y := by
  obtain_dep ⟨a,ax,con⟩ := t.const_l k px
  obtain_dep ⟨r,rx,pair⟩ := t.pair_l k ax qx
  exact ⟨r,rx,fun _ _ _ _ h code => pair (con (h.mem_l t.trans).2.1) h code⟩

variable (e : Extensional M) in
private set_predicate Ra_empty_pair_d / ra_empty_pair_m (p) in M using e :=
  ⟪∃ u ∈ p, ∃ z ∈ u, num0_sat_l[0] (z) ∧ kpair0_sat_l(p,z,z)⟫

private theoremₛ ra_empty_pair_delta_l {d} (p : Term d) : (ra_empty_pair_m p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (num0_delta_l ..) (kpair0_delta_l ..)))

private theoremₛ ra_empty_pair_l (e : Extensional M) {x y} (pair : KPair_d M p x y) :
    Ra_empty_pair_d p ↔ ¬ ((∃ z, M.mem z x) ∨ ∃ z, M.mem z y) := by
  constructor
  · rintro ⟨_,_,z,_,empty,zz⟩
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair zz
    rintro (⟨w,h⟩ | ⟨w,h⟩) <;> exact empty w h
  · intro no
    have ex : Num_d 0 x := fun z h => no (.inl ⟨z,h⟩)
    have ey : Num_d 0 y := fun z h => no (.inr ⟨z,h⟩)
    obtain rfl := num_unique_l e ex ey
    obtain_dep ⟨u,up,xu⟩ := (kpair_union_l M pair x).mpr (.inl rfl)
    exact ⟨u,up,x,xu,ex,pair⟩

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k
variable (hw : M.IsOmega ω) (oa : M.IsOrdinal α) (lev : Ja_value_d A α X)
  (og : M.IsOrdinal γ) (ord : Ra_order_value_d A γ X L) (hs : Spred_d I c X A R)
  (g : Ra_grade_d k ω A X L n G H)

include Z hw lev in
theoremₛ ja_nat_subset_l {x} (xx : M.mem x X) : M.MemberSubset ω X := by
  obtain_dep ⟨w,hw',nat⟩ := KPi.exists_omega_l K
  obtain rfl := hw'.eq_l Z.1 hw
  exact fun i iw => ja_natural_mem_l Z lev xx ((nat i).mp iw)

include hw oa lev og ord hs g

theoremₛ Ra_grade_d.s1_l {a m F r b E} (ha : Ss1_formula_d I ω a m F r)
    (bw : M.mem b ω) (bound : Sbound_d I F b) (space : M.IsFunctionSpace I E b X) :
    ∃ p, M.mem p X ∧ ∀ s, M.mem s E → (Ra_pos_d X H p s ↔ Ssat_d I X R E F m r s) := by
  have t := ja_base_l K oa lev hs.1.2.1
  obtain_dep ⟨u,ux⟩ := t.nonempty
  have ax := ja_sformula_mem_l Z hw oa lev ux ha.1
  have bx := ja_nat_subset_l Z hw lev ux b bw
  obtain_dep ⟨id,ix,var⟩ := t.var_l k
  obtain_dep ⟨d,dx,pad⟩ := t.prefix_l k bx ix
  obtain_dep ⟨h,hx,code⟩ := t.prefix_l k ax dx
  obtain_dep ⟨v,vx,pack⟩ := t.prefix_l k ux hx
  obtain_dep ⟨j,jx,ask⟩ := g.native_l Z hw oa lev og ord hs
  obtain_dep ⟨p,px,comp⟩ := t.comp_l k vx jx
  refine ⟨p,px,fun s se => ?_⟩
  have sn := (space s).mp se
  have sx := rd_finite_seq_mem_l Z hw t.closed ux bw sn
  obtain_dep ⟨w,wx,bs⟩ := t.closed.pair_l k bx sx
  obtain_dep ⟨z,zx,aw⟩ := t.closed.pair_l k ax wx
  obtain_dep ⟨q,qx,uz⟩ := t.closed.pair_l k ux zx
  obtain_dep ⟨o,qo,hit,_⟩ := ask qx (show Rd_quad_d q u a b s from ⟨w,bs,z,aw,uz⟩) ha bw
  have pv := comp (pack (code (pad (var sx) bs) aw) uz) qo
  refine (g.unfold_l.2.1.pos_l Z t g.functions_l.1 pv).trans (hit.trans ?_)
  obtainₛ D,full := ⟪ω ⟶ X⟫ using I
  obtain_dep ⟨f,fill,ff⟩ := senv_fill_exists_l I Z sn ux (ω := ω)
  have sub := (hw.isOrdinal k).transitive b bw
  have read x (xx : M.mem x X) : Ssk_wit_d I ω c X u a b s x ↔ Ssat_d I X R E F m r s := by
    obtain_dep ⟨y,upd,fy⟩ := senv_update_exists_l I Z ff bw xx
    rw [ssk_wit_decode_l I Z.1 bw sn fill upd,satisfies_decode_l I Z.1 hs.1 ha.1 full]
    apply ssat_spaces_l I Z ha.1.2.1 bound full space sub (fun _ h => h) ha.1.2.2 ((full y).mpr fy) se
    intro i z ib
    refine (upd.agree_l I (KP.mem_irrefl_d k b) i z ib).symm.trans ((fill.2 i z).trans ?_)
    exact ⟨fun h => h.2.elim And.right (fun v => (v.1 ib).elim),fun iz => ⟨sub i ib,.inl ⟨ib,iz⟩⟩⟩
  exact ⟨fun ⟨x,xx,h⟩ => (read x xx).mp h,fun h => ⟨u,ux,(read u ux).mpr h⟩⟩

theoremₛ Ra_grade_d.nor_l (px : M.mem p X) (qx : M.mem q X) :
    ∃ r, M.mem r X ∧ ∀ x, M.mem x X → (Ra_pos_d X H r x ↔ ¬ (Ra_pos_d X H p x ∨ Ra_pos_d X H q x)) := by
  have t := ja_base_l K oa lev hs.1.2.1
  let φ := ra_empty_pair_m (.bound 1 : Term 2)
  have hd : φ.IsDelta0 := ra_empty_pair_delta_l _
  have cl : φ.FreeClosed := ra_empty_pair_m_freeClosed _ rfl
  obtain_dep ⟨l,lx,test⟩ := g.test_l Z hw oa lev og ord hs (P := Ra_empty_pair_d)
    (.bounded (.pure hd)) (pr_base_closed_l φ cl) (fun ρ =>
      (pr_base_sat_l I k hs t.trans ρ φ hd).trans (ra_empty_pair_sat_l Z.1 _ (.bound 1)))
  obtain_dep ⟨a,ax,pair⟩ := t.pair_l k px qx
  obtain_dep ⟨r,rx,comp⟩ := t.comp_l k ax lx
  have fn := ra_tm_function_l Z t.trans t.closed g.functions_l.1
  have ev := g.unfold_l.2.1
  refine ⟨r,rx,fun x xx => ?_⟩
  obtain_dep ⟨u,ux,pu,_⟩ := fn p px x xx
  obtain_dep ⟨v,vx,qv,_⟩ := fn q qx x xx
  obtain_dep ⟨w,wx,uv⟩ := t.closed.pair_l k ux vx
  obtain_dep ⟨_,_,out,_⟩ := fn l lx w wx
  rw [ev.pos_l Z t g.functions_l.1 (comp (pair pu qv uv) out),
    ← ev.pos_l Z t g.functions_l.1 out,test w wx,ra_empty_pair_l Z.1 uv,
    ev.pos_l Z t g.functions_l.1 pu,ev.pos_l Z t g.functions_l.1 qv]

end YesMetaZFC.SetTheory.InnerModel
