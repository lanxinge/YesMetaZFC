import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveValues
import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveRestriction

/-! # 同一坍塌图上的全长早期传递历史 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 一个已解码的有序对保留两份实际坐标，连同原有序对码。 -/
theorem cl_collapse_pair_l {W R D Y e : M.Domain} (ne : ∃ x, M.mem x W)
    (ext : Extensional (smdl_structure_l I (R := R) ne))
    (init : Cl_initial_d D W R) (iso : Wc_iso_d D R Y e)
    {p x y : (smdl_structure_l I (R := R) ne).Domain} {q : M.Domain}
    (pair : KPair_d (smdl_structure_l I (R := R) ne) p x y) (pq : Rd_entry_d p.val q e) :
    ∃ a b, Rd_entry_d x.val a e ∧ Rd_entry_d y.val b e ∧ KPair_d M q a b := by
  let S := smdl_structure_l I (R := R) ne
  have pd := (iso.function.bound_l pq).1
  have coord (z : S.Domain) (hz : z = x ∨ z = y) : M.mem z.val D := by
    obtain_dep ⟨r,rp,zr⟩ := (kpair_union_l S pair z).mpr hz
    exact init.2 r.val (init.2 p.val pd r.val r.property rp) z.val z.property zr
  obtain_dep ⟨a,_,xa⟩ := iso.function.2.1 x.val (coord x (.inl rfl))
  obtain_dep ⟨b,_,yb⟩ := iso.function.2.1 y.val (coord y (.inr rfl))
  let ρ : Env S 3 := ⟨fun i => [p,x,y].get i,fun _ => p⟩
  let η : Env M 3 := ⟨fun i => [q,a,b].get i,fun _ => q⟩
  let φ := kpair0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
  have moved := cl_initial_collapse_delta_l Z ne ⟨p.val,pd⟩ init iso φ
    (kpair0_m_freeClosed _ _ _ rfl rfl rfl) (kpair0_delta_l ..) ρ η
    (Fin.cases pq (Fin.cases xa (Fin.cases yb (fun i => i.elim0))))
  exact ⟨a,b,xa,yb,(kpair0_sat_l Z.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    (moved.mp ((kpair0_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2)).mpr pair))⟩

/-- 坍塌后的有序对表，每一条边都能从原表反读出实际端点。 -/
theorem cl_collapse_entries_l {W R D Y e A : M.Domain} (ne : ∃ x, M.mem x W)
    (ext : Extensional (smdl_structure_l I (R := R) ne))
    (init : Cl_initial_d D W R) (iso : Wc_iso_d D R Y e)
    {a : (smdl_structure_l I (R := R) ne).Domain} (aa : Rd_entry_d a.val A e)
    (typed : ∀ p, (smdl_structure_l I (R := R) ne).mem p a →
      ∃ x y, KPair_d (smdl_structure_l I (R := R) ne) p x y) :
    ∀ x y, Rd_entry_d x y A ↔
      ∃ u v : (smdl_structure_l I (R := R) ne).Domain,
        Rd_entry_d u.val x e ∧ Rd_entry_d v.val y e ∧ Rd_entry_d u v a := by
  intro x y
  constructor
  · rintro ⟨p,tag,pa⟩
    obtain_dep ⟨q,qa,qp⟩ := (cl_collapse_members_l Z ne init iso aa p).mp pa
    obtain_dep ⟨u,v,uv⟩ := typed q qa
    obtain_dep ⟨x',y',ux,vy,xy⟩ := cl_collapse_pair_l Z ne ext init iso uv qp
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag xy
    exact_pack ⟨u,v,ux,vy,q,uv,qa⟩
  · rintro ⟨u,v,ux,vy,uv⟩
    exact (cl_collapse_entry_l Z ne ext init iso ux vy aa).mp uv

/-- 解码的实际前段与原模型、箭头和滤子三列精确逐项对应。 -/
structure Cl_prefix_tables_d {W R : M.Domain} (ne : ∃ x, M.mem x W)
    (w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain) (e N G H : M.Domain) : Prop where
  model : ∀ i c, Rd_entry_d i c N ↔
    ∃ j d : (smdl_structure_l I (R := R) ne).Domain,
      (smdl_structure_l I (R := R) ne).mem j (w 10) ∧ Rd_entry_d j d (w 3) ∧
      Rd_entry_d j.val i e ∧ Rd_entry_d d.val c e
  arrow : ∀ i j f, It_map_d G i j f ↔
    ∃ k l g : (smdl_structure_l I (R := R) ne).Domain,
      (smdl_structure_l I (R := R) ne).mem l (w 10) ∧ It_map0_d (w 4) k l g ∧
      Rd_entry_d k.val i e ∧ Rd_entry_d l.val j e ∧ Rd_entry_d g.val f e
  filter : ∀ i U, Rd_entry_d i U H ↔
    ∃ j V : (smdl_structure_l I (R := R) ne).Domain,
      (smdl_structure_l I (R := R) ne).mem j (w 10) ∧ Rd_entry_d j V (w 5) ∧
      Rd_entry_d j.val i e ∧ Rd_entry_d V.val U e

/-- 搬运整份严格前段的有界证书，再复用原历史归纳得到全部内部公式码的初等性。 -/
theorem Cl_prefix_scope_d.prefix_l {ω z c X S κ J P W R B D V e β : M.Domain}
    {ne : ∃ x, M.mem x W} {w : Fin 19 → (smdl_structure_l I (R := R) ne).Domain}
    (scope : Cl_prefix_scope_d Z (B := B) ne w D V e)
    (kp : (smdl_structure_l I (R := R) ne).Models KP) (cert : Co_strength_check0_d w)
    (hw : M.IsOmega ω) (root : Co_row_d Z ω c X S κ J P)
    (start : (smdl_structure_l I (R := R) ne).mem (w 6) (w 10))
    (βe : Rd_entry_d (w 10).val β e)
    (ze : Rd_entry_d (w 6).val z e) (ke : Rd_entry_d (w 7).val κ e)
    (je : Rd_entry_d (w 8).val J e) (ce : Rd_entry_d (w 9).val c e) :
    ∃ T N G H, Co_trans_history_d Z ω z c κ J β T N G H ∧ Cl_prefix_tables_d Z ne w e N G H := by
  let L := smdl_structure_l I (R := R) ne
  have ia := (cert.2.1 (w 10)).mpr (.inr (fun _ => Iff.rfl))
  obtain_dep ⟨b,t,n,g,h,cut,pre⟩ := cl_archive_cut_l kp cert.1 ia
  obtain_dep ⟨bd,td,nd,gd,hd⟩ := scope.tables b t n g h cut
  obtain_dep ⟨B',_,bb⟩ := scope.iso.function.2.1 _ bd
  obtain_dep ⟨T,_,tt⟩ := scope.iso.function.2.1 _ td
  obtain_dep ⟨N,_,nn⟩ := scope.iso.function.2.1 _ nd
  obtain_dep ⟨G,_,gg⟩ := scope.iso.function.2.1 _ gd
  obtain_dep ⟨H,_,hh⟩ := scope.iso.function.2.1 _ hd
  let ρ : Env L 9 := ⟨fun i => [b,w 10,t,n,g,h,w 6,w 7,w 8].get i,fun _ => b⟩
  let η : Env M 9 := ⟨fun i => [B',β,T,N,G,H,z,κ,J].get i,fun _ => B'⟩
  let φ := co_history_eval0_m (.bound (0 : Fin 9)) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8)
  have closed := co_history_eval0_m_freeClosed (.bound (0 : Fin 9)) (.bound 1) (.bound 2) (.bound 3)
    (.bound 4) (.bound 5) (.bound 6) (.bound 7) (.bound 8) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have move := cl_initial_collapse_delta_l Z ne ⟨b.val,bd⟩ scope.initial scope.iso φ closed
    (co_history_eval0_delta_l ..) ρ η (Fin.cases bb (Fin.cases βe (Fin.cases tt (Fin.cases nn (Fin.cases gg
      (Fin.cases hh (Fin.cases ze (Fin.cases ke (Fin.cases je (fun i => i.elim0))))))))))
  have out := (co_history_eval0_sat_l K η (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8)).mp
    (move.mp ((co_history_eval0_sat_l kp ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 7) (.bound 8)).mpr pre))
  have first : Rd_entry_d (w 6) (w 9) (w 3) := cert.2.2.1
  have zc := (cl_collapse_entry_l Z ne kp.1 scope.initial scope.iso ze ce nn).mp
    ((cut.model_read ..).mpr ⟨start,first⟩)
  have ordered {p : L.Domain} (pt : L.mem p t) : ∃ i j, KPair_d L p i j := by
    obtain_dep ⟨i,_,j,_,tag⟩ := cut.order.2.1 p pt
    exact ⟨i,j,tag⟩
  have model := cl_collapse_entries_l Z ne kp.1 scope.initial scope.iso nn (fun p pn => by
    obtain_dep ⟨i,_,c,_,tag⟩ := cut.model.2.1 p pn
    exact ⟨i,c,tag⟩)
  have arrows := cl_collapse_entries_l Z ne kp.1 scope.initial scope.iso gg (fun p pg => by
    obtain_dep ⟨i,_,f,_,tag⟩ := cut.arrows.2.1 p pg
    exact ⟨i,f,tag⟩)
  have filters := cl_collapse_entries_l Z ne kp.1 scope.initial scope.iso hh (fun p ph => by
    obtain_dep ⟨i,_,U,_,tag⟩ := cut.filters.2.1 p ph
    exact ⟨i,U,tag⟩)
  refine_pack ⟨T,N,G,H,co_history_eval_transitive_l Z hw zc root out,⟨?_,?_,?_⟩⟩
  · intro i c
    refine (model i c).trans ⟨?_,?_⟩
    · rintro ⟨j,d,je,de,jd⟩
      obtain ⟨jβ,jd⟩ := (cut.model_read ..).mp jd
      exact_pack ⟨j,d,jβ,jd,je,de⟩
    · rintro ⟨j,d,jβ,jd,je,de⟩
      exact ⟨j,d,je,de,(cut.model_read ..).mpr ⟨jβ,jd⟩⟩
  · intro i j f
    constructor
    · rintro ⟨p,tag,pf⟩
      obtain_dep ⟨q,u,qp,uf,qu⟩ := (arrows p f).mp pf
      obtain_dep ⟨k,l,qtag⟩ := ordered (pre.1.2.2.1.bound_l qu).1
      obtain_dep ⟨i',j',ki,lj,tag'⟩ := cl_collapse_pair_l Z ne kp.1 scope.initial scope.iso qtag qp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
      obtain ⟨lβ,kl⟩ := (cut.arrow_read ..).mp (it_map0_iff_l.mpr ⟨q,qtag,qu⟩)
      exact_pack ⟨k,l,u,lβ,kl,ki,lj,uf⟩
    · rintro ⟨k,l,u,lβ,kl,ki,lj,uf⟩
      obtain_dep ⟨q,qtag,qu⟩ := it_map0_iff_l.mp ((cut.arrow_read ..).mpr ⟨lβ,kl⟩)
      have qt := (pre.1.2.2.1.bound_l qu).1
      have qd := scope.initial.2 t.val td q.val q.property qt
      obtain_dep ⟨p,_,qp⟩ := scope.iso.function.2.1 q.val qd
      obtain_dep ⟨i',j',ki',lj',tag⟩ := cl_collapse_pair_l Z ne kp.1 scope.initial scope.iso qtag qp
      let fn := fn0_function_l K scope.iso.function
      have eqi := fn.1.2 k.val i' i ki' ki
      have eqj := fn.1.2 l.val j' j lj' lj
      exact ⟨p,eqi ▸ eqj ▸ tag,(arrows p f).mpr ⟨q,u,qp,uf,qu⟩⟩
  · intro i U
    refine (filters i U).trans ⟨?_,?_⟩
    · rintro ⟨j,V,je,ve,jv⟩
      obtain ⟨jβ,jv⟩ := (cut.filter_read ..).mp jv
      exact_pack ⟨j,V,jβ,jv,je,ve⟩
    · rintro ⟨j,V,jβ,jv,je,ve⟩
      exact ⟨j,V,je,ve,(cut.filter_read ..).mpr ⟨jβ,jv⟩⟩

end YesMetaZFC.SetTheory.Pmax
