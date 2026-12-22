import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemFlagImage
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Evaluation

/-! # 有界嵌入在像内闭壳上的局部 Σ₁ 反射

若目标层的一只 Skolem 闭壳包含在像中，参数来自该壳的存在见证可以
逐个在壳里取得。无需整个像都对 Σ₁ 选值封闭。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {ω A α X γ L c R B β Y δ P d S U j n G H F T : M.Domain} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 只要求第二坐标落在 U 的输入。输出用原嵌入比较。 -/
set_predicate Ra_link_d / ra_link_m (j U G H) in M :=
  ⟪∀ q r u v, rd_entry0_sat_l(q,r,j) → r ∈ U →
    rd_entry0_sat_l(q,u,G) → rd_entry0_sat_l(r,v,H) → rd_entry0_sat_l(u,v,j)⟫

theoremₛ Ra_comm_d.link_l (comm : Ra_comm_d j G H) : Ra_link_d j U G H :=
  fun q r x y qr _ => comm q r x y qr

theoremₛ Ra_link_d.full_l (link : Ra_link_d j U G H)
    (ran : ∀ x y, Rd_entry_d x y j → M.mem y U) : Ra_comm_d j G H :=
  fun q r x y qr => link q r x y qr (ran q r qr)

namespace Spred_s0map_d
variable (hw : M.IsOmega ω) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s0map_d I c R d S j sx.1 sy.1)
    (cl : Ra_sw_closed_d k ω B Y P U) (ran : ∀ y, M.mem y U → ∃ x, Rd_entry_d x y j)
include hw ob hy od hp sx sy f cl ran

theoremₛ sigma1_on_l {u} (hu : M.mem u U) {n} {φ : Formula 1 n} (sig : Pr_sigma1_d φ) :
    φ.FreeClosed → ∀ (ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) n)
      (η : Env (smdl_structure_l I (R := S) sy.1.2.1) n),
      (∀ i, Rd_entry_d (ρ.bound i).val (η.bound i).val j) → (∀ i, M.mem (η.bound i).val U) →
      Formula.satisfies η φ → Formula.satisfies ρ φ := by
  induction sig with
  | bounded dp =>
    intro cp ρ η par _ h
    exact (f.source _ cp dp ρ η par).mpr h
  | existsE dp ih =>
    intro cp ρ η par inside h
    obtain_dep ⟨y,yu,yes⟩ := cl.host_witness_l Z hw ob hy od hp sy (fun _ _ => Iff.rfl) hu dp cp
      η inside ((Formula.satisfies_exists_iff ..).mp h)
    obtain_dep ⟨x,xy⟩ := ran y.val yu
    let a := (⟨x,f.inject.1.input_mem_of_pairMember xy⟩ : {v // M.mem v X})
    exact (Formula.satisfies_exists_iff ..).mpr
      ⟨a,ih cp (ρ.push a) (η.push y) (Fin.cases xy par) (Fin.cases yu inside) yes⟩

variable (oa : M.IsOrdinal α) (hx : Ja_value_d A α X)
  (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L)
include oa hx og hl

theoremₛ skolem_on_l {u u' a a' i i' s s'} (uu : Rd_entry_d u u' j) (aa : Rd_entry_d a a' j)
    (ii : Rd_entry_d i i' j) (ss : Rd_entry_d s s' j) :
    (∀ x y, Rd_entry_d x y j → Ra_sw_val_d k A X L u a i s x → Ra_sw_val_d k B Y P u' a' i' s' y) ∧
    ((M.mem u' U ∧ M.mem a' U ∧ M.mem i' U ∧ M.mem s' U) → ∀ y, M.mem y Y →
      Ra_sw_val_d k B Y P u' a' i' s' y → ∃ x, Rd_entry_d x y j ∧ Ra_sw_val_d k A X L u a i s x) := by
  let inX {x y} (xy : Rd_entry_d x y j) := f.inject.1.input_mem_of_pairMember xy
  let cr {x y} (xy : Rd_entry_d x y j) := f.inject.1.output_mem_of_pairMember xy
  let ρ : Env (smdl_structure_l I (R := R) sx.1.2.1) 4 :=
    ⟨fun l => [⟨u,inX uu⟩,⟨a,inX aa⟩,⟨i,inX ii⟩,⟨s,inX ss⟩].get l,fun _ => ⟨u,inX uu⟩⟩
  let η : Env (smdl_structure_l I (R := S) sy.1.2.1) 4 :=
    ⟨fun l => [⟨u',cr uu⟩,⟨a',cr aa⟩,⟨i',cr ii⟩,⟨s',cr ss⟩].get l,fun _ => ⟨u',cr uu⟩⟩
  have par : ∀ l, Rd_entry_d (ρ.bound l).val (η.bound l).val j :=
    Fin.cases uu (Fin.cases aa (Fin.cases ii (Fin.cases ss (fun l => l.elim0))))
  have left (x : {z // M.mem z X}) : Formula.satisfies (ρ.push x) pr_skw_m ↔ Ra_sw_val_d k A X L u a i s x.val :=
    pr_skw_read_l Z oa hx og hl sx (fun _ _ => Iff.rfl) (ρ.push x)
  have right (y : {z // M.mem z Y}) : Formula.satisfies (η.push y) pr_skw_m ↔ Ra_sw_val_d k B Y P u' a' i' s' y.val :=
    pr_skw_read_l Z ob hy od hp sy (fun _ _ => Iff.rfl) (η.push y)
  have send x y (xy : Rd_entry_d x y j) (good : Ra_sw_val_d k A X L u a i s x) :
      Ra_sw_val_d k B Y P u' a' i' s' y :=
    (right ⟨y,cr xy⟩).mp (f.sigma1_forward_l I pr_skw_sigma1_l pr_skw_closed_l
      (ρ.push ⟨x,inX xy⟩) (η.push ⟨y,cr xy⟩) (Fin.cases xy par) ((left ⟨x,inX xy⟩).mpr good))
  refine ⟨send,fun inside y yy val => ?_⟩
  have ex := f.sigma1_on_l Z hw ob hy od hp sx sy cl ran inside.1
    (.existsE pr_skw_sigma1_l) pr_skw_closed_l ρ η par
    (Fin.cases inside.1 (Fin.cases inside.2.1 (Fin.cases inside.2.2.1
      (Fin.cases inside.2.2.2 (fun l => l.elim0)))))
    ((Formula.satisfies_exists_iff ..).mpr ⟨⟨y,yy⟩,(right ⟨y,yy⟩).mpr val⟩)
  obtain_dep ⟨x,hx⟩ := (Formula.satisfies_exists_iff ..).mp ex
  obtain_dep ⟨v,_,xv⟩ := f.inject.1.2.2 x.val x.property
  have good := (left x).mp hx
  have eq := (send x.val v xv good).unique_l val (ra_order_coherence_l K od hp).2.1
  exact ⟨x.val,eq ▸ xv,good⟩

theoremₛ flag_on_l (g : Ra_sw_flag_d k A X L G) (h : Ra_sw_flag_d k B Y P H) :
    Ra_link_d j U G H := by
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  intro q r u v qr ru qu rv
  have one x y (xu : M.mem x u) (yu : M.mem y u) : x = y := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,p,px⟩ := ((g.2 q u qu x).mp xu).2
    obtain_dep ⟨_,_,_,_,_,_,_,_,t,py⟩ := ((g.2 q u qu y).mp yu).2
    obtain ⟨rfl,rfl,rfl,rfl⟩ := p.unique_l t
    exact px.unique_l py (ra_order_coherence_l K og hl).2.1
  obtain_dep ⟨w,_,uw⟩ := f.inject.1.2.2 u (g.1.output_mem_of_pairMember qu)
  have eq : v = w := by
    apply Z.1.eq_of_same_members
    intro y
    rw [f.subsingleton_l k sx sy tx ty uw one y,h.2 r v rv y]
    constructor
    · rintro ⟨yy,a,_,b,_,i,_,s,_,p,py⟩
      obtain_dep ⟨a',b',i',s',aa,bb,ii,ss,t⟩ := f.quad_preimage_l k sx sy tx ty qr p
      have rud := cl.rud_l Z hw ob hy od hp sy ru
      have inside : M.mem a U ∧ M.mem b U ∧ M.mem i U ∧ M.mem s U := by
        obtain_dep ⟨p,is',t,bp,at'⟩ := p
        obtain ⟨au,tu⟩ := rud.unpair_l k ru at'
        obtain ⟨bu,pu⟩ := rud.unpair_l k tu bp
        exact ⟨au,bu,rud.unpair_l k pu is'⟩
      obtain_dep ⟨x,xy,px⟩ := (f.skolem_on_l Z hw ob hy od hp sx sy cl ran oa hx og hl aa bb ii ss).2 inside y yy py
      exact ⟨x,(g.decode_l tx t qu x).mpr ⟨f.inject.1.input_mem_of_pairMember xy,px⟩,xy⟩
    · rintro ⟨x,xu,xy⟩
      obtain_dep ⟨a,ax,b,bx,i,ix,s,ss,p,px⟩ := ((g.2 q u qu x).mp xu).2
      obtain_dep ⟨a',ay,aa⟩ := f.inject.1.2.2 a ax
      obtain_dep ⟨b',by',bb⟩ := f.inject.1.2.2 b bx
      obtain_dep ⟨i',iy,ii⟩ := f.inject.1.2.2 i ix
      obtain_dep ⟨s',sy',st⟩ := f.inject.1.2.2 s ss
      exact ⟨f.inject.1.output_mem_of_pairMember xy,a',ay,b',by',i',iy,s',sy',
        f.quad_l k sx sy tx ty qr aa bb ii st p,
        (f.skolem_on_l Z hw ob hy od hp sx sy cl ran oa hx og hl aa bb ii st).1 x y xy px⟩
  exact eq.symm ▸ uw

end Spred_s0map_d
end YesMetaZFC.SetTheory.InnerModel
