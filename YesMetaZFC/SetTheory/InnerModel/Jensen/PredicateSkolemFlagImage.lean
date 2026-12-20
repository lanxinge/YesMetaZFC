import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemFlag

/-! # 初等图同时保存选值成功和失败

先读回目标输入的全部坐标。目标有返回值时，由原生 Σ₁ 见证图的反射得到
源返回值。最后利用空集和单点集的逐点像计算，辨认两个带标记的输出。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}} {A X c R B Y d S j q r u v : M.Domain}

set_predicate Ra_comm_d / ra_comm_m (j G H) in M :=
  ⟪∀ q r u v, rd_entry0_sat_l(q,r,j) → rd_entry0_sat_l(q,u,G) → rd_entry0_sat_l(r,v,H) → rd_entry0_sat_l(u,v,j)⟫

namespace Spred_s0map_d
variable (k : M.Models KP)
  (sx : Spred_d (kp_pair_l k) c X A R) (sy : Spred_d (kp_pair_l k) d Y B S)
  (f : Spred_s0map_d (kp_pair_l k) c R d S j sx.1 sy.1)
  (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
include sx sy f tx ty

/-- 至多一元的集合没有额外的像中成员。 -/
theoremₛ subsingleton_l (uv : Rd_entry_d u v j) (one : ∀ x y, M.mem x u → M.mem y u → x = y) :
    ∀ y, M.mem y v ↔ ∃ x, M.mem x u ∧ Rd_entry_d x y j := by
  intro y
  refine ⟨fun yv => ?_,fun ⟨_,xu,xy⟩ => (f.mem_l k sx sy xy uv).mp xu⟩
  by_cases ne : ∃ x, M.mem x u
  · obtain_dep ⟨x,xu⟩ := ne
    obtain_dep ⟨z,_,xz⟩ := f.inject.1.2.2 x (tx u (f.inject.1.input_mem_of_pairMember uv) x xu)
    have pair : Rd_fun_d .pair x x x u :=
      fun w => ⟨fun h => .inl (one w x h xu),fun h => (h.elim id id).symm ▸ xu⟩
    have pair' := (f.rud_l _ k sx sy tx ty .pair xz xz xz uv).mp pair
    have eq : y = z := ((pair' y).mp yv).elim id id
    exact ⟨x,xu,eq.symm ▸ xz⟩
  · have diff : Rd_fun_d .diff u u u u := fun w =>
      iff_of_false (fun h => ne ⟨w,h⟩) (fun h => h.2 h.1)
    have diff' := (f.rud_l _ k sx sy tx ty .diff uv uv uv uv).mp diff
    have no := (diff' y).mp yv
    exact (no.2 no.1).elim

theoremₛ quad_l {a b x y a' b' x' y'} (qr : Rd_entry_d q r j)
    (aa : Rd_entry_d a a' j) (bb : Rd_entry_d b b' j) (xx : Rd_entry_d x x' j) (yy : Rd_entry_d y y' j)
    (quad : Rd_quad_d q a b x y) : Rd_quad_d r a' b' x' y' := by
  obtain_dep ⟨p,xy,t,bp,at'⟩ := quad
  have tX := (at'.mem_l M tx (f.inject.1.input_mem_of_pairMember qr)).2
  obtain_dep ⟨t',_,tt⟩ := f.inject.1.2.2 t tX
  obtain_dep ⟨p',_,pp⟩ := f.inject.1.2.2 p (bp.mem_l M tx tX).2
  exact ⟨p',(f.kpair_l k sx sy tx ty xx yy pp).mp xy,t',
    (f.kpair_l k sx sy tx ty bb pp tt).mp bp,(f.kpair_l k sx sy tx ty aa tt qr).mp at'⟩

theoremₛ quad_preimage_l {a b x y} (qr : Rd_entry_d q r j) (quad : Rd_quad_d r a b x y) :
    ∃ a' b' x' y', Rd_entry_d a' a j ∧ Rd_entry_d b' b j ∧ Rd_entry_d x' x j ∧
      Rd_entry_d y' y j ∧ Rd_quad_d q a' b' x' y' := by
  obtain_dep ⟨p,xy,t,bp,at'⟩ := quad
  obtain_dep ⟨a',t',aa,tt,h⟩ := f.kpair_preimage_l k sx sy tx ty qr at'
  obtain_dep ⟨b',p',bb,pp,g⟩ := f.kpair_preimage_l k sx sy tx ty tt bp
  obtain_dep ⟨x',y',xx,yy,w⟩ := f.kpair_preimage_l k sx sy tx ty pp xy
  exact ⟨a',b',x',y',aa,bb,xx,yy,p',w,t',g,h⟩

end Spred_s0map_d

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "K" => ZF.models_kpi_l Z
local_alias "I" => kp_pair_l k

/-- 对每个输入，目标端的回答恰是源端回答在 j 下的对象像。 -/
theoremₛ Spred_s1map_d.sw_flag_l {α β γ δ L P G H}
    (oa : M.IsOrdinal α) (hx : Ja_value_d A α X) (ob : M.IsOrdinal β) (hy : Ja_value_d B β Y)
    (og : M.IsOrdinal γ) (hl : Ra_order_value_d A γ X L) (od : M.IsOrdinal δ) (hp : Ra_order_value_d B δ Y P)
    (sx : Spred_d I c X A R) (sy : Spred_d I d Y B S)
    (f : Spred_s1map_d I c R d S j sx.1 sy.1) (g : Ra_sw_flag_d k A X L G) (h : Ra_sw_flag_d k B Y P H) :
    Ra_comm_d j G H := by
  have tx := ja_value_trans_l K hx
  have ty := ja_value_trans_l K hy
  have m := f.s0_l I
  intro q r u v qr qu rv
  have one x y (xu : M.mem x u) (yu : M.mem y u) : x = y := by
    obtain_dep ⟨_,_,_,_,_,_,_,_,p,px⟩ := ((g.2 q u qu x).mp xu).2
    obtain_dep ⟨_,_,_,_,_,_,_,_,t,py⟩ := ((g.2 q u qu y).mp yu).2
    obtain ⟨rfl,rfl,rfl,rfl⟩ := p.unique_l t
    exact px.unique_l py (ra_order_coherence_l K og hl).2.1
  obtain_dep ⟨w,_,uw⟩ := m.inject.1.2.2 u (g.1.output_mem_of_pairMember qu)
  have eq : v = w := by
    apply Z.1.eq_of_same_members
    intro y
    rw [m.subsingleton_l k sx sy tx ty uw one y,h.2 r v rv y]
    constructor
    · rintro ⟨yy,a,_,b,_,i,_,s,_,p,py⟩
      obtain_dep ⟨a',b',i',s',aa,bb,ii,ss,t⟩ := m.quad_preimage_l k sx sy tx ty qr p
      obtain_dep ⟨x,xy,px⟩ := (f.sw_graph_l Z oa hx ob hy og hl od hp sx sy aa bb ii ss).2 y yy py
      exact ⟨x,(g.decode_l tx t qu x).mpr ⟨m.inject.1.input_mem_of_pairMember xy,px⟩,xy⟩
    · rintro ⟨x,xu,xy⟩
      obtain_dep ⟨a,ax,b,bx,i,ix,s,ss,p,px⟩ := ((g.2 q u qu x).mp xu).2
      obtain_dep ⟨a',ay,aa⟩ := m.inject.1.2.2 a ax
      obtain_dep ⟨b',by',bb⟩ := m.inject.1.2.2 b bx
      obtain_dep ⟨i',iy,ii⟩ := m.inject.1.2.2 i ix
      obtain_dep ⟨s',sy',st⟩ := m.inject.1.2.2 s ss
      exact ⟨m.inject.1.output_mem_of_pairMember xy,a',ay,b',by',i',iy,s',sy',
        m.quad_l k sx sy tx ty qr aa bb ii st p,
        ((f.sw_graph_l Z oa hx ob hy og hl od hp sx sy aa bb ii st).1 x y xy).mp px⟩
  exact eq.symm ▸ uw

end YesMetaZFC.SetTheory.InnerModel
