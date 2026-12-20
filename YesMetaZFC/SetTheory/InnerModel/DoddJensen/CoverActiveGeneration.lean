import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveFull

/-! # 越过 η 的有限临界前缀给出一个生成参数

取回根常数并附上临界列的有限前缀。把任意含该参数的闭集送到全长壳。
其像包含相应前缀生成的壳，由临界点消去即已包含所需序数的像。
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal Ideal
universe u
variable {M : Structure.{u}} {ω η B d X U θ T V W Y P n i z L s p : M.Domain}

/-- 用初段 s 和参数 p 在第 n 级生成 η 的全部元素。 -/
structure Ra_mgenerates_d (W P n s p η : M.Domain) : Prop where
  parameter : M.mem p W
  generate : ∀ C, M.MemberSubset s C → M.mem p C → Ra_mclosed_d W P n C → M.MemberSubset η C

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {h : Dj_marked_m k ω η B d X U θ T V W Y P n} (r : Dj_reduced_m h θ)
  (club : Oc_club_filter_d θ L) (cut : Ra_cut_d L T V)
include r club cut

theoremₛ Dj_reduced_m.generates_l (iw : M.mem i ω) (iz : Rd_entry_d i z r.c)
    (ez : M.MemberSubset η z) : ∃ p, Ra_mgenerates_d W P n h.s p η := by
  let t := h.t
  have base := t.base_l Z
  have full := r.full_l Z club cut
  have it := (r.column.bound_l iz).1
  have sub := t.ordinal.transitive i it
  obtain_dep ⟨q,qr,eq⟩ := r.onto.2 h.q r.span.1.2.1
  let c := r.c
  obtainₛ f,res := ⟪c ↾ i⟫ using I
  have fn := res.isSetFunctionFromTo (fn0_function_l k r.column) sub
  have fw := rd_finite_seq_mem_l Z t.omega base.closed t.index iw
    (fn.mono_target_l I (fun x xb => show M.mem x W from full ▸ r.tall x xb))
  obtain_dep ⟨p,pw,tag⟩ := base.closed.pair_l k (full ▸ qr : M.mem q W) fw
  obtain_dep ⟨u,iu,zu⟩ := r.original_l Z iz
  obtain_dep ⟨D,early⟩ := h.span_l Z i
  refine ⟨p,pw,?_⟩
  intro C sc pc cl
  obtain ⟨qc,fc⟩ := cl.unpair_l Z t h.degree pc tag
  have wc : M.MemberSubset ω C := fun j jw => sc j (h.naturals_l Z _ jw)
  have sw := cl.skolem_l Z t h.degree wc
  let e := r.e
  obtainₛ A,read := ⟪y ∈ W | ∃ x ∈ C, rd_entry0_sat_l(x,y,e)⟫
  have im y : M.mem y A ↔ ∃ x, M.mem x C ∧ Rd_entry_d x y e :=
    (read y).trans ⟨And.right,fun v => ⟨(r.delta_l Z).inject.1.output_mem_of_pairMember v.choose_spec.2,v⟩⟩
  have seeds : Ra_mseeds_d h.s h.q h.r.N i A := by
    refine ⟨fun x xs => (im x).mpr ⟨x,sc _ xs,r.fixed x xs⟩,(im _).mpr ⟨q,qc,eq⟩,?_⟩
    intro j ji y jy
    obtain_dep ⟨x,_,jx⟩ := fn.2.2 j ji
    have jc := wc _ (t.omega.transitive k i iw j ji)
    have xc := sw.apply_l Z t.omega t.old t.layer t.model t.rank t.order fc jc fn.1 jx
    exact (im _).mpr ⟨x,xc,r.point ((res.2 j x).mp jx).2 jy⟩
  have da := early.2.2 _ seeds (r.image_l Z club cut cl im)
  intro x xe
  have xr := r.tall _ (r.ordinal.transitive _ (r.column.bound_l iz).2 _ (ez x xe))
  obtain_dep ⟨y,ya,xy⟩ := r.onto.1.1.2.2 x xr
  have yu := (r.mem_l Z xy zu).mp (ez x xe)
  have yd := (h.remove_l Z early iu t.ordinal (fun _ v => v) it r.span yu).mp ya
  obtain_dep ⟨v,vc,vy⟩ := (im y).mp (da y yd)
  exact r.onto.1.2 v x y vy xy ▸ vc

end YesMetaZFC.SetTheory.InnerModel
