import YesMetaZFC.SetTheory.Pmax.Closure.NativeRunImage
import YesMetaZFC.SetTheory.Pmax.Closure.LimitCriticalCut
import YesMetaZFC.SetTheory.Pmax.Hull.BranchCover

/-! # 条件内完整迭代列的原始直接极限 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}}

/-- 取并后的每列在同一条件内取得带标号的实际载体、规范商投影和实际结构码。
    对旧箭头的原子检验读取其在背景中的同一张完整初等图。 -/
theorem cl_native_limit_raw_l (Z : M.Models ZF) (k : W.Models KP) (sep : Sep_schema_d W)
    (e : W.Domain → M.Domain) (ei : Function.Injective e)
    (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
    {ω κ α T Q G : W.Domain} (nw : M.IsOmega (e ω)) (lim : W.IsLimitOrdinal κ)
    (branch : Mb_branch_schema_d W κ) (ne : ∃ i, W.mem i α)
    (d : It_diagram_d (kp_pair_l k) ω α T Q G)
    (lin : ∀ i j, W.mem j α → W.mem i j → Rd_entry_d i j T)
    (d' : It_diagram_d (kp_pair_l (ZF.modelsKP Z)) (e ω) (e α) (e T) (e Q) (e G)) :
    ∃ A p H R c q C S, It_system_d α T Q G A p H R ∧
      Di_limit_d A p H R q C S ∧ Smdl_d (kp_pair_l k) c C S := by
  let K := ZF.modelsKP Z
  let I := kp_pair_l k
  let J := kp_pair_l K
  have b := cl_linear_branch_l k.1 d.order lin
  have order : Di_order_d α T := ⟨d.order.refl,d.order.trans,d.order.bound,by
    intro i j hi hj
    rcases b.chain i j hi hj with h | h
    · exact ⟨j,hj,h,d.order.refl j hj⟩
    · exact ⟨i,hi,d.order.refl i hi,h⟩⟩
  obtain ⟨V,tr,qV⟩ := cl_branch_transitive_cover_l k lim branch Q
  have inc : W.MemberSubset α α := fun _ hi => hi
  have ls i j : Rd_entry_d i j T ↔ W.mem i α ∧ W.mem j α ∧ Rd_entry_d i j T :=
    ⟨fun h => ⟨(d.order.bound i j h).1,(d.order.bound i j h).2,h⟩,fun h => h.2.2⟩
  have rd a b F := image_entry_iff_l e ei full (KP.exists_pair k) K.1 a b F
  obtain ⟨A,p,H,R,s⟩ := it_system_kp_l k sep tr qV d order inc ls (by
    intro i j f c X S b Y V x y z t hf ic jb sx sy _ xz yt
    have fi := (cl_image_it_map_iff_l K k e ei full).mp hf
    have si := image_smdl_l e ei full k K sx
    have sj := image_smdl_l e ei full k K sy
    have em := d'.elementary (e i) (e j) (e f) (e c) (e X) (e S) (e b) (e Y) (e V)
      fi ((rd i c Q).mp ic) ((rd j b Q).mp jb) si sj
    exact (rd x y S).trans ((em.relation_l J Z nw si sj ((rd x z f).mp xz) ((rd y t f).mp yt)).trans
      (rd z t V).symm))
  obtain ⟨i,hi⟩ := ne
  obtain ⟨c,ic⟩ := (d.model_domain i).mp hi
  obtain ⟨X,S,sm⟩ := d.models i c ic
  obtain ⟨x,hx⟩ := sm.2.1
  obtain ⟨a,ax⟩ := I.total i x
  have ha := (s.tags.nodes a).mpr ⟨i,x,hi,ax,c,X,S,ic,sm.1,hx⟩
  obtain ⟨c,q,C,S,h,sm⟩ := di_model_exists_kp_l k s.system ⟨a,ha⟩
  exact ⟨A,p,H,R,c,q,C,S,s,h,sm⟩

end YesMetaZFC.SetTheory.Pmax
