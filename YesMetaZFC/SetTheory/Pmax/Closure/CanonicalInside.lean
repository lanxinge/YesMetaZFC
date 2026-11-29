import YesMetaZFC.SetTheory.Pmax.Closure.CanonicalFunction
import YesMetaZFC.SetTheory.Pmax.Hull.TransitiveKP
import YesMetaZFC.Model.Forcing.Ground.Collapse
import YesMetaZFC.Model.SetTheory.Internal.RealTrace

/-! # 从传递工作行读出规范序型和回归图 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "K₀" => ZF.modelsKP Z
local notation "I" => kp_pair_l K₀

theorem cl_inside_ordinal_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (a : (smdl_structure_l I (R := R) src.1.2.1).Domain) :
    (smdl_structure_l I (R := R) src.1.2.1).IsOrdinal a ↔ M.IsOrdinal a.val := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env L 1 := ⟨fun _ => a,fun _ => a⟩
  exact (KP.ord0_sat_l K ρ .newest).symm.trans
    ((smem_delta_image_l I src tr (KP.ord0_delta_l _) ρ).trans (KP.ord0_sat_l K₀ (image_env_l Subtype.val ρ) .newest))

theorem cl_slice_image_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    {i β p A S θ F : (smdl_structure_l I (R := R) src.1.2.1).Domain} :
    Cl_slice0_d i β p A S θ F ↔ Cl_slice0_d i.val β.val p.val A.val S.val θ.val F.val := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env L 7 := ⟨fun j => [i,β,p,A,S,θ,F].get j,fun _ => p⟩
  exact (cl_slice0_sat_l K ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)).symm.trans
    ((smem_delta_image_l I src tr (cl_slice0_delta_l ..) ρ).trans (cl_slice0_sat_l K₀
      (image_env_l Subtype.val ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6)))

/-- 同一传递工作行造出的规范函数，其各取值在背景中仍是原来截面的序型。 -/
theorem cl_canonical_inside_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)) {κ β p : M.Domain}
    (kX : M.mem κ X) (bX : M.mem β X) (pX : M.mem p X) (o : M.IsOrdinal β) :
    ∃ f, M.mem f X ∧ Fn0_d κ X f ∧ ∀ i θ, Rd_entry_d i θ f ↔ M.mem i κ ∧ Cl_otp_d i β p θ := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : (L).Domain := ⟨κ,kX⟩
  let b : (L).Domain := ⟨β,bX⟩
  let p₀ : (L).Domain := ⟨p,pX⟩
  let e : (L).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have entry := image_entry_iff_l e ei full (KP.exists_pair K) Z.1
  have mem (a b : (L).Domain) := smem_member_l I src.1 src.2 a b
  have ob := (cl_inside_ordinal_l Z src tr K b).mpr o
  obtain ⟨f,fn,rows⟩ := cl_canonical_exists_l K sep (κ := k) (p := p₀) ob
  have owned {i θ} (it : Rd_entry_d i θ f.val) := rd_entry_transitive_l tr f.property it
  have direct i θ (it : Rd_entry_d i θ f.val) : M.mem i κ ∧ Cl_otp_d i β p θ := by
    let a : (L).Domain := ⟨i,(owned it).1⟩
    let y : (L).Domain := ⟨θ,(owned it).2⟩
    obtain ⟨ik,A,S,F,h⟩ := (rows a y).mp ((entry a y f).mpr it)
    exact ⟨(mem a k).mp ik,A.val,S.val,F.val,(cl_slice_image_l Z src tr K).mp h⟩
  have total i (ik : M.mem i κ) : ∃ θ, M.mem θ X ∧ Rd_entry_d i θ f.val := by
    let a : (L).Domain := ⟨i,tr κ kX i ik⟩
    obtain ⟨A,S,y,F,h⟩ := cl_slice_exists_l K sep (i := a) (p := p₀) ob
    exact ⟨y.val,y.property,(entry a y f).mp ((rows a y).mpr ⟨(mem a k).mpr ik,A,S,F,h⟩)⟩
  have unique i x y (hx : Cl_otp_d i β p x) (hy : Cl_otp_d i β p y) : x = y := by
    obtain ⟨A,S,F,h⟩ := hx
    obtain ⟨B,T,G,g⟩ := hy
    exact cl_slice_unique_l K₀ (ZF.separates_l Z) h g
  refine ⟨f.val,f.property,⟨?_,total,fun i _ x _ y _ ix iy =>
    unique i x y (direct i x ix).2 (direct i y iy).2⟩,fun i θ => ⟨direct i θ,?_⟩⟩
  · intro t tf
    obtain ⟨q,qf,rfl⟩ := (full f t).mp tf
    obtain ⟨a,b,ab⟩ := fn.1 q qf
    have tag := image_kpair_l e full ab
    have de := direct a.val b.val ⟨q.val,tag,tf⟩
    exact ⟨a.val,de.1,b.val,b.property,tag⟩
  · rintro ⟨ik,h⟩
    obtain ⟨y,_,iy⟩ := total i ik
    exact unique i y θ (direct i y iy).2 h ▸ iy

/-- 在容纳 h 与正集 C 的工作行内构造正规性所需的回归图。 -/
theorem cl_regressive_inside_l {c X R : M.Domain} (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (K : (smdl_structure_l I (R := R) src.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) src.1.2.1)) {κ β p h C : M.Domain}
    (kX : M.mem κ X) (bX : M.mem β X) (pX : M.mem p X) (hX : M.mem h X) (cX : M.mem C X)
    (ok : M.IsOrdinal κ) (ob : M.IsOrdinal β) (cκ : M.MemberSubset C κ)
    (pf : M.IsSetFunction I p) (hf : M.IsSetFunction I h)
    (lt : ∀ i, M.mem i C → ∃ t θ, Rd_entry_d i t h ∧ Cl_otp_d i β p θ ∧ M.mem t θ) :
    ∃ r, M.mem r X ∧ Fn0_d C κ r ∧ (∀ i n, Rd_entry_d i n r → M.mem n i) ∧
      ∀ i n t a, Rd_entry_d i n r → Rd_entry_d i t h → Rd_entry_d n a p →
        ∃ A S θ F, Cl_slice0_d i β p A S θ F ∧ Rd_entry_d a t F := by
  let L := smdl_structure_l I (R := R) src.1.2.1
  let k : (L).Domain := ⟨κ,kX⟩
  let b : (L).Domain := ⟨β,bX⟩
  let p₀ : (L).Domain := ⟨p,pX⟩
  let h₀ : (L).Domain := ⟨h,hX⟩
  let C₀ : (L).Domain := ⟨C,cX⟩
  let e : (L).Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have full := smem_full_l I src tr
  have entry := image_entry_iff_l e ei full (KP.exists_pair K) Z.1
  have mem (a b : (L).Domain) := smem_member_l I src.1 src.2 a b
  have fn (f : (L).Domain) (ff : M.IsSetFunction I f.val) : (L).IsSetFunction (kp_pair_l K) f := by
    refine ⟨?_,fun i x y ix iy => ei (ff.2 i.val x.val y.val ((entry i x f).mp ix) ((entry i y f).mp iy))⟩
    intro q qf
    obtain ⟨a,b,tag⟩ := ff.1 q.val ((mem q f).mp qf)
    have ab := tag.mem_l M tr q.property
    let a₀ : (L).Domain := ⟨a,ab.1⟩
    let b₀ : (L).Domain := ⟨b,ab.2⟩
    let ρ : Env L 3 := ⟨fun j => [q,a₀,b₀].get j,fun _ => q⟩
    exact ⟨a₀,b₀,(kpair0_sat_l K.1 ρ (.bound 0) (.bound 1) (.bound 2)).mp
      ((smem_delta_image_l I src tr (kpair0_delta_l ..) ρ).mpr
        ((kpair0_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)).mpr tag))⟩
  have ord := cl_inside_ordinal_l Z src tr K
  have ok' := (ord k).mpr ok
  have ob' := (ord b).mpr ob
  obtain ⟨r,rf,reg,read⟩ := cl_regressive_exists_l K sep ok' ob' (C := C₀)
    (fun i iC => (mem i k).mpr (cκ i.val ((mem i C₀).mp iC))) (fn p₀ pf) (fn h₀ hf) (by
      intro i iC
      obtain ⟨t,θ,it,⟨A,S,F,sc⟩,tθ⟩ := lt i.val ((mem i C₀).mp iC)
      let t₀ : (L).Domain := ⟨t,(rd_entry_transitive_l tr hX it).2⟩
      obtain ⟨A',S',θ',F',sc'⟩ := cl_slice_exists_l K sep (i := i) (p := p₀) ob'
      have eq := cl_slice_unique_l K₀ (ZF.separates_l Z) sc ((cl_slice_image_l Z src tr K).mp sc')
      exact ⟨t₀,θ',(entry i t₀ h₀).mpr it,⟨A',S',F',sc'⟩,(mem t₀ θ').mpr (eq ▸ tθ)⟩)
  have f := fn0_of_function_l K₀ (image_function_l e ei full (fn0_function_l K rf))
  refine ⟨r.val,r.property,f,?_,?_⟩
  · intro i n ir
    let i₀ : (L).Domain := ⟨i,tr C cX i (f.bound_l ir).1⟩
    let n₀ : (L).Domain := ⟨n,tr κ kX n (f.bound_l ir).2⟩
    exact (mem n₀ i₀).mp (reg i₀ n₀ ((entry i₀ n₀ r).mpr ir))
  · intro i n t a ir it na
    let i₀ : (L).Domain := ⟨i,tr C cX i (f.bound_l ir).1⟩
    let n₀ : (L).Domain := ⟨n,tr κ kX n (f.bound_l ir).2⟩
    let t₀ : (L).Domain := ⟨t,(rd_entry_transitive_l tr hX it).2⟩
    let a₀ : (L).Domain := ⟨a,(rd_entry_transitive_l tr pX na).2⟩
    obtain ⟨A,S,θ,F,s,at₀⟩ := read i₀ n₀ t₀ a₀ ((entry i₀ n₀ r).mpr ir) ((entry i₀ t₀ h₀).mpr it) ((entry n₀ a₀ p₀).mpr na)
    exact ⟨A.val,S.val,θ.val,F.val,(cl_slice_image_l Z src tr K).mp s,(entry a₀ t₀ F).mp at₀⟩

end YesMetaZFC.SetTheory.Pmax
