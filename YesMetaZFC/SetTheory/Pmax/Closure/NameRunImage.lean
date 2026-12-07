import YesMetaZFC.SetTheory.Pmax.Closure.NameRunFrames

/-! # 原生名称运行判据的实际集合读法 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Model.Forcing.Internal
universe u v
variable {M : Structure.{u}} {W : Structure.{v}} (K : M.Models KP) (k : W.Models KP)
  (e : W.Domain → M.Domain) (ei : Function.Injective e)
  (full : ∀ a y, M.mem y (e a) ↔ ∃ x, W.mem x a ∧ e x = y)
include K k ei full

theorem cl_name_coords_image_l {ω p D J a κ : W.Domain} :
    Cl_name_coords_d ω p D J a κ ↔ Cl_name_coords_d (e ω) (e p) (e D) (e J) (e a) (e κ) := by
  let ρ : Env W 6 := ⟨fun i => [ω,p,D,J,a,κ].get i,fun _ => p⟩
  exact (cl_name_coords_sat_l k ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((delta0_image_l e ei full (cl_name_coords_delta_l ..) ρ).trans
      (cl_name_coords_sat_l K (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)))

theorem cl_name_enum_image_l {ω D κ J T f : W.Domain} :
    Cl_name_enum_d ω D κ J T f ↔ Cl_name_enum_d (e ω) (e D) (e κ) (e J) (e T) (e f) := by
  let ρ : Env W 6 := ⟨fun i => [ω,D,κ,J,T,f].get i,fun _ => f⟩
  exact (cl_name_enum_sat_l k.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)).symm.trans
    ((delta0_image_l e ei full (cl_name_enum_delta_l ..) ρ).trans
      (cl_name_enum_sat_l K.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5)))

theorem cl_name_read_image_l {F i p a : W.Domain} :
    Cl_name_read_d F i p a ↔ Cl_name_read_d (e F) (e i) (e p) (e a) := by
  have entry := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  constructor
  · rintro ⟨r,ir,tag⟩
    exact ⟨e r,(entry i r F).mp ir,image_kpair_l e full tag⟩
  · rintro ⟨r,ir,tag⟩
    obtain_dep ⟨i',r',ir',ii,rfl⟩ := cl_image_entry_pull_l K k e ei full ir
    exact ⟨r',ei ii ▸ ir',(image_kpair_iff_l k K.1 e ei full).mpr tag⟩

theorem cl_name_request_image_l {ω S F δ i p a : W.Domain} :
    Cl_name_tape_request_d ω S F δ i p a ↔ Cl_name_tape_request_d (e ω) (e S) (e F) (e δ) (e i) (e p) (e a) := by
  have mem {x y} := image_member_l e ei full (a := x) (b := y)
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  have pull {G : W.Domain} {x y : M.Domain} (edge : Rd_entry_d x y (e G)) :=
    cl_image_entry_pull_l K k e ei full edge
  constructor
  · rintro ⟨n,nw,t,U,f,tag,tU,dU,ip,na⟩
    exact_pack ⟨e n,mem.mpr nw,e t,e U,e f,image_kpair_l e full tag,(rd t U S).mp tU,mem.mpr dU,
      (cl_name_read_image_l K k e ei full).mp ip,(rd n a f).mp na⟩
  · rintro ⟨n,nw,t,U,f,tag,tU,dU,⟨r,ir,rp⟩,na⟩
    obtain ⟨n,nw',rfl⟩ := (full ω n).mp nw
    obtain_dep ⟨t,U,tU',rfl,rfl⟩ := pull tU
    obtain_dep ⟨i',r,ir',ii,rfl⟩ := pull ir
    obtain_dep ⟨p',f,rpF,pp,rfl⟩ := image_kpair_pull_l k K.1 e ei full rp
    exact_pack ⟨n,nw',t,U,f,(image_kpair_iff_l k K.1 e ei full).mpr tag,tU',mem.mp dU,
      ⟨r,ei ii ▸ ir',ei pp ▸ rpF⟩,(rd n a f).mpr na⟩

/-- 极限命中的档案全部位于候选条件内。它的最后一个值由实际根箭头约束。 -/
theorem cl_name_hit_image_l {ω z δ D J a κ p b : W.Domain} (tr : M.TransitiveSet (e D)) :
    Cl_name_hit_d ω z δ D J a κ p b ↔ Cl_name_hit_d (e ω) (e z) (e δ) (e D) (e J) (e a) (e κ) (e p) (e b) := by
  have mem {x y} := image_member_l e ei full (a := x) (b := y)
  have rd := image_entry_iff_l e ei full (KP.exists_pair k) K.1
  constructor
  · rintro ⟨w,own,record,eq,y,by',dy⟩
    exact_pack ⟨fun i => e (w i),fun i => mem.mpr (own i),(cl_limit_record_image_l K k e ei full).mp record,
      congrArg e eq,e y,(rd b y (w 14)).mp by',mem.mpr dy⟩
  · classical
    rintro ⟨v,own,record,eq,y,by',dy⟩
    have member i := (full D (v i)).mp (own i)
    let w i := Classical.choose (member i)
    have hw i := (Classical.choose_spec (member i)).1
    have hv i := (Classical.choose_spec (member i)).2
    have eqv : (fun i => e (w i)) = v := funext hv
    have my := (rd_entry_transitive_l tr (own 14) by').2
    obtain ⟨a',_,rfl⟩ := (full D y).mp my
    exact_pack ⟨w,hw,(cl_limit_record_image_l K k e ei full).mpr (eqv.symm ▸ record),
      ei ((hv 18).trans eq),a',(rd b a' (w 14)).mpr ((hv 14).symm ▸ by'),mem.mp dy⟩

omit K k ei full

variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

include Z in
theorem cl_name_coords_identify_l {ω Ω z p D J a κ : M.Domain} (P : Co_pmax_condition_d Z ω Ω z p)
    (coords : Cl_name_coords_d ω p D J a κ) :
    D = P.D ∧ J = P.J.val ∧ a = P.a.val ∧ κ = P.k.val := by
  have same := rt_tuple_inj_l coords.1 P.code
  have d : D = P.D := congrFun same 0
  have h : Cl_upper_height_d P.D ω κ := d ▸ coords.2
  exact ⟨d,congrFun same 1,congrFun same 2,cl_upper_height_unique_l Z h (cl_condition_height_l Z P)⟩

/-- 由原始读数公式得到同一准备行 HC 的相同位。 -/
theorem cl_name_truth_image_l {D c R : M.Domain}
    (src : Smem_d I c D R) (tr : M.TransitiveSet D)
    (K₀ : (smdl_structure_l I (R := R) src.1.2.1).Models KP) :
    let L := smdl_structure_l I (R := R) src.1.2.1
    ∀ ω A z f g p b t : L.Domain,
      (Kh_truth_d A (Kh_counted_d ω) co_name_stage_form_l (fun j => [ω,z,f,g,p,b,t].get j)) ↔
      (Kh_truth_d A.val (Kh_counted_in_d D ω.val) co_name_stage_form_l
        (fun j => [ω.val,z.val,f.val,g.val,p.val,b.val,t.val].get j)) := by
  dsimp only
  intro ω A z f g p b t
  let L := smdl_structure_l I (R := R) src.1.2.1
  let ρ : Env L 8 := ⟨fun i => [ω,A,z,f,g,p,b,t].get i,fun _ => p⟩
  let v : Fin 7 → Term 8 := fun i => [Term.bound 0,.bound 2,.bound 3,.bound 4,.bound 5,.bound 6,.bound 7].get i
  have ev : (fun j => ((v j).eval ρ).val) = (fun j : Fin 7 => [ω.val,z.val,f.val,g.val,p.val,b.val,t.val].get j) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl
      (Fin.cases rfl (fun i => i.elim0))))))))
  have read := co_name_stage_form_l.native_sat_l Z src tr ρ v (.bound 0) (.bound 1)
  rw [ev] at read
  exact (cl_name_bit_sat_l K₀.1 ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7)).symm.trans read

end YesMetaZFC.SetTheory.Pmax
