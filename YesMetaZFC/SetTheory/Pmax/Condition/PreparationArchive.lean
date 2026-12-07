import YesMetaZFC.SetTheory.Pmax.Condition.CollapseHistory
import YesMetaZFC.SetTheory.Pmax.Condition.PreparationGeneric
import YesMetaZFC.SetTheory.Ideal.WeakSubsetImage
import YesMetaZFC.SetTheory.Ideal.WeakExtensionRange
import YesMetaZFC.SetTheory.Ideal.WeakNS

/-! # 实际准备扩张中的原历史档案 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal Ideal Model.Forcing Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "kp" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kp

/-- 原壳的检查名在同一准备滤子下进入两次实际求值。
    小扩张中已有完整档案，其元组、全部有界检查和末端记录在大扩张中取同一个值。 -/
theorem co_preparation_archive_l {ω χ H a D C K N c d R S f Q T p q U : M.Domain} {v : Fin 29 → M.Domain}
    (hw : M.IsOmega ω) (lim : M.IsLimitOrdinal χ) (hC : H_d I χ C)
    (outer : Smem_d I a H D) (trH : M.TransitiveSet H)
    (small : Smem_d I c K R) (big : Smem_d I d N S) (trK : M.TransitiveSet K) (trN : M.TransitiveSet N)
    (map : Smap_d I ω d a N H f) (kC : Rd_entry_d K C f) (wf : _root_.WellFounded M.mem)
    (kK : (smdl_structure_l I (R := R) small.1.2.1).Models KP)
    (kN : (smdl_structure_l I (R := S) big.1.2.1).Models KP)
    (sep : Sep_schema_d (smdl_structure_l I (R := R) small.1.2.1))
    (powerK : ∀ X, ∃ P, (smdl_structure_l I (R := R) small.1.2.1).IsPowerSetOf P X)
    (sepN : Sep_schema_d (smdl_structure_l I (R := S) big.1.2.1))
    (power : ∀ X, ∃ P, (smdl_structure_l I (R := S) big.1.2.1).IsPowerSetOf P X)
    (qK : M.mem Q K) (tK : M.mem T K)
    (O : Cond_order_d M Q T Q) (pq : M.mem p Q) (pu : M.mem p U)
    (gK : Generic_d (smdl_structure_l I (R := R) small.1.2.1) ⟨Q,qK⟩ ⟨T,tK⟩ ⟨Q,qK⟩ (fun x => M.mem x.val U))
    (gN : let sub := trN K (map.1.1.input_mem_of_pairMember kC)
      Generic_d (smdl_structure_l I (R := S) big.1.2.1) ⟨Q,sub Q qK⟩ ⟨T,sub T tK⟩ ⟨Q,sub Q qK⟩
        (fun x => M.mem x.val U))
    (old : M.mem q K) (inside : ∀ i, M.mem (v i) K)
    (code : Rt_tuple_d v q) (history : Co_c1_cert0_d kp v) :
    let L := smdl_structure_l I (R := R) small.1.2.1
    let V := smdl_structure_l I (R := S) big.1.2.1
    let sub := trN K (map.1.1.input_mem_of_pairMember kC)
    let wL : _root_.WellFounded L.mem := Subrelation.wf
      (fun h => (smem_member_l I small.1 small.2 _ _).mp h) (InvImage.wf Subtype.val wf)
    let wV : _root_.WellFounded V.mem := Subrelation.wf
      (fun h => (smem_member_l I big.1 big.2 _ _).mp h) (InvImage.wf Subtype.val wf)
    let E := ext_structure_l (il_weak_names_l kK wL ⟨Q,qK⟩) (fun x => M.mem x.val U)
    let F := ext_structure_l (il_weak_names_l kN wV ⟨Q,sub Q qK⟩) (fun x => M.mem x.val U)
    ∃ (e : L.Domain → E.Domain) (k : E.Domain → F.Domain),
      Function.Injective e ∧ (∀ a x, E.mem x (e a) ↔ ∃ b, L.mem b a ∧ e b = x) ∧
      Function.Injective k ∧ (∀ a x, F.mem x (k a) ↔ ∃ b, E.mem b a ∧ k b = x) ∧
      (∀ a, (k a).val = a.val) ∧
      (∀ a, (e a).val = ground_map_l M wf a.val) ∧
      (∀ a X, F.MemberSubset X (k a) → ∃ Y, k Y = X) ∧
      (∀ b X, Oc_stationary_d (e b) X ↔ Oc_stationary_d (k (e b)) (k X)) ∧
      (∃ t : V.Domain, ∃ D₀ : F.Domain,
        Ng_name_d V ⟨Q,sub Q qK⟩ ⟨K,map.1.1.input_mem_of_pairMember kC⟩ t ∧
        Val_d V ⟨Q,sub Q qK⟩ (fun x => M.mem x.val U) t D₀.val ∧
        F.TransitiveSet D₀ ∧ ∀ x, F.mem x D₀ ↔ ∃ a, k a = x) ∧
      let w : Fin 29 → E.Domain := fun i => e ⟨v i,inside i⟩
      let t : Fin 29 → Term 29 := fun i => .bound i
      Rt_tuple_d w (e ⟨q,old⟩) ∧ Rt_tuple_d (k ∘ w) (k (e ⟨q,old⟩)) ∧
      Formula.satisfies (⟨w,fun _ => w 0⟩ : Env E 29) (co_c1_cert0_m t) ∧
      Formula.satisfies (⟨k ∘ w,fun _ => k (w 0)⟩ : Env F 29) (co_c1_cert0_m t) ∧
      Co_c1_last0_d w ∧ Co_c1_last0_d (k ∘ w) ∧
      ∃ J, Ns_ideal_d (w 18) J ∧ Ns_ideal_d (k (w 18)) (k J) := by
  dsimp only
  let sub := trN K (map.1.1.input_mem_of_pairMember kC)
  let L := smdl_structure_l I (R := R) small.1.2.1
  let V := smdl_structure_l I (R := S) big.1.2.1
  let wL : _root_.WellFounded L.mem := Subrelation.wf
    (fun h => (smem_member_l I small.1 small.2 _ _).mp h) (InvImage.wf Subtype.val wf)
  let wV : _root_.WellFounded V.mem := Subrelation.wf
    (fun h => (smem_member_l I big.1 big.2 _ _).mp h) (InvImage.wf Subtype.val wf)
  let j (x : L.Domain) : V.Domain := ⟨x.val,sub x.val x.property⟩
  let G (x : V.Domain) := M.mem x.val U
  let W := il_weak_names_l kK wL ⟨Q,qK⟩
  let A := il_weak_names_l kN wV (j ⟨Q,qK⟩)
  let E := ext_structure_l W (G ∘ j)
  let F := ext_structure_l A G
  have ji : Function.Injective j := fun _ _ h => Subtype.ext (congrArg (fun x : V.Domain => x.val) h)
  have jf (a : L.Domain) (x : V.Domain) : V.mem x (j a) ↔ ∃ b, L.mem b a ∧ j b = x := by
    refine (smem_member_l I big.1 big.2 x (j a)).trans ⟨fun h => ?_,?_⟩
    · let b : L.Domain := ⟨x.val,trK a.val a.property x.val h⟩
      exact ⟨b,(smem_member_l I small.1 small.2 b a).mpr h,Subtype.ext rfl⟩
    · rintro ⟨b,h,rfl⟩
      exact (smem_member_l I small.1 small.2 b a).mp h
  let b : L.Domain := ⟨p,trK Q qK p pq⟩
  have bQ := (smem_member_l I small.1 small.2 b ⟨Q,qK⟩).mpr pq
  obtain_dep ⟨e,ev,ei,ef⟩ := il_weak_ground_image_l kK sep wL (U := G ∘ j) bQ pu
  obtain_dep ⟨k,ki,kf,kv⟩ := il_weak_extension_image_l kK kN wL wV j ji jf ⟨Q,qK⟩ G
  have down (a : L.Domain) (X : V.Domain) (h : V.MemberSubset X (j a)) : ∃ Y, j Y = X := by
    have xs := mh_hereditary_subsets_l Z hw lim hC outer trH big trN map kC a.val a.property X.val X.property
      (fun z hz => by
        let y : V.Domain := ⟨z,trN X.val X.property z hz⟩
        exact (smem_member_l I big.1 big.2 y (j a)).mp (h y ((smem_member_l I big.1 big.2 y X).mpr hz)))
    exact ⟨⟨X.val,xs⟩,Subtype.ext rfl⟩
  have o := co_cond_order_native_l Z trN big kN (sub Q qK) (sub T tK) (sub Q qK) O
  have cover (a : E.Domain) (X : F.Domain) (h : F.MemberSubset X (k a)) : ∃ Y, k Y = X := by
    have subset y (hy : y ∈ X.val) : y ∈ a.val := (kv a) ▸
      h ⟨y,ext_transitive_l A G X.property hy⟩ hy
    obtain_dep ⟨Y,hY⟩ := il_weak_named_subset_extension_l kK kN sepN wL wV j ji jf down
      (B := ⟨Q,qK⟩) (R := ⟨T,tK⟩) (z := ⟨Q,qK⟩) o gN a X subset
    exact ⟨Y,Subtype.ext ((kv Y).trans hY)⟩
  let cK : V.Domain := ⟨K,map.1.1.input_mem_of_pairMember kC⟩
  have cRange (a : V.Domain) : V.mem a cK ↔ ∃ b, j b = a :=
    (smem_member_l I big.1 big.2 a cK).trans ⟨fun h => ⟨⟨a.val,h⟩,Subtype.ext rfl⟩,
      fun ⟨b,h⟩ => congrArg Subtype.val h ▸ b.property⟩
  obtain_dep ⟨t₀,D₀,tn,tD,range⟩ := il_weak_extension_range_l kK kN sepN wL wV j ji jf down cK cRange
    (B := ⟨Q,qK⟩) (b := j b) (G := G) (gN.proper (j b) pu).1 pu
  have dRange (x : F.Domain) : F.mem x D₀ ↔ ∃ a, k a = x := (range x).trans
    (exists_congr fun a => ⟨fun h => Subtype.ext ((kv a).trans h),fun h => (kv a).symm.trans (congrArg Subtype.val h)⟩)
  have dTrans : F.TransitiveSet D₀ := by
    intro x hx y hy
    obtain ⟨a,rfl⟩ := (dRange x).mp hx
    obtain ⟨b,_,rfl⟩ := (kf a y).mp hy
    exact (dRange _).mpr ⟨b,rfl⟩
  have club (a C : E.Domain) : Oc_club_d a C ↔ Oc_club_d (k a) (k C) := by
    let ρ : Env E 2 := ⟨Fin.cases a (fun _ => C),fun _ => a⟩
    exact (oc_club_sat_l ρ (.bound 0) (.bound 1)).symm.trans
      ((delta0_image_l k ki kf (oc_club_delta_l (.bound 0) (.bound 1)) ρ).trans
        (oc_club_sat_l (image_env_l k ρ) (.bound 0) (.bound 1)))
  have stat (a : L.Domain) (X : E.Domain) : Oc_stationary_d (e a) X ↔ Oc_stationary_d (k (e a)) (k X) := by
    have mem {p q} : F.mem (k p) (k q) ↔ E.mem p q := image_member_l k ki kf
    constructor
    · intro h
      refine ⟨fun x hx => ?_,fun C hC => ?_⟩
      · obtain ⟨y,hy,rfl⟩ := (kf X x).mp hx
        exact mem.mpr (h.1 y hy)
      · obtain ⟨D,rfl⟩ := cover (e a) C hC.1.1
        obtain_dep ⟨y,yx,yd⟩ := h.2 D ((club (e a) D).mpr hC)
        exact ⟨k y,mem.mpr yx,mem.mpr yd⟩
    · intro h
      refine ⟨fun x hx => mem.mp (h.1 (k x) (mem.mpr hx)),fun D hD => ?_⟩
      obtain_dep ⟨y,yx,yd⟩ := h.2 (k D) ((club (e a) D).mp hD)
      obtain ⟨x,hx,rfl⟩ := (kf X y).mp yx
      exact ⟨x,hx,mem.mp yd⟩
  let a : L.Domain → M.Domain := Subtype.val
  have ai : Function.Injective a := fun _ _ h => Subtype.ext h
  have af := smem_full_l I small trK
  have pull {n} {φ : Formula 1 n} (δ : φ.IsDelta0) (ρ : Env L n)
      (h : Formula.satisfies (image_env_l a ρ) φ) :
      Formula.satisfies (image_env_l e ρ) φ ∧
        Formula.satisfies (image_env_l k (image_env_l e ρ)) φ := by
    have hE := (delta0_image_l e ei ef δ ρ).mp ((delta0_image_l a ai af δ ρ).mpr h)
    exact ⟨hE,(delta0_image_l k ki kf δ (image_env_l e ρ)).mp hE⟩
  let x : Fin 29 → L.Domain := fun i => ⟨v i,inside i⟩
  let y : L.Domain := ⟨q,old⟩
  let ρ : Env L 29 := ⟨x,fun _ => x 0⟩
  let t : Fin 29 → Term 29 := fun i => .bound i
  have h := pull (co_c1_cert0_delta_l t) ρ ((co_c1_cert0_sat_l kp (image_env_l a ρ) t).mpr history)
  have hL := pull (co_c1_last0_delta_l t) ρ ((co_c1_last0_sat_l Z.1 (image_env_l a ρ) t).mpr history.2)
  let η := ρ.push y
  let s : Fin 29 → Term 30 := fun i => .bound i.succ
  have hT := pull (rt_tuple0_delta_l s (.bound 0)) η
    ((rt_tuple0_sat_l Z.1 (image_env_l a η) s (.bound 0)).mpr code)
  have oK := co_cond_order_native_l Z trK small kK qK tK qK O
  obtain_dep ⟨J,jJ⟩ := il_weak_ns_l kK sep powerK wL (p := b) oK gK pu (e (x 18)) (ev (x 18))
  have value := (kv (e (x 18))).trans ((ev (x 18)).trans (weak_ground_value_image_l wL wV j jf (x 18)))
  obtain_dep ⟨J',jJ'⟩ := il_weak_ns_l kN sepN power wV (p := j b) o gN pu (k (e (x 18))) value
  have same := il_ns_image_l k ki kf (ext_extensional_l A G) (cover (e (x 18))) (stat (x 18)) jJ jJ'
  refine_pack ⟨e,k,ei,ef,ki,kf,kv,fun a₀ => (ev a₀).trans (weak_ground_value_image_l wL wf a af a₀),
    cover,stat,⟨t₀,D₀,tn,tD,dTrans,dRange⟩,?_,?_,h.1,h.2,?_,?_,J,jJ,same.symm ▸ jJ'⟩
  · exact (rt_tuple0_sat_l (ext_extensional_l W (G ∘ j)) (image_env_l e η) s (.bound 0)).mp hT.1
  · exact (rt_tuple0_sat_l (ext_extensional_l A G) (image_env_l k (image_env_l e η)) s (.bound 0)).mp hT.2
  · exact (co_c1_last0_sat_l (ext_extensional_l W (G ∘ j)) (image_env_l e ρ) t).mp hL.1
  · exact (co_c1_last0_sat_l (ext_extensional_l A G) (image_env_l k (image_env_l e ρ)) t).mp hL.2

end YesMetaZFC.SetTheory.Pmax
