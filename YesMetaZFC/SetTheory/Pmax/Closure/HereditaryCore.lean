import YesMetaZFC.SetTheory.Pmax.Closure.HereditaryDecode
import YesMetaZFC.Model.SetTheory.Relations.CollectCode

/-! # 同一个原始行内全部遗传可数域的共同坍塌 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}}

set_predicate Cl_hc_element_d / cl_hc_element_m (x ω) in M using (Extensional M) :=
  ⟪∃ A, x ∈ A ∧ Formula.satisfies_isTransitive_iff(A) ∧ ∃ f, Co_inj0_d(A,ω,f)⟫

variable (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 原始行中的实际 HC 截面。小截面的原坍塌图逐点限制自同一个大坍塌图。 -/
structure Cl_hc_core_d {W R : M.Domain} (ne : ∃ x, M.mem x W)
    (ω : (smdl_structure_l I (R := R) ne).Domain) (H Y e : M.Domain) : Prop where
  read : ∀ x, M.mem x H ↔ ∃ hx : M.mem x W, Cl_hc_element_d (M := smdl_structure_l I (R := R) ne) ⟨x,hx⟩ ω
  initial : Cl_initial_d H W R
  iso : Wc_iso_d H R Y e
  keeps : ∀ A V f, Cl_initial_d A W R → M.MemberSubset A H → Wc_iso_d A R V f →
    ∀ a x, Rd_entry_d a x f → Rd_entry_d a x e

/-- 把所有已知可坍塌的成员初段一次拼合。只用背景分离与原始行外延性。 -/
theorem cl_hc_core_l {W R : M.Domain} (ne : ∃ x, M.mem x W)
    (ext : Extensional (smdl_structure_l I (R := R) ne))
    (ω : (smdl_structure_l I (R := R) ne).Domain)
    (small : ∀ A : (smdl_structure_l I (R := R) ne).Domain,
      (smdl_structure_l I (R := R) ne).TransitiveSet A → (∃ f, Co_inj0_d A ω f) →
        ∃ D Y e, (∀ x, M.mem x D ↔ M.mem x W ∧ Rd_entry_d x A.val R) ∧
          Cl_initial_d D W R ∧ Wc_iso_d D R Y e) :
    ∃ H Y e, Cl_hc_core_d Z ne ω H Y e := by
  let S := smdl_structure_l I (R := R) ne
  let φ := cl_hc_element_m (.bound (0 : Fin 2)) (.bound 1)
  have closed := cl_hc_element_m_freeClosed (.bound (0 : Fin 2)) (.bound 1) rfl rfl
  let t : Fin 2 → Term 4 := Fin.cases .newest (fun _ => .bound 1)
  let ψ : UnarySchema 3 := {
    code := closedₛ[rr_rel_closed_l kpair_convention_l φ closed _ _ _ rfl rfl (Fin.cases rfl (fun _ => rfl))] rr_rel_m kpair_convention_l φ (.bound 2) (.bound 3) t }
  let ρ : Env M 3 := ⟨fun j => [ω.val,W,R].get j,fun _ => W⟩
  obtain_dep ⟨H,hH⟩ := ZF.separation_exists_d Z ψ ρ W
  have read x : M.mem x H ↔ ∃ hx : M.mem x W, Cl_hc_element_d (M := S) ⟨x,hx⟩ ω := by
    have transfer (hx : M.mem x W) : ψ.denote ρ x ↔ Cl_hc_element_d (M := S) ⟨x,hx⟩ ω := by
      let η : Env S 2 := ⟨Fin.cases ⟨x,hx⟩ (fun _ => ω),fun _ => ω⟩
      apply (UnarySchema.read_open _ _ ρ x).trans
      exact (rr_rel_sat_l I ne φ closed η (ρ.push x) (.bound 2) (.bound 3) t rfl rfl
        (Fin.cases rfl (fun _ => rfl))).trans (cl_hc_element_sat_l ext η (.bound 0) (.bound 1))
    exact ⟨fun h => let hx := ((hH x).mp h).1; ⟨hx,(transfer hx).mp ((hH x).mp h).2⟩,
      fun ⟨hx,h⟩ => (hH x).mpr ⟨hx,(transfer hx).mpr h⟩⟩
  have sub : M.MemberSubset H W := fun x hx => ((read x).mp hx).1
  have down : Cl_initial_d H W R := ⟨sub,fun x xH y yW yx => by
    obtain_dep ⟨xW,A,xa,tr,f,hf⟩ := (read x).mp xH
    exact (read y).mpr ⟨yW,A,tr ⟨x,xW⟩ xa ⟨y,yW⟩ yx,tr,f,hf⟩⟩
  have wf := cl_initial_wf_l K (D := H) (T := R) fun x xH => by
    obtain_dep ⟨xW,A,xa,tr,f,hf⟩ := (read x).mp xH
    obtain_dep ⟨D,V,e,rd,initial,iso⟩ := small A tr ⟨f,hf⟩
    refine ⟨D,(rd x).mpr ⟨xW,xa⟩,⟨fun y yD => ?_,fun z zD y yH yz =>
      initial.2 z zD y (sub y yH) yz⟩,iso.well_founded_l K⟩
    obtain_dep ⟨yW,ya⟩ := (rd y).mp yD
    exact (read y).mpr ⟨yW,A,ya,tr,f,hf⟩
  have ex : Wc_ext_d H R := by
    intro x xH y yH eq
    exact congrArg Subtype.val (ext.eq_of_same_members (⟨x,sub x xH⟩ : S.Domain) ⟨y,sub y yH⟩ fun s =>
      ⟨fun sx => (eq s.val (down.2 x xH s.val s.property sx)).mp sx,
       fun sy => (eq s.val (down.2 y yH s.val s.property sy)).mpr sy⟩)
  obtain_dep ⟨Y,e,iso⟩ := wc_iso_exists_l K (ZF.separates_l Z) wf ex
  refine_pack ⟨H,Y,e,read,down,iso,fun A V f initial nested old a x ax => ?_⟩
  obtain_dep ⟨y,_,ay⟩ := iso.function.2.1 a (nested a (old.function.bound_l ax).1)
  have xy := cl_initial_rank_l K (ZF.separates_l Z) nested
    (fun b bA c cH cb => initial.2 b bA c (sub c cH) cb) (fun _ _ _ _ => Iff.rfl) old iso ax ay
  exact xy.symm ▸ ay

/-- 同一初段内的任意参数共同解码。有界证书在原始行与背景实际集合间双向保持。 -/
theorem cl_initial_collapse_delta_l {H W R Y e : M.Domain} (ne : ∃ x, M.mem x W)
    (nh : ∃ x, M.mem x H) (init : Cl_initial_d H W R) (iso : Wc_iso_d H R Y e)
    {n} (φ : Formula 1 n) (cl : φ.FreeClosed) (delta : φ.IsDelta0)
    (ρ : Env (smdl_structure_l I (R := R) ne) n) (η : Env M n)
    (image : ∀ l, Rd_entry_d (ρ.bound l).val (η.bound l) e) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  let S := smdl_structure_l I (R := R) ne
  let L := smdl_structure_l I (R := R) nh
  let into (x : L.Domain) : S.Domain := ⟨x.val,init.1 x.val x.property⟩
  have ei : Function.Injective into := fun _ _ h => Subtype.ext (congrArg (fun x : S.Domain => x.val) h)
  have full (x : L.Domain) (y : S.Domain) : S.mem y (into x) ↔ ∃ z : L.Domain, L.mem z x ∧ into z = y :=
    ⟨fun h => ⟨⟨y.val,init.2 x.val x.property y.val y.property h⟩,h,Subtype.ext rfl⟩,
      fun ⟨z,h,eq⟩ => eq ▸ (show S.mem (into z) (into x) from h)⟩
  have val (x : L.Domain) := iso.function.2.1 x.val x.property
  let f (x : L.Domain) : M.Domain := Classical.choose (val x)
  have fx x : Rd_entry_d x.val (f x) e := (Classical.choose_spec (val x)).2
  have fi : Function.Injective f := fun a b h => Subtype.ext
    (iso.injective a.val a.property b.val b.property (f b) (Classical.choose_spec (val b)).1 (h ▸ fx a) (fx b))
  have onto (x : L.Domain) y : M.mem y (f x) ↔ ∃ z : L.Domain, L.mem z x ∧ f z = y := by
    refine ((iso.graph_l.2 x.val (f x) (fx x)).2.2 y).trans ⟨?_,?_⟩
    · rintro ⟨z,zh,zx,zy⟩
      let t : L.Domain := ⟨z,zh⟩
      exact ⟨t,zx,(fn0_function_l K iso.function).1.2 z (f t) y (fx t) zy⟩
    · rintro ⟨z,zx,eq⟩
      exact ⟨z.val,z.property,zx,eq ▸ fx z⟩
  obtain_dep ⟨z,zh⟩ := nh
  let a (i : Fin n) : L.Domain := ⟨(ρ.bound i).val,(iso.function.bound_l (image i)).1⟩
  let ξ : Env L n := ⟨a,fun _ => ⟨z,zh⟩⟩
  refine (Formula.closed_env_l φ cl (ρ := ρ) (η := image_env_l into ξ)
    (funext fun i => Subtype.ext rfl)).trans ((delta0_image_l into ei full delta ξ).symm.trans
      ((delta0_image_l f fi onto delta ξ).trans (Formula.closed_env_l φ cl ?_)))
  funext i
  exact (fn0_function_l K iso.function).1.2 (a i).val (f (a i)) (η.bound i) (fx (a i)) (image i)

end YesMetaZFC.SetTheory.Pmax
