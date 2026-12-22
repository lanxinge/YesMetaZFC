import YesMetaZFC.SetTheory.Pmax.Closure.ArchiveValues

/-! # 原始极限中原行内可数传递域的精确回读 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- 计数单射在原始极限中仍是单射。用共同临界初段读回自然数后，
    极限中该传递域的每个成员都来自原行，原嵌入的实际逆图就是其坍塌图。 -/
theoremₛ cl_limit_counted_section_l {ω c W S d X R j A A' F ω' B Θ e}
    (hw : M.IsOmega ω) (src : Smem_d I c W S) (tr : M.TransitiveSet W)
    (dst : Smdl_d I d X R) (map : Smap_d I ω c d W X j)
    (kp : (smdl_structure_l I (R := S) src.1.2.1).Models KP)
    (kp' : (smdl_structure_l I (R := R) dst.2.1).Models KP)
    (a : Rd_entry_d A A' j) (w : Rd_entry_d ω ω' j)
    (tA : M.TransitiveSet A) (fW : M.mem F W) (inj : M.IsSetInjectionFromTo I F A ω)
    (initial : Cl_initial_d B X R) (crit : Wc_iso_d B R Θ e)
    (we : Rd_entry_d ω' ω e)
    (names : ∀ n u, M.mem n ω → Rd_entry_d n u j → Rd_entry_d u n e) :
    ∃ D f, Cl_initial_d D X R ∧ (∀ x, M.mem x D ↔ M.mem x X ∧ Rd_entry_d x A' R) ∧
      Wc_iso_d D R A f ∧ ∀ x y, Rd_entry_d x y f ↔ M.mem y A ∧ Rd_entry_d y x j := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let N := smdl_structure_l I (R := R) dst.2.1
  let fn := map.1.1
  chaseₛ as aW : M.mem A W
  chaseₛ as wW : M.mem ω W
  let a₀ : L.Domain := ⟨A,aW⟩
  let a₁ : N.Domain := ⟨A',by chaseₛ⟩
  let w₀ : L.Domain := ⟨ω,wW⟩
  let w₁ : N.Domain := ⟨ω',by chaseₛ⟩
  chaseₛ [fn] at F as ⟨F',fX,ff⟩
  let f₀ : L.Domain := ⟨F,fW⟩
  let f₁ : N.Domain := ⟨F',fX⟩
  have atomic {x y u v} (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) :
      M.mem x y ↔ Rd_entry_d u v R :=
    ((src.2 x y).trans ((and_iff_right (by chaseₛ)).trans
      (and_iff_right (by chaseₛ)))).symm.trans
      (map.relation_l I Z hw src.1 dst xu yv)
  let ρ := envₛ[a₀, w₀, f₀]
  let η := envₛ[a₁, w₁, f₁]
  have move (φ : Formula 1 3) (hc : φ.FreeClosed) :=
    smap_source_l I Z hw src.1 dst map φ hc ρ η (by rowₛ)
  have inj₀ := (co_inj0_iff_l kp).mpr ((co_injection_inside_l Z src tr kp aW wW fW).mpr inj)
  have inj₁ : Co_inj0_d a₁ w₁ f₁ := by transferₛ from inj₀ along j
  have tr₀ : L.TransitiveSet a₀ := fun x xa y yx => (smem_member_l I src.1 src.2 y a₀).mpr
    (tA x.val ((smem_member_l I src.1 src.2 x a₀).mp xa) y.val ((smem_member_l I src.1 src.2 y x).mp yx))
  have tr₁ : N.TransitiveSet a₁ := (Formula.satisfies_isTransitive_iff η (.bound 0)).mp
    ((move (Formula.isTransitive (.bound 0)) (Formula.isTransitive_freeClosed _ rfl)).mp
      ((Formula.satisfies_isTransitive_iff ρ (.bound 0)).mpr tr₀))
  have nat (n' : N.Domain) (nw : N.mem n' w₁) :
      ∃ n : L.Domain, L.mem n w₀ ∧ Rd_entry_d n.val n'.val j := by
    obtain ⟨wB,wΘ⟩ := crit.function.bound_l we
    have nb := initial.2 ω' wB n'.val n'.property nw
    chaseₛ [crit.function] at n'.val as ⟨n,nt,ne⟩
    have nω := (crit.member n'.val nb ω' wB n nt ω wΘ ne we).mp nw
    let n₀ : L.Domain := ⟨n,tr ω wW n nω⟩
    chaseₛ [fn, n₀.property] at n as ⟨y,_,ny⟩
    have eq := (crit.bijection_l K).1.2 y n'.val n (names n y nω ny) ne
    exact ⟨n₀,(smem_member_l I src.1 src.2 n₀ w₀).mpr nω,eq ▸ ny⟩
  have full (u : N.Domain) (ua : N.mem u a₁) : ∃ x, M.mem x A ∧ Rd_entry_d x u.val j := by
    chaseₛ [inj₁.1] at u as ⟨n',nω',un⟩
    obtain_dep ⟨n,_,nn⟩ := nat n' nω'
    let ξ := envₛ[a₀, f₀, n]
    let ν := envₛ[a₁, f₁, n']
    let φ := set! (z R y) ⟪∃ x ∈ z, ⌜rd_entry0_m⌝ₚ(x, y, R)⟫
    have pull := smap_source_l I Z hw src.1 dst map φ
      (show φ.FreeClosed from ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩)
      ξ ν (by rowₛ)
    have sat (M' : Structure) (ext : Extensional M') (env : Env M' 3) :
        Formula.satisfies env φ ↔ ∃ x, M'.mem x (env.bound 0) ∧ Rd_entry_d x (env.bound 2) (env.bound 1) := by
      simp only [schema_read, φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l ext]
      rfl
    obtain_dep ⟨x,xa,xn⟩ := (sat L kp.1 ξ).mp (pull.mpr ((sat N kp'.1 ν).mpr ⟨u,ua,un⟩))
    chaseₛ [fn, x.property] at x.val as ⟨y,yX,xy⟩
    let v : N.Domain := ⟨y,yX⟩
    have va : N.mem v a₁ := (atomic xy a).mp ((smem_member_l I src.1 src.2 x a₀).mp xa)
    have vn : Rd_entry_d v n' f₁ := by transferₛ from xn via map
    have eq := congrArg Subtype.val (inj₁.2 v va u ua n' nω' vn un)
    exact ⟨x.val,(smem_member_l I src.1 src.2 x a₀).mp xa,eq ▸ xy⟩
  obtainₛ D, read := ⟪x ∈ X | rd_entry0_sat_l(x, A', R)⟫
  have down : Cl_initial_d D X R := ⟨fun x hx => ((read x).mp hx).1,fun x hx y yX yx =>
    (read y).mpr ⟨yX,tr₁ ⟨x,((read x).mp hx).1⟩ ((read x).mp hx).2 ⟨y,yX⟩ yx⟩⟩
  obtainₛ g, gf, tab := ⟪x ∈ D ↦ y ∈ A | Rd_entry_d(y, x, j)⟫ using I
  case total =>
    intro x hx
    obtain_dep ⟨y,_,yx⟩ := full ⟨x,down.1 x hx⟩ ((read x).mp hx).2
    exact ⟨y,yx⟩
  case unique => chaseₛ
  case bound => balance via []
  have values x y : Rd_entry_d x y g ↔ M.mem y A ∧ Rd_entry_d y x j := by
    refine (tab x y).trans ⟨fun ⟨xd,h⟩ => ?_,fun ⟨ya,yx⟩ => ?_⟩
    · chaseₛ
    · chaseₛ
  refine_pack ⟨D,g,down,read,⟨tA,fn0_of_function_l K gf,?_,?_,?_⟩,values⟩
  · intro y ya
    chaseₛ [fn, (tr A aW y ya)] at y as ⟨x,xx,yx⟩
    balance via []
  · chaseₛ
  · balance via []

end YesMetaZFC.SetTheory.Pmax
