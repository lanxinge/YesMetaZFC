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
theorem cl_limit_counted_section_l {ω c W S d X R j A A' F ω' B Θ e : M.Domain}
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
  have aW := fn.input_mem_of_pairMember a
  have wW := fn.input_mem_of_pairMember w
  let a₀ : L.Domain := ⟨A,aW⟩
  let a₁ : N.Domain := ⟨A',fn.output_mem_of_pairMember a⟩
  let w₀ : L.Domain := ⟨ω,wW⟩
  let w₁ : N.Domain := ⟨ω',fn.output_mem_of_pairMember w⟩
  obtain_dep ⟨F',fX,ff⟩ := fn.2.2 F fW
  let f₀ : L.Domain := ⟨F,fW⟩
  let f₁ : N.Domain := ⟨F',fX⟩
  have atomic {x y u v} (xu : Rd_entry_d x u j) (yv : Rd_entry_d y v j) :
      M.mem x y ↔ Rd_entry_d u v R :=
    ((src.2 x y).trans ((and_iff_right (fn.input_mem_of_pairMember xu)).trans
      (and_iff_right (fn.input_mem_of_pairMember yv)))).symm.trans
      (map.relation_l I Z hw src.1 dst xu yv)
  let ρ : Env L 3 := ⟨Fin.cases a₀ (Fin.cases w₀ (fun _ => f₀)),fun _ => a₀⟩
  let η : Env N 3 := ⟨Fin.cases a₁ (Fin.cases w₁ (fun _ => f₁)),fun _ => a₁⟩
  have move (φ : Formula 1 3) (hc : φ.FreeClosed) :=
    smap_source_l I Z hw src.1 dst map φ hc ρ η (Fin.cases a (Fin.cases w (fun _ => ff)))
  have inj₀ := (co_inj0_iff_l kp).mpr ((co_injection_inside_l Z src tr kp aW wW fW).mpr inj)
  have inj₁ : Co_inj0_d a₁ w₁ f₁ := (co_inj0_sat_l kp'.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    ((move (co_inj0_m (.bound 0) (.bound 1) (.bound 2)) (co_inj0_m_freeClosed _ _ _ rfl rfl rfl)).mp
      ((co_inj0_sat_l kp.1 ρ (.bound 0) (.bound 1) (.bound 2)).mpr inj₀))
  have tr₀ : L.TransitiveSet a₀ := fun x xa y yx => (smem_member_l I src.1 src.2 y a₀).mpr
    (tA x.val ((smem_member_l I src.1 src.2 x a₀).mp xa) y.val ((smem_member_l I src.1 src.2 y x).mp yx))
  have tr₁ : N.TransitiveSet a₁ := (Formula.satisfies_isTransitive_iff η (.bound 0)).mp
    ((move (Formula.isTransitive (.bound 0)) (Formula.isTransitive_freeClosed _ rfl)).mp
      ((Formula.satisfies_isTransitive_iff ρ (.bound 0)).mpr tr₀))
  have nat (n' : N.Domain) (nw : N.mem n' w₁) :
      ∃ n : L.Domain, L.mem n w₀ ∧ Rd_entry_d n.val n'.val j := by
    obtain ⟨wB,wΘ⟩ := crit.function.bound_l we
    have nb := initial.2 ω' wB n'.val n'.property nw
    obtain_dep ⟨n,nt,ne⟩ := crit.function.2.1 n'.val nb
    have nω := (crit.member n'.val nb ω' wB n nt ω wΘ ne we).mp nw
    let n₀ : L.Domain := ⟨n,tr ω wW n nω⟩
    obtain_dep ⟨y,_,ny⟩ := fn.2.2 n n₀.property
    have eq := (crit.bijection_l K).1.2 y n'.val n (names n y nω ny) ne
    exact ⟨n₀,(smem_member_l I src.1 src.2 n₀ w₀).mpr nω,eq ▸ ny⟩
  have full (u : N.Domain) (ua : N.mem u a₁) : ∃ x, M.mem x A ∧ Rd_entry_d x u.val j := by
    obtain_dep ⟨n',nω',un⟩ := inj₁.1.2.1 u ua
    obtain_dep ⟨n,_,nn⟩ := nat n' nω'
    let ξ : Env L 3 := ⟨Fin.cases a₀ (Fin.cases f₀ (fun _ => n)),fun _ => a₀⟩
    let ν : Env N 3 := ⟨Fin.cases a₁ (Fin.cases f₁ (fun _ => n')),fun _ => a₁⟩
    let φ : Formula 1 3 := Formula.existsMem (.bound 0) (rd_entry0_m .newest (.bound 3) (.bound 2))
    have pull := smap_source_l I Z hw src.1 dst map φ
      (show φ.FreeClosed from ⟨⟨rfl,rfl⟩,rd_entry0_m_freeClosed _ _ _ rfl rfl rfl⟩)
      ξ ν (Fin.cases a (Fin.cases ff (fun _ => nn)))
    have sat (M' : Structure) (ext : Extensional M') (env : Env M' 3) :
        Formula.satisfies env φ ↔ ∃ x, M'.mem x (env.bound 0) ∧ Rd_entry_d x (env.bound 2) (env.bound 1) := by
      simp only [schema_read, φ,Formula.satisfies_existsMem_iff,rd_entry0_sat_l ext]
      rfl
    obtain_dep ⟨x,xa,xn⟩ := (sat L kp.1 ξ).mp (pull.mpr ((sat N kp'.1 ν).mpr ⟨u,ua,un⟩))
    obtain_dep ⟨y,yX,xy⟩ := fn.2.2 x.val x.property
    let v : N.Domain := ⟨y,yX⟩
    have va : N.mem v a₁ := (atomic xy a).mp ((smem_member_l I src.1 src.2 x a₀).mp xa)
    let φ₀ := rd_entry0_m (.bound (0 : Fin 3)) (.bound 1) (.bound 2)
    let ξ₀ : Env L 3 := ⟨Fin.cases x (Fin.cases n (fun _ => f₀)),fun _ => x⟩
    let ν₀ : Env N 3 := ⟨Fin.cases v (Fin.cases n' (fun _ => f₁)),fun _ => v⟩
    have vn : Rd_entry_d v n' f₁ := (rd_entry0_sat_l kp'.1 ν₀ ..).mp
      ((smap_source_l I Z hw src.1 dst map φ₀ (rd_entry0_m_freeClosed _ _ _ rfl rfl rfl)
        ξ₀ ν₀ (Fin.cases xy (Fin.cases nn (fun _ => ff)))).mp ((rd_entry0_sat_l kp.1 ξ₀ ..).mpr xn))
    have eq := congrArg Subtype.val (inj₁.2 v va u ua n' nω' vn un)
    exact ⟨x.val,(smem_member_l I src.1 src.2 x a₀).mp xa,eq ▸ xy⟩
  let ψ : UnarySchema 2 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  obtain_dep ⟨D,cut⟩ := ZF.separation_exists_d Z ψ ⟨Fin.cases A' (fun _ => R),fun _ => R⟩ X
  have read x : M.mem x D ↔ M.mem x X ∧ Rd_entry_d x A' R :=
    (cut x).trans (and_congr_right fun _ => readₛ rd_entry0_sat_l Z.1 ..)
  have down : Cl_initial_d D X R := ⟨fun x hx => ((read x).mp hx).1,fun x hx y yX yx =>
    (read y).mpr ⟨yX,tr₁ ⟨x,((read x).mp hx).1⟩ ((read x).mp hx).2 ⟨y,yX⟩ yx⟩⟩
  let φ : BinarySchema 1 := {code := closedₛ rd_entry0_m .newest (.bound 1) (.bound 2)}
  let σ : Env M 1 := ⟨fun _ => j,fun _ => j⟩
  have sat x y : φ.denote σ x y ↔ Rd_entry_d y x j := readₛ rd_entry0_sat_l Z.1 ..
  obtain_dep ⟨g,gf,tab⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ σ (source := D) (target := A)
    (fun x hx => by
      obtain_dep ⟨y,_,yx⟩ := full ⟨x,down.1 x hx⟩ ((read x).mp hx).2
      exact ⟨y,(sat x y).mpr yx⟩)
    (fun x _ y t yx tx => map.1.2 y t x ((sat x y).mp yx) ((sat x t).mp tx))
    (fun x y xd yy => (atomic ((sat x y).mp yy) a).mpr ((read x).mp xd).2)
  have values x y : Rd_entry_d x y g ↔ M.mem y A ∧ Rd_entry_d y x j := by
    refine (tab x y).trans ⟨fun ⟨xd,h⟩ => ?_,fun ⟨ya,yx⟩ => ?_⟩
    · have yx := (sat x y).mp h
      exact ⟨(atomic yx a).mpr ((read x).mp xd).2,yx⟩
    · exact ⟨(read x).mpr ⟨fn.output_mem_of_pairMember yx,(atomic yx a).mp ya⟩,(sat x y).mpr yx⟩
  refine_pack ⟨D,g,down,read,⟨tA,fn0_of_function_l K gf,?_,?_,?_⟩,values⟩
  · intro y ya
    obtain_dep ⟨x,xx,yx⟩ := fn.2.2 y (tr A aW y ya)
    exact ⟨x,(read x).mpr ⟨xx,(atomic yx a).mp ya⟩,(values x y).mpr ⟨ya,yx⟩⟩
  · intro x _ y _ t _ xt yt
    exact fn.1.2 t x y ((values x t).mp xt).2 ((values y t).mp yt).2
  · intro x _ y _ s _ t _ xs yt
    exact (atomic ((values x s).mp xs).2 ((values y t).mp yt).2).symm

end YesMetaZFC.SetTheory.Pmax
