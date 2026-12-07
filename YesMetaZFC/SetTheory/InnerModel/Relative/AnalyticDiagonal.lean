import YesMetaZFC.SetTheory.Descriptive.Analytic.UniversalClosed
import YesMetaZFC.SetTheory.Descriptive.Analytic.Suslin
import YesMetaZFC.SetTheory.Card.FiniteSequenceCountable
import YesMetaZFC.SetTheory.InnerModel.Relative.TruthSyntax
import YesMetaZFC.Model.Forcing.Ground.TreeShift

/-! # 相对构造类中的实际非解析高度检验 -/
namespace YesMetaZFC.SetTheory.InnerModel.Relative
open Definitional.Project Descriptive Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable (Jp : kpair_convention_l.Interpretation M) in
private set_predicate Mh_height_diag_d / mh_height_diag_m (A B J E z x) in M using Jp :=
  ⟪∃ y ∈ B, ∃ q ∈ B, rp_sat_l(J,x,y,q) ∧ uv_sat_l(A,E,z,x,q)⟫

/-- 在 L(ℝ) 中选择前缀编号和自然数配对。
    负对角仅查看实数及其有限前缀，因而在背景中仍是同一通用解析关系的负对角。 -/
theorem lr_nonanalytic_diagonal_l {ω B S : M.Domain} (ba : Baire_d I ω B) (tc : Tc_d B S) :
    ∃ A J D, Fseq_space_d I ω ω A ∧ M.CardinalLessOrEqual I A ω ∧ Npair_d I ω J ∧
      La_d S D ∧ M.MemberSubset D B ∧ ¬ An_d I ω A B J D := by
  let hM := ZF.models_kpi_l Z
  let L := la_model_l S hM
  let zL := la_model_zf_l S Z tc.1
  let kL := ZF.modelsKP zL
  let I₀ := kp_pair_l kL
  let e : L.Domain → M.Domain := Subtype.val
  have ei : Function.Injective e := fun _ _ h => Subtype.ext h
  have ef (a : L.Domain) (x : M.Domain) : M.mem x (e a) ↔ ∃ b : L.Domain, L.mem b a ∧ e b = x :=
    ⟨fun h => ⟨⟨x,la_transitive_l S hM tc.1 a.property h⟩,h,rfl⟩,fun ⟨_,h,q⟩ => q ▸ h⟩
  have begin := la_reals_l S Z ba.1 tc (fun x _ => ⟨fun h => (ba.2 x).mpr (fn0_function_l (ZF.modelsKP Z) h),
    fun h => fn0_of_function_l (ZF.modelsKP Z) ((ba.2 x).mp h)⟩)
  obtain_dep ⟨w,b,ew,eb,hw,bb⟩ := begin
  have wval : e w = ω := ew
  have bval : e b = B := eb
  have ba' : M.IsOmega (e w) := wval.symm ▸ ba.1
  have id := ZF.exists_identityBijection zL I₀ w
  obtain_dep ⟨A,space,E,enum⟩ := ZF.fseq_countable_space_l I₀ zL hw (id.elim fun f hf => ⟨f,hf.1⟩)
  have fs : Fseq_space_d I (e w) (e w) (e A) := image_fseq_l zL Z e ei ef hw ba' space
  have fe := image_injection_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) e ei ef enum
  have ed (x y f : L.Domain) : Entry_d L x y f ↔ Entry_d M (e x) (e y) (e f) :=
    image_entry_iff_l e ei ef (KP.exists_pair kL) Z.1 x y f
  obtain_dep ⟨J,P,pair,bj⟩ := npair_exists_l I₀ zL hw
  have fj := image_injection_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) e ei ef bj.1
  have nj : Npair_d I (e w) (e J) := ⟨e P,image_product_l (hEN := Z.1)
    (hPN := KP.exists_pair (ZF.modelsKP Z)) e ei ef pair,fj,fun n hn => by
      obtain ⟨i,hi,rfl⟩ := (ef w n).mp hn
      obtain_dep ⟨p,hp,pi⟩ := bj.2 i hi
      exact ⟨e p,(ef P (e p)).mpr ⟨p,hp,rfl⟩,(ed p i J).mp pi⟩⟩
  obtain_dep ⟨z,hz,zw⟩ := hw.1.1
  have zz x (hx : M.mem x (e z)) : False := by
    obtain_dep ⟨a,ha,_⟩ := (ef z x).mp hx
    exact hz a ha
  have zw' : M.mem (e z) (e w) := (ef w (e z)).mpr ⟨z,zw,rfl⟩
  have bM (p : L.Domain) : L.mem p b ↔ M.mem (e p) B := by
    change M.mem p.val b.val ↔ _
    rw [eb]
  have fx (p : L.Domain) (hp : L.mem p b) : M.IsSetFunctionFromTo I (e p) (e w) (e w) :=
    image_function_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) e ei ef ((bb p).mp hp)
  have np {a b c : L.Domain} : Np_d I₀ J a b c ↔ Np_d I (e J) (e a) (e b) (e c) := by
    constructor
    · rintro ⟨p,pair,entry⟩
      exact ⟨e p,image_kpair_l e ef pair,(ed p c J).mp entry⟩
    · rintro ⟨p,pair,entry⟩
      obtain_dep ⟨q,hq⟩ := I₀.total a b
      have eq := kpair_unique_l M Z.1 (image_kpair_l e ef hq) pair
      exact ⟨q,hq,(ed q c J).mpr (eq.symm ▸ entry)⟩
  have rp {x y q : L.Domain} (xb : L.mem x b) (yb : L.mem y b) (qb : L.mem q b) :
      Rp_d I₀ J x y q → Rp_d I (e J) (e x) (e y) (e q) := by
    intro h
    refine ⟨(fx q qb).1.1,fun i v => ⟨?_,?_⟩⟩
    · intro iv
      obtain ⟨i₀,_,rfl⟩ := (ef w i).mp ((fx q qb).input_mem_of_pairMember iv)
      obtain ⟨v₀,_,rfl⟩ := (ef w v).mp ((fx q qb).output_mem_of_pairMember iv)
      obtain_dep ⟨a,c,ia,ic,pair⟩ := (h.2 i₀ v₀).mp ((ed i₀ v₀ q).mpr iv)
      exact ⟨e a,e c,(ed i₀ a x).mp ia,(ed i₀ c y).mp ic,np.mp pair⟩
    · rintro ⟨a,c,ia,ic,pair⟩
      obtain ⟨i₀,_,rfl⟩ := (ef w i).mp ((fx x xb).input_mem_of_pairMember ia)
      obtain ⟨a₀,_,rfl⟩ := (ef w a).mp ((fx x xb).output_mem_of_pairMember ia)
      obtain ⟨c₀,_,rfl⟩ := (ef w c).mp ((fx y yb).output_mem_of_pairMember ic)
      obtain ⟨v₀,_,rfl⟩ := (ef w v).mp (np_type_l I nj pair).2.2
      exact (ed i₀ v₀ q).mp ((h.2 i₀ v₀).mpr
        ⟨a₀,c₀,(ed i₀ a₀ x).mpr ia,(ed i₀ c₀ y).mpr ic,np.mpr pair⟩)
  have uv (x q : L.Domain) : Uv_d I₀ A E z x q ↔ Uv_d I (e A) (e E) (e z) (e x) (e q) := by
    have nv (s : L.Domain) : Nv_d I₀ E x s z ↔ Nv_d I (e E) (e x) (e s) (e z) := by
      constructor
      · rintro ⟨i,si,iz⟩
        exact ⟨e i,(ed s i E).mp si,(ed i z x).mp iz⟩
      · rintro ⟨i,si,iz⟩
        obtain ⟨j,_,rfl⟩ := (ef w i).mp (fe.1.output_mem_of_pairMember si)
        exact ⟨j,(ed s j E).mpr si,(ed j z x).mpr iz⟩
    refine ⟨fun h s sa sub => ?_,fun h s sa sub => ?_⟩
    · obtain ⟨s₀,sa₀,rfl⟩ := (ef A s).mp sa
      exact (not_congr (nv s₀)).mp (h s₀ sa₀ ((image_subset_iff_l e ei ef).mp sub))
    · exact (not_congr (nv s)).mpr (h (e s) ((ef A (e s)).mpr ⟨s,sa,rfl⟩)
        ((image_subset_iff_l e ei ef).mpr sub))
  have diag (x : L.Domain) (xb : L.mem x b) : Mh_height_diag_d I₀ A b J E z x ↔
      Mh_height_diag_d I (e A) B (e J) (e E) (e z) (e x) := by
    constructor
    · rintro ⟨y,yb,q,qb,r,u⟩
      exact_pack ⟨e y,(bM y).mp yb,e q,(bM q).mp qb,rp xb yb qb r,(uv x q).mp u⟩
    · rintro ⟨y,yB,q,_,r,u⟩
      obtain ⟨a,ab,rfl⟩ := (ef b y).mp (bval.symm ▸ yB)
      obtain_dep ⟨q₀,fq,r₀⟩ := rp_exists_l I₀ zL ⟨P,pair,bj⟩ ((bb x).mp xb) ((bb a).mp ab)
      have qB := (bb q₀).mpr fq
      have eq := rp_unique_l I Z.1 r (rp xb ab qB r₀)
      exact_pack ⟨a,ab,q₀,qB,r₀,(uv x q₀).mpr (eq ▸ u)⟩
  let ρ : Env L 5 := ⟨fun i => [A,b,J,E,z].get i,fun _ => z⟩
  let φ : UnarySchema 5 := { code := closedₛ .neg (mh_height_diag_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest) }
  obtain_dep ⟨D,hD⟩ := ZF.separation_exists_d zL φ ρ b
  have inside x : L.mem x D ↔ L.mem x b ∧ ¬ Mh_height_diag_d I₀ A b J E z x := by
    apply (hD x).trans
    exact and_congr_right fun _ => (Formula.satisfies_neg_iff ..).trans
      (not_congr (mh_height_diag_sat_l I₀ (ρ.push x) (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest))
  have read x : M.mem x (e D) ↔ M.mem x B ∧ ¬ Mh_height_diag_d I (e A) B (e J) (e E) (e z) x := by
    constructor
    · intro hx
      obtain ⟨p,hp,rfl⟩ := (ef D x).mp hx
      obtain_dep ⟨pb,no⟩ := (inside p).mp hp
      exact ⟨(bM p).mp pb,(not_congr (diag p pb)).mp no⟩
    · rintro ⟨xb,no⟩
      obtain ⟨p,pb,rfl⟩ := (ef b x).mp (bval.symm ▸ xb)
      exact (ef D (e p)).mpr ⟨p,(inside p).mpr ⟨pb,(not_congr (diag p pb)).mpr no⟩,rfl⟩
  have ba₀ : Baire_d I (e w) B := wval.symm ▸ ba
  obtain_dep ⟨C,_,rc,universal⟩ := universal_closed_data_l I Z ba₀ fs fe nj zz zw'
  refine_pack ⟨e A,e J,e D,wval ▸ fs,wval ▸ ⟨e E,fe⟩,wval ▸ nj,D.property,fun x hx => ((read x).mp hx).1,?_⟩
  intro an
  have an' : An_d I (e w) (e A) B (e J) (e D) := wval.symm ▸ an
  obtain_dep ⟨R,closed,pr⟩ := (an_closed_l I Z ba₀ fs ⟨e E,fe⟩ nj).mp an'
  obtain_dep ⟨p,pB,sect⟩ := universal R closed
  have same : M.mem p (e D) ↔ Mh_height_diag_d I (e A) B (e J) (e E) (e z) p := by
    refine (pr p).trans ⟨?_,?_⟩
    · rintro ⟨_,y,q,yB,qB,prq,qR⟩
      obtain_dep ⟨r,_,rp₀⟩ := rp_exists_l I Z nj ((ba₀.2 p).mp pB) ((ba₀.2 q).mp qB)
      have ar := (rc r).mp ((sect q r qB rp₀).mpr qR)
      obtain_dep ⟨_,p',q',p'B,q'B,rp',u⟩ := ar
      obtain_dep ⟨ep,eq⟩ := rp_injective_l I Z.1 nj ((ba₀.2 p').mp p'B) ((ba₀.2 q').mp q'B)
        ((ba₀.2 p).mp pB) ((ba₀.2 q).mp qB) rp' rp₀
      rw [ep,eq] at u
      exact_pack ⟨y,yB,q,qB,prq,u⟩
    · rintro ⟨y,yB,q,qB,prq,u⟩
      obtain_dep ⟨r,fr,rp₀⟩ := rp_exists_l I Z nj ((ba₀.2 p).mp pB) ((ba₀.2 q).mp qB)
      have rC := (rc r).mpr ⟨(ba₀.2 r).mpr fr,p,q,pB,qB,rp₀,u⟩
      exact_pack ⟨pB,y,q,yB,qB,prq,(sect q r qB rp₀).mp rC⟩
  have no : ¬ M.mem p (e D) := fun h => ((read p).mp h).2 (same.mp h)
  exact no ((read p).mpr ⟨pB,fun h => no (same.mpr h)⟩)

end YesMetaZFC.SetTheory.InnerModel.Relative
