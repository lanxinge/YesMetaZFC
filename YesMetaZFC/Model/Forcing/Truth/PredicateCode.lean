import YesMetaZFC.Model.Forcing.Truth.PredicateSyntax
import YesMetaZFC.Model.SetTheory.EM.StandardDecode

/-! # 标准根行的有限参数和实际等号 -/
namespace YesMetaZFC.SetTheory.Internal
open Definitional.Project
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} {𝒞 : OrderedPairConvention} (I : 𝒞.Interpretation M)

/-- 只读取标准根行的有限多个旧赋值坐标。等号指令使用实际等号，
    所以该解码适用于带谓词的对角线关系。 -/
theorem pf_ssat_standard_l (Z : M.Models ZF) {ω F n r : M.Domain} (hF : Sfm_d I ω n F)
    {k : Nat} (hr : M.mem r n) (nr : Num_d k r) :
    ∃ d, ∃ φ : Pf_formula d, ∃ v : Fin d → M.Domain, φ.FreeClosed ∧ (∀ i, M.mem (v i) ω) ∧
      ∀ {c X R E H : M.Domain} (s : Smdl_d I c X R),
        M.IsFunctionSpace I E ω X → Seval_d I X R E F n H →
        ∀ ρ : Env (smdl_structure_l I (R := R) s.2.1) d, ∀ f,
          M.mem f E → (∀ i, M.PairMember I (v i) (ρ.bound i).val f) →
          (Ssat_d I X R E F n r f ↔ Pf_sat_d ρ φ) := by
  classical
  induction k using Nat.strongRecOn generalizing r with
  | ind k ih =>
    obtain_dep ⟨a,ra⟩ := (hF.2.1.2.2 r).mp hr
    rcases hF.2.2 r a ra with ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩ | ⟨i,j,op,hi,hj⟩
    · refine_pack ⟨2,.mem (.bound 0) (.bound 1),Fin.cases i (fun _ => j),⟨rfl,rfl⟩,
        Fin.cases hi (fun _ => hj),fun s hE hH ρ f hf read => ?_⟩
      exact ssat_rel_l I Z hF hH ra op hE hf (read 0) (read 1)
    · refine_pack ⟨2,pf_equal_m (.bound 0) (.bound 1),Fin.cases i (fun _ => j),
        (fun j => Fin.cases rfl (Fin.cases rfl (fun x => Fin.elim0 x)) j),
        Fin.cases hi (fun _ => hj),fun _ hE hH ρ f hf read => ?_⟩
      exact (ssat_eq_l I Z hF hH ra op hE hf (read 0) (read 1)).trans ⟨Subtype.ext,congrArg Subtype.val⟩
    · obtain_dep ⟨p,np⟩ := (wt_num_members_l Z.1 nr i).mp hi
      obtain_dep ⟨q,nq⟩ := (wt_num_members_l Z.1 nr j).mp hj
      obtain_dep ⟨a,φ,v,fc,vm,φread⟩ := ih p.val p.isLt (hF.2.1.1.transitive r hr i hi) np
      obtain_dep ⟨b,ψ,w,gc,wm,ψread⟩ := ih q.val q.isLt (hF.2.1.1.transitive r hr j hj) nq
      refine_pack ⟨a+b,.neg (.disj (φ.rename (Fin.castAdd b)) (ψ.rename (Fin.natAdd a))),Fin.addCases v w,
        ⟨(Definitional.Formula.freeClosed_rename _ _).mpr fc,(Definitional.Formula.freeClosed_rename _ _).mpr gc⟩,
        Fin.addCases (fun t => by simpa using vm t) (fun t => by simpa using wm t),?_⟩
      intro c X R E H s hE hH ρ f hf read
      have a₀ := φread s hE hH (ρ.reindex (Fin.castAdd b)) f hf (fun t => by
        simpa only [Env.reindex,Function.comp_apply,Fin.addCases_left] using read (Fin.castAdd b t))
      have b₀ := ψread s hE hH (ρ.reindex (Fin.natAdd a)) f hf (fun t => by
        simpa only [Env.reindex,Function.comp_apply,Fin.addCases_right] using read (Fin.natAdd a t))
      exact (ssat_nor_l I Z hF hH ra op hf).trans (not_congr (or_congr
        (a₀.trans (Definitional.Semantics.satisfies_rename _ _ _ _).symm)
        (b₀.trans (Definitional.Semantics.satisfies_rename _ _ _ _).symm)))
    · obtain_dep ⟨p,np⟩ := (wt_num_members_l Z.1 nr j).mp hj
      obtain_dep ⟨d,φ,v,fc,vm,readφ⟩ := ih p.val p.isLt (hF.2.1.1.transitive r hr j hj) np
      let u (t : Fin d) : Term (d+1) := if v t = i then .newest else .bound t.succ
      have uc (t : Fin d) : (u t).freeSupport = [] := by by_cases e : v t = i <;> simp [u,e]
      refine_pack ⟨d,.existsE (φ.bind u),v,(Definitional.Formula.freeClosed_bind_iff_of_closed _ uc _).mpr fc,vm,?_⟩
      intro c X R E H s hE hH ρ f hf read
      refine (ssat_exists_l I Z hF hH ra op hf).trans ?_
      have bound (y : (smdl_structure_l I (R := R) s.2.1).Domain) g
          (hg : Senv_update_d I f i y.val g) (t : Fin d) :
          M.PairMember I (v t) ((Definitional.Env.substitute (ρ.push y) u).bound t).val g := by
        change M.PairMember I (v t) ((u t).eval (ρ.push y)).val g
        by_cases e : v t = i
        · exact (hg.2 _ _).mpr (.inl ⟨e,by simp [u,e,Definitional.Term.eval_newest]⟩)
        · exact (hg.2 _ _).mpr (.inr ⟨e,by
            simp only [u,ite_eq_right e]
            change M.PairMember I (v t) (ρ.bound t).val f
            exact read t⟩)
      have env (y : (smdl_structure_l I (R := R) s.2.1).Domain) g (hg : Senv_update_d I f i y.val g)
          (gE : M.mem g E) : Ssat_d I X R E F n j g ↔ Pf_sat_d (ρ.push y) (φ.bind u) :=
        (readφ s hE hH (Definitional.Env.substitute (ρ.push y) u) g gE (bound y g hg)).trans
          (Definitional.Semantics.satisfies_bind _ _ u φ).symm
      constructor
      · rintro ⟨x,g,hx,hg,hs⟩
        exact ⟨⟨x,hx⟩,(env ⟨x,hx⟩ g hg ((hE g).mpr (hg.function_l I ((hE f).mp hf) hi hx))).mp hs⟩
      · rintro ⟨y,hy⟩
        obtain_dep ⟨g,hg,hgE⟩ := senv_update_exists_l I Z ((hE f).mp hf) hi y.property
        exact ⟨y.val,g,y.property,hg,(env y g hg ((hE g).mpr hgE)).mpr hy⟩

/-- 实际图在所有有限带谓词公式上初等时，在标准自然数上的整个内部码域也初等。 -/
theorem pf_smap_l (Z : M.Models ZF) {ω c d X Y R S j : M.Domain} (hw : M.IsOmega ω)
    (std : Omega_std_d ω)
    (s : Smdl_d I c X R) (t : Smdl_d I d Y S) (hj : M.IsSetInjectionFromTo I j X Y)
    (e : (smdl_structure_l I (R := R) s.2.1).Domain → (smdl_structure_l I (R := S) t.2.1).Domain)
    (graph : ∀ x, M.PairMember I x.val (e x).val j)
    (el : ∀ {n} (φ : Pf_formula n), φ.FreeClosed → ∀ ρ : Env (smdl_structure_l I (R := R) s.2.1) n,
      Pf_sat_d ρ φ ↔ Pf_sat_d (image_env_l e ρ) φ) : Smap_d I ω c d X Y j := by
  obtain_dep ⟨C,cs⟩ := scode_exists_l I Z hw
  obtain_dep ⟨A,a⟩ := ZF.exists_functionSpace Z I ω X
  obtain_dep ⟨B,b⟩ := ZF.exists_functionSpace Z I ω Y
  refine ⟨hj,C,cs,?_⟩
  intro r f g hr hf hg align
  obtain_dep ⟨n,F,k,code⟩ := (cs r).mp hr
  have kω := (hw.isOrdinal (ZF.modelsKP Z)).transitive n code.2.1.1 k code.2.2
  obtain_dep ⟨m,num⟩ := std k kω
  obtain_dep ⟨p,φ,v,fc,vm,read⟩ := pf_ssat_standard_l I Z code.2.1 code.2.2 num
  obtain_dep ⟨H,hH⟩ := seval_exists_l I Z X R A F code.2.1.2.1.1
  obtain_dep ⟨J,hJ⟩ := seval_exists_l I Z Y S B F code.2.1.2.1.1
  have total (i : Fin p) : ∃ x : (smdl_structure_l I (R := R) s.2.1).Domain, M.PairMember I (v i) x.val f := by
    obtain_dep ⟨x,hx,fx⟩ := hf.2.2 _ (vm i)
    exact ⟨⟨x,hx⟩,fx⟩
  obtain_dep ⟨w,hw'⟩ := Classical.axiomOfChoice total
  obtain_dep ⟨x,hx⟩ := s.2.1
  let ρ : Env (smdl_structure_l I (R := R) s.2.1) p := ⟨w,fun _ => ⟨x,hx⟩⟩
  have hρ i := align (v i) (vm i) (w i).val (e (w i)).val (hw' i) (graph (w i))
  exact (satisfies_decode_l I Z.1 s code a).trans
    ((read s a hH ρ f ((a f).mpr hf) hw').trans ((el φ fc ρ).trans
      ((read t b hJ (image_env_l e ρ) g ((b g).mpr hg) hρ).symm.trans (satisfies_decode_l I Z.1 t code b).symm)))

/-- 实际谓词结构的对角线编码保留全部带谓词公式。 -/
private theorem pf_spred_image_l {c X A R : M.Domain}
    (s : Spred_d I c X A R) (hX : Nonempty {x // M.mem x X}) {n} (φ : Pf_formula n)
    (ρ : Env (pf_expand_l (InnerModel.rt_model_l X hX) (fun a => M.mem a.val A)) n) :
    Pf_sat_d ρ φ ↔ Pf_sat_d (⟨ρ.bound,ρ.free⟩ : Env (smdl_structure_l I (R := R) s.1.2.1) n) φ := by
  apply @pf_sat_image_l (pf_expand_l (InnerModel.rt_model_l X hX) (fun a => M.mem a.val A))
    (smdl_structure_l I (R := R) s.1.2.1) id (fun _ _ eq => eq) (fun a => ⟨a,rfl⟩) _ _ _
  intro a b
  change (M.mem a.val b.val ∨ a = b ∧ M.mem a.val A) ↔ M.PairMember I a.val b.val R
  rw [s.2.2 a.val b.val]
  exact ⟨fun h => ⟨a.property,b.property,h.elim Or.inl (fun ⟨eq,ha⟩ => Or.inr ⟨congrArg Subtype.val eq,ha⟩)⟩,
    fun h => h.2.2.elim Or.inl (fun ⟨eq,ha⟩ => Or.inr ⟨Subtype.ext eq,ha⟩)⟩

/-- 在标准自然数上，以实际图构造完整的内部带谓词初等证书。 -/
theorem pf_spred_l (Z : M.Models ZF) {ω X A Y B j : M.Domain} (hw : M.IsOmega ω)
    (std : Omega_std_d ω)
    (sa : M.MemberSubset A X) (sb : M.MemberSubset B Y)
    (nx : Nonempty {x // M.mem x X}) (ny : Nonempty {y // M.mem y Y})
    (hj : M.IsSetInjectionFromTo I j X Y)
    (e : (InnerModel.rt_model_l X nx).Domain → (InnerModel.rt_model_l Y ny).Domain)
    (graph : ∀ x, M.PairMember I x.val (e x).val j)
    (el : ∀ {n} (φ : Pf_formula n), φ.FreeClosed →
      ∀ ρ : Env (pf_expand_l (InnerModel.rt_model_l X nx) (fun a => M.mem a.val A)) n,
        Pf_sat_d ρ φ ↔ Pf_sat_d
          (@image_env_l (pf_expand_l (InnerModel.rt_model_l X nx) (fun a => M.mem a.val A))
            (pf_expand_l (InnerModel.rt_model_l Y ny) (fun a => M.mem a.val B)) e n ρ) φ) :
    Spred_emb_d I ω X A Y B j := by
  obtain_dep ⟨c,R,s⟩ := spred_exists_l I Z (show ∃ x, M.mem x X from nx.elim fun x => ⟨x.val,x.property⟩) sa
  obtain_dep ⟨d,S,t⟩ := spred_exists_l I Z (show ∃ y, M.mem y Y from ny.elim fun y => ⟨y.val,y.property⟩) sb
  refine_pack ⟨c,R,d,S,s,t,pf_smap_l I Z hw std s.1 t.1 hj e graph ?_⟩
  intro n φ fc ρ
  let τ : Env (pf_expand_l (InnerModel.rt_model_l X nx) (fun a => M.mem a.val A)) n := ⟨ρ.bound,ρ.free⟩
  exact (pf_spred_image_l I s nx φ τ).symm.trans ((el φ fc τ).trans (pf_spred_image_l I t ny φ _))

end YesMetaZFC.SetTheory.Internal
