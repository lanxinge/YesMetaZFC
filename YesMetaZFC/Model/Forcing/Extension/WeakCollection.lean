import YesMetaZFC.Model.Forcing.Extension.WeakOperations
import YesMetaZFC.Model.Forcing.Truth.BoundedTruth

/-! # 弱泛型扩张中的实际有界收集 -/
namespace YesMetaZFC.Model.Forcing.Internal
open SetTheory SetTheory.Definitional.Project SetTheory.InnerModel SmallGraph
universe u v
variable {M : Structure.{u}}
attribute [local implicit_reducible] Formula.existsMem

private noncomputable def fb_cert_m {n m} (φ : BinarySchema n) (e : Fin n → Term m)
    (B R z D s q W : Term m) : Formula 1 m :=
  Formula.existsMem W (Formula.existsMem W.weaken (Formula.existsMem W.weaken.weaken
    (.conj (.mem (.bound 2) (.bound 1)) (.conj (Formula.subset D.weaken.weaken.weaken (.bound 1))
      (.conj (fb_support_m B.weaken.weaken.weaken (.bound 1))
        (.conj (fb_eq_table_m B.weaken.weaken.weaken R.weaken.weaken.weaken z.weaken.weaken.weaken (.bound 1) .newest)
          (fb_at_m φ.code.erase (Fin.cases (.bound 2) (Fin.cases s.weaken.weaken.weaken
            (fun i => (e i).weaken.weaken.weaken))) B.weaken.weaken.weaken R.weaken.weaken.weaken
            z.weaken.weaken.weaken (.bound 1) .newest q.weaken.weaken.weaken)))))))

private theorem fb_cert_delta_l {n m} (φ : BinarySchema n) (e : Fin n → Term m)
    (B R z D s q W : Term m) : (fb_cert_m φ e B R z D s q W).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.conj (.mem ..) (.conj (.atom ..)
    (.conj (fb_support_delta_l ..) (.conj (fb_eq_table_delta_l ..) (fb_at_delta_l ..)))))))

private theorem fb_cert_closed_l {n m} (φ : BinarySchema n) (e : Fin n → Term m)
    (B R z D s q W : Term m) (he : ∀ i, (e i).freeSupport = []) (hB : B.freeSupport = [])
    (hR : R.freeSupport = []) (hz : z.freeSupport = []) (hD : D.freeSupport = [])
    (hs : s.freeSupport = []) (hq : q.freeSupport = []) (hW : W.freeSupport = []) :
    (fb_cert_m φ e B R z D s q W).FreeClosed := by
  have term : ∀ i, (Fin.cases (.bound 2) (Fin.cases s.weaken.weaken.weaken
      (fun i => (e i).weaken.weaken.weaken)) i : Term (m+3)).freeSupport = [] := by
    refine Fin.cases rfl (fun i => ?_)
    refine Fin.cases ?_ (fun i => ?_) i
    · change s.weaken.weaken.weaken.freeSupport = []
      simpa using hs
    · change (e i).weaken.weaken.weaken.freeSupport = []
      simpa using he i
  simp -implicitDefEqProofs [fb_cert_m,Formula.existsMem,Definitional.Formula.FreeClosed,
    term,hB,hR,hz,hD,hq,hW]

private noncomputable def Fb_cert_d {n} (φ : BinarySchema n) (ρ : Env M n) (B R z D s q W : M.Domain) : Prop :=
  ∃ w, M.mem w W ∧ ∃ S, M.mem S W ∧ ∃ F, M.mem F W ∧
    M.mem w S ∧ M.MemberSubset D S ∧ Fb_support_d M B S ∧ Fb_eq_table_d M B R z S F ∧
      Fb_code_d M B R z S F (fb_code_m φ.code.erase) ((ρ.push s).push w) q

private theorem fb_cert_sat_l {n m} (ext : Extensional M) (φ : BinarySchema n) (η : Env M m)
    (e : Fin n → Term m) (B R z D s q W : Term m) :
    Formula.satisfies η (fb_cert_m φ e B R z D s q W) ↔
      Fb_cert_d φ ⟨fun i => (e i).eval η,η.free⟩ (B.eval η) (R.eval η) (z.eval η) (D.eval η)
        (s.eval η) (q.eval η) (W.eval η) := by
  simp only [schema_read, fb_cert_m,Fb_cert_d,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff,Formula.satisfies_subset_iff,fb_support_sat_l M ext,fb_eq_table_sat_l M ext,
    fb_at_sat_l,Definitional.Term.eval_newest,Definitional.Term.eval_weaken,
    Term.eval_bound_one_push,Term.eval_bound_two_push]
  refine exists_congr fun w => and_congr_right fun _ => exists_congr fun S => and_congr_right fun _ =>
    exists_congr fun F => and_congr_right fun _ => ?_
  let a : Fin (n+2) → Term (m+3) := Fin.cases (.bound 2) (Fin.cases s.weaken.weaken.weaken
    (fun j => (e j).weaken.weaken.weaken))
  have he : (⟨fun i => (a i).eval (((η.push w).push S).push F),η.free⟩ : Env M (n+2)) =
      ((⟨fun i => (e i).eval η,η.free⟩ : Env M n).push (s.eval η)).push w := by
    rw [Env.mk.injEq]
    refine ⟨funext (Fin.cases rfl (Fin.cases ?_ (fun i => ?_))),rfl⟩
    · change s.weaken.weaken.weaken.eval (((η.push w).push S).push F) = s.eval η
      simp only [Definitional.Term.eval_weaken]
    · change (e i).weaken.weaken.weaken.eval (((η.push w).push S).push F) = (e i).eval η
      simp only [Definitional.Term.eval_weaken]
  change ((_ : Prop) ∧ (_ : Prop) ∧ (_ : Prop) ∧ (_ : Prop) ∧
      Fb_code_d M (B.eval η) (R.eval η) (z.eval η) S F (fb_code_m φ.code.erase)
        ⟨fun i => (a i).eval (((η.push w).push S).push F),η.free⟩ (q.eval η)) ↔ _
  rw [he]
  rfl

private set_predicate Fb_below_d / fb_below_m (B R z r p) in M using (Extensional M) :=
  ⟪r ∈ B ∧ ¬ Formula.satisfies_extensionalEq_iff_eq(r,z) ∧ rd_entry0_sat_l(r,p,R)⟫

private theorem fb_below_delta_l {n} (B R z r p : Term n) : (fb_below_m B R z r p).IsDelta0 :=
  .conj (.mem ..) (.conj (.neg (.atom ..)) (rd_entry0_delta_l ..))

private theorem fb_supp_union_l {Q X Y Z : M.Domain} (x : Supp_d M Q X) (y : Supp_d M Q Y)
    (z : M.IsUnionOfTwo Z X Y) : Supp_d M Q Z := by
  intro t ht p hp
  rcases (z t).mp ht with ht | ht
  · obtain_dep ⟨s,r,c,hs,hr⟩ := x t ht p hp
    exact ⟨s,r,c,(z s).mpr (.inl hs),hr⟩
  · obtain_dep ⟨s,r,c,hs,hr⟩ := y t ht p hp
    exact ⟨s,r,c,(z s).mpr (.inr hs),hr⟩

private theorem fb_finite_support_l (kp : M.Models KP) {B t : M.Domain} (ht : Name_d M B t)
    {n} (a : Fin n → M.Domain) (hs : ∀ i, Name_d M B (a i)) :
    ∃ D, Supp_d M B D ∧ M.mem t D ∧ ∀ i, M.mem (a i) D := by
  induction n with
  | zero =>
    obtain_dep ⟨D,dt,supp⟩ := ht
    exact ⟨D,supp,dt,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain_dep ⟨X,sX,tX,aX⟩ := ih (fun i => a i.succ) (fun i => hs i.succ)
    obtain_dep ⟨Y,aY,sY⟩ := hs 0
    obtain_dep ⟨D,u⟩ := KP.exists_unionOfTwo kp X Y
    exact ⟨D,fb_supp_union_l sX sY u,(u t).mpr (.inl tX),
      Fin.cases ((u (a 0)).mpr (.inr aY)) (fun i => (u (a i.succ)).mpr (.inl (aX i)))⟩

variable {B R z : M.Domain} {U : M.Domain → Prop}
variable (kp : M.Models KP) (sep : Sep_schema_d M) (wf : _root_.WellFounded M.mem)
variable (like : Setlike_d.{u,v} M) (empty : ∃ s, Name_d M B s)
local_alias "E" => ext_structure_l (name_domain_l M wf like B empty) U

include kp sep in
/-- 对输入名的支撑与条件集收集局部有界证书。泛型在每个实际输入的见证条件以下遇到
    已收集的证书，所有证书给出的输出名一起形成实际收集集。 -/
theorem val_collection_l (O : Cond_order_d M B R z) (g : Generic_d M B R z U)
    {n} (φ : Delta0BinarySchema n) (η : Env E n) (A : (E).Domain)
    (total : ∀ x, (E).mem x A → ∃ y, φ.toBinarySchema.denote η x y) :
    ∃ C : (E).Domain, ∀ x, (E).mem x A → ∃ y, (E).mem y C ∧ φ.toBinarySchema.denote η x y := by
  have read x := ext_iff_l M wf like B empty U x
  obtain_dep ⟨t,tA⟩ := (read A.val).mp A.property
  have nt : Name_d M B t := tA.elim fun _ h => h.1.1
  obtain_dep ⟨a,ha⟩ := Classical.axiomOfChoice fun i : Fin n => (read (η.bound i).val).mp (η.bound i).property
  obtain_dep ⟨D,sD,tD,aD⟩ := fb_finite_support_l kp nt a (fun i => (ha i).elim fun _ h => h.1.1)
  let ρ : Env M n := ⟨a,fun _ => t⟩
  let η₀ : Env E n := ⟨η.bound,fun _ => A⟩
  let δ := (((ρ.push D).push B).push R).push z
  let ψ : Delta0BinarySchema (n+4) := {
    code := closedₛ[by
      simp -implicitDefEqProofs [Formula.existsMem,Definitional.Formula.FreeClosed,fb_cert_closed_l]] Formula.existsMem (.bound 5) (Formula.existsMem (.bound 5)
      (Formula.existsMem (.bound 2)
        (.conj (kpair0_m (.bound 4) (.bound 2) (.bound 1))
          (.conj (fb_below_m (.bound 7) (.bound 6) (.bound 5) .newest (.bound 1))
            (fb_cert_m φ.toBinarySchema (fun i => .bound ⟨i.val+9,by omega⟩)
              (.bound 7) (.bound 6) (.bound 5) (.bound 8) (.bound 2) .newest (.bound 3))))))
    delta0 := deltaₛ .existsMem _ (.existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..)
      (.conj (fb_below_delta_l ..) (fb_cert_delta_l ..))))) }
  have sat x W : ψ.toBinarySchema.denote δ x W ↔ ∃ s, M.mem s D ∧ ∃ p, M.mem p B ∧
      ∃ q, M.mem q W ∧ KPair_d M x s p ∧ Below_d M B R z q p ∧ Fb_cert_d φ.toBinarySchema ρ B R z D s q W := by
    simp only [ψ,schema_eval,Formula.satisfies_existsMem_iff,Formula.satisfies_conj_iff,
      kpair0_sat_l kp.1,fb_below_sat_l kp.1,fb_cert_sat_l kp.1]
    rfl
  obtain_dep ⟨P,hP⟩ := KP.kprod_exists_l kp D B
  let χ : UnarySchema (n+4) := {code := .existsE ψ.code}
  obtain_dep ⟨L,cut⟩ := sep χ δ P
  have eligible x : M.mem x L ↔ M.mem x P ∧ ∃ W, ψ.toBinarySchema.denote δ x W :=
    cut x
  obtain_dep ⟨C,covers⟩ := KP.collection_exists_d kp ψ δ L
    (fun x hx => ((eligible x).mp hx).2)
  obtain_dep ⟨W,uW⟩ := KP.exists_union kp C
  let σ : Delta0UnarySchema 1 := {code := closedₛ fb_support_m (.bound 1) .newest,delta0 := deltaₛ fb_support_delta_l ..}
  obtain_dep ⟨K,cutK⟩ := KP.separation_exists_d kp σ ⟨fun _ => B,fun _ => B⟩ W
  have family S : M.mem S K ↔ M.mem S W ∧ Fb_support_d M B S :=
    (cutK S).trans (and_congr_right fun _ => readₛ fb_support_sat_l M kp.1 ..)
  obtain_dep ⟨J,uJ⟩ := KP.exists_union kp K
  have sJ : Supp_d M B J := by
    intro s hs p hp
    obtain_dep ⟨S,kS,sS⟩ := (uJ s).mp hs
    have supp := (fb_support_iff_l M).mp ((family S).mp kS).2
    obtain_dep ⟨w,b,c,hw,hb⟩ := supp s sS p hp
    exact ⟨w,b,c,(uJ w).mpr ⟨S,kS,hw⟩,hb⟩
  obtain_dep ⟨b,hb⟩ := g.inhabited
  obtain_dep ⟨I,iI⟩ := KP.exists_singleton kp b
  obtain ⟨τ,pairs⟩ := KP.kprod_exists_l kp J I
  have nτ : Name_d M B τ := name_adjoin_l M (KP.exists_pair kp) (KP.exists_union kp) sJ (fun p hp => by
    obtain_dep ⟨w,jw,c,ic,tag⟩ := (pairs p).mp hp
    exact ⟨w,c,tag,jw,((iI c).mp ic).symm ▸ (g.proper b hb).1⟩)
  obtain_dep ⟨A',vA',_⟩ := val_exists_unique_l M wf like B U nτ
  let A₁ : (E).Domain := ⟨A',(read A').mpr ⟨τ,vA'⟩⟩
  refine ⟨A₁,?_⟩
  intro x hx
  obtain_dep ⟨s,_,sp,_,sx⟩ := (val_mem_l M tA).mp hx
  have sIn := (supp_entry_l M sD tD sp).1
  have truthEnv {w : M.Domain} {y : (E).Domain} (wy : Val_d M B U w y.val) :
      Val_env_d (fun t (x : (E).Domain) => Val_d M B U t x.val) ((ρ.push s).push w) ((η₀.push x).push y) := by
    intro v
    cases v with
    | bound i => exact Fin.cases wy (Fin.cases sx ha) i
    | free _ => exact tA
  have readTruth (y : (E).Domain) :
      φ.toBinarySchema.denote η x y ↔ Formula.satisfies ((η₀.push x).push y) φ.code.erase := by
    exact BinarySchema.denote_iff φ.toBinarySchema η₀ x y
  have evaluate {w S F : M.Domain} {y : (E).Domain}
      (wS : M.mem w S) (sub : M.MemberSubset D S) (supp : Fb_support_d M B S)
      (tab : Fb_eq_table_d M B R z S F) (wy : Val_d M B U w y.val) :
      Eval_d M B R z U (Fb_code_d M B R z S F (fb_code_m φ.code.erase) ((ρ.push s).push w))
        (Formula.satisfies ((η₀.push x).push y) φ.code.erase) := by
    apply fb_delta_eval_l O kp sep g wf like empty ((fb_support_iff_l M).mp supp) tab
      φ.code.erase φ.toBinarySchema.code.closed φ.delta0 ((ρ.push s).push w) ((η₀.push x).push y) ?_ (truthEnv wy)
    intro v
    cases v with
    | bound i => exact Fin.cases wS (Fin.cases (sub s sIn) (fun i => sub _ (aD i))) i
    | free _ => exact sub _ tD
  obtain_dep ⟨y,xy⟩ := total x hx
  obtain_dep ⟨w,wy⟩ := (read y.val).mp y.property
  obtain_dep ⟨S,wS,sS⟩ := wy.elim fun _ h => h.1.1
  obtain_dep ⟨T,uT⟩ := KP.exists_unionOfTwo kp D S
  have sT := fb_supp_union_l sD sS uT
  have sub : M.MemberSubset D T := fun d hd => (uT d).mpr (.inl hd)
  have wT : M.mem w T := (uT w).mpr (.inr wS)
  obtain_dep ⟨F,f⟩ := fb_eq_table_exists_l M kp sep (R := R) (z := z) sT
  have ev := evaluate wT sub ((fb_support_iff_l M).mpr sT) f wy
  obtain_dep ⟨r,hr,force⟩ := ev.2.mpr ((readTruth y).mp xy)
  let γ := (δ.push s).push C
  let ω : UnarySchema (n+6) := {
    code := closedₛ[by
      simp -implicitDefEqProofs [Formula.existsMem,Definitional.Formula.FreeClosed,fb_cert_closed_l]] Formula.existsMem (.bound 1)
      (fb_cert_m φ.toBinarySchema (fun i => .bound ⟨i.val+8,by omega⟩)
        (.bound 6) (.bound 5) (.bound 4) (.bound 7) (.bound 3) (.bound 1) .newest) }
  have win : Defined_d M (fun q => ∃ Z, M.mem Z C ∧ Fb_cert_d φ.toBinarySchema ρ B R z D s q Z) := by
    refine ⟨n+6,ω,γ,fun q => ?_⟩
    simp only [ω,schema_eval,Formula.satisfies_existsMem_iff,fb_cert_sat_l kp.1]
    rfl
  obtain_dep ⟨q,hq,Z,zC,hZ⟩ := generic_pick_sep_l sep g win hr (by
    intro p hp
    have pForce := ev.1.1 r p (g.proper r hr).1 hp force
    obtain ⟨W₁,h₁⟩ := KP.exists_pair kp w T
    obtain ⟨W₂,h₂⟩ := KP.exists_insert kp W₁ F
    obtain_dep ⟨Z,hz⟩ := KP.exists_insert kp W₂ p
    obtain_dep ⟨x,tag⟩ := (kpair_interpretation_l M kp.1 (KP.exists_pair kp)).total s p
    have xP := (hP x).mpr ⟨s,sIn,p,hp.1,tag⟩
    have xL := (eligible x).mpr ⟨xP,Z,(sat x Z).mpr ⟨s,sIn,p,hp.1,p,(hz p).mpr (.inr rfl),tag,
      below_refl_l O hp.1 hp.2.1,w,(hz w).mpr (.inl ((h₂ w).mpr (.inl ((h₁ w).mpr (.inl rfl))))),
      T,(hz T).mpr (.inl ((h₂ T).mpr (.inl ((h₁ T).mpr (.inr rfl))))),
      F,(hz F).mpr (.inl ((h₂ F).mpr (.inr rfl))),wT,sub,(fb_support_iff_l M).mpr sT,f,pForce⟩⟩
    obtain_dep ⟨Z,zC,check⟩ := covers x xL
    obtain_dep ⟨s',_,p',_,q,_,tag',qp,cert⟩ := (sat x Z).mp check
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M tag tag'
    exact ⟨q,qp,Z,zC,cert⟩)
  obtain_dep ⟨w,_,S,sZ,F,_,wS,sub,hS,hF,h⟩ := hZ
  have sK := (family S).mpr ⟨(uW S).mpr ⟨Z,zC,sZ⟩,hS⟩
  have wJ := (uJ w).mpr ⟨S,sK,wS⟩
  obtain_dep ⟨v,wv,_⟩ := val_exists_unique_l M wf like B U ⟨S,wS,(fb_support_iff_l M).mp hS⟩
  let y : (E).Domain := ⟨v,(read v).mpr ⟨w,wv⟩⟩
  obtain_dep ⟨c,tag⟩ := (kpair_interpretation_l M kp.1 (KP.exists_pair kp)).total w b
  exact ⟨y,(val_mem_l M vA').mpr ⟨w,b,⟨c,tag,(pairs c).mpr ⟨w,wJ,b,(iI b).mpr rfl,tag⟩⟩,hb,wv⟩,
    (readTruth y).mpr ((evaluate wS sub hS hF wv).2.mp ⟨q,hq,h⟩)⟩

end YesMetaZFC.Model.Forcing.Internal
