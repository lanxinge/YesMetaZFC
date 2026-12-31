import YesMetaZFC.Model.Forcing.Applications.Cohen.SparseTheory
import YesMetaZFC.Model.SetTheory.Multiverse.WindowType

/-! # 同型的有限改动、分离的 Cohen 世界与同时实现的内部表 -/
namespace YesMetaZFC.Model.Forcing.Internal.SparseCohen
open YesMetaZFC.SetTheory YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.Internal YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Multiverse.SparseTrace
open YesMetaZFC.SetTheory.Multiverse
universe u
variable {M : Structure.{u}} {n : Nat} {ω Y B R o l : M.Domain}

namespace Coin
variable {Z : M.Models ZF} (c : Coin M Z ω Y B R o l)
  {U : M.Domain → Prop} {a : Fin n → M.Domain}
  {T : Formula 1 (n+1) → Prop}

include c in
private theorem pull_pointed_l (G : Generic_d M B R B U)
    {F} (aut : Aut_d M B R B F) {x : M.Domain → Prop}
    (p : Pointed_l M Z ω B R a x T (Pull_generic_d M F U))
    (e : M.Domain → (extension_l M Z B R B U).Domain)
    (ground : ∀ i, Gval_d M B R B U i (e i)) {X}
    (row : ∀ y, (extension_l M Z B R B U).mem y X ↔ ∃ i, M.mem i ω ∧ x i ∧ e i = y) :
    ∀ φ, φ.FreeClosed → (Formula.satisfies (row_l (fun i => e (a i)) X) φ ↔ T φ) := by
  let V := Pull_generic_d M F U
  let E := extension_l M Z B R B U
  let L := extension_l M Z B R B V
  obtain ⟨_,j,mem,inj,onto,fixg,_⟩ := aut_extension_l c.order Z aut G
  obtain ⟨f,_,_,values,η,args,read,truth⟩ := p
  have fixed i : j (f i) = e i :=
    Gval_d.unique_l c.order Z G ((fixg i _).mp (values _)) (ground i)
  have val : j (η.bound 0) = X := by
    apply (preserves_zf_l c.order Z G).1.eq_of_same_members
    intro y
    obtain ⟨b,rfl⟩ := onto y
    refine (mem _ _).symm.trans ((read _).trans (Iff.trans ?_ (row _).symm))
    exact exists_congr fun i => and_congr_right fun _ => and_congr_right fun _ =>
      (show f i = b ↔ e i = j b by rw [← fixed i]; exact inj.eq_iff.symm)
  intro φ fc
  have eq : (image_env_l j η).bound = (row_l (fun i => e (a i)) X).bound := by
    funext i
    refine Fin.cases val (fun k => ?_) i
    exact (congrArg j (args k)).trans (fixed _)
  exact ((formula_image_l j onto mem φ η).trans (Formula.closed_env_l φ fc eq)).symm.trans (truth φ fc)

include c in
private theorem variant_type_l (G : Generic_d M B R B U)
    {q d} (inG : U q) (dw : M.mem d ω) (bound : ∀ i v, Entry_d M i v q → M.mem i d)
    (law : ∀ {V}, Generic_d M B R B V → V q → ∀ {x},
      (∀ i, M.mem i ω → (Bit_l M l V i ↔ x i)) → Pointed_l M Z ω B R a x T V)
    (e : M.Domain → (extension_l M Z B R B U).Domain) (inj : Function.Injective e)
    (full : ∀ b y, (extension_l M Z B R B U).mem y (e b) ↔ ∃ i, M.mem i b ∧ e i = y)
    (ground : ∀ i, Gval_d M B R B U i (e i)) {X}
    (row : ∀ y, (extension_l M Z B R B U).mem y X ↔
      ∃ i, M.mem i ω ∧ Bit_l M l U i ∧ e i = y)
    {W} (v : Variant_d (e ω) (e d) X W) :
    ∀ φ, φ.FreeClosed → (Formula.satisfies (row_l (fun i => e (a i)) W) φ ↔ T φ) := by
  let E := extension_l M Z B R B U
  have ext := preserves_zf_l c.order Z G
  have w := image_omega_kp_l e inj full Z (ZF.modelsKP ext) c.nat
  obtain ⟨sub,agree,m,mw,lim⟩ := v
  obtain ⟨k,kw,rfl⟩ := (full ω _).mp mw
  letₛ D := ⟪i ∈ ⌜e ω⌝ₛ | ¬ (i ∈ X ↔ i ∈ W)⟫ via ext
  have small : E.MemberSubset D (e k) :=
    fun i h => lim i ((hD _).mp h).1 ((hD _).mp h).2
  obtain ⟨S,_,eq⟩ := image_finite_subset_pull_l Z ext e inj full c.nat w kw small
  have mask i (iw : M.mem i ω) : M.mem i S ↔ ¬ (E.mem (e i) X ↔ E.mem (e i) W) := by
    have r : E.mem (e i) (e S) ↔ M.mem i S := by
      refine (full S _).trans ⟨?_,fun t => ⟨i,t,rfl⟩⟩
      rintro ⟨j,m,p⟩
      exact inj p ▸ m
    rw [← r,eq,hD,and_iff_right ((full _ _).mpr ⟨i,iw,rfl⟩)]
  have kept := c.keep_l G inG (A := fun i => M.mem i S) (by
    intro i v a t
    have id := bound _ _ a
    exact (mask _ (c.nat.transitive (ZF.modelsKP Z) _ dw _ id)).mp t
      (agree _ ((full _ _).mpr ⟨i,id,rfl⟩)))
  let x i := E.mem (e i) W
  have p : Pointed_l M Z ω B R a x T (Turn_l M B o l U (fun i => M.mem i S)) := by
    apply law (c.old_l G S) kept
    intro i iw
    have bit : E.mem (e i) X ↔ Bit_l M l U i := by
      refine (row _).trans ⟨?_,fun t => ⟨i,iw,t,rfl⟩⟩
      rintro ⟨j,_,m,r⟩
      exact inj r ▸ m
    rw [c.read_turn_l G (c.old_l G S) iw,Diff_l,mask i iw,← bit]
    by_cases b : E.mem (e i) X <;> simp [b,x]
  obtain ⟨F,aut,eqV⟩ := c.old_aut_l U S
  rw [eqV] at p
  apply c.pull_pointed_l G aut p e ground
  intro y
  constructor
  · intro yW
    obtain ⟨i,iw,rfl⟩ := (full ω y).mp (sub y yW)
    exact ⟨i,iw,yW,rfl⟩
  · rintro ⟨i,_,m,rfl⟩
    exact m

include c in
/-- 一个旧条件的支撑上界同时适用于全部标准公式及全部内部有界改动。 -/
theoremₛ uniform_l (sat : Mv_saturated_d (FirstOrderSemantics.model_l M))
    (G : Generic_d M B R B U) (a : Fin n → M.Domain) {b} (bw : M.mem b ω) :
    let E := extension_l M Z B R B U
    ∃ q d T, U q ∧ M.mem d ω ∧ M.MemberSubset b d ∧
      (∀ {V}, Generic_d M B R B V → V q → ∀ {x},
        (∀ i, M.mem i ω → (Bit_l M l V i ↔ x i)) → Pointed_l M Z ω B R a x T V) ∧
      ∃ e : M.Domain → E.Domain, Function.Injective e ∧
        (∀ b y, E.mem y (e b) ↔ ∃ i, M.mem i b ∧ e i = y) ∧
        (∀ i, Gval_d M B R B U i (e i)) ∧
        ∃ X, (∀ y, E.mem y X ↔ ∃ i, M.mem i ω ∧ Bit_l M l U i ∧ e i = y) ∧
          Uniform_l E (e ω) (e d) X (fun i => e (a i)) ∧
          ∀ φ, φ.FreeClosed → (Formula.satisfies (row_l (fun i => e (a i)) X) φ ↔ T φ) := by
  obtain ⟨q,S,inG,law⟩ := c.cone_l sat G a
  obtain ⟨m,mw,bd⟩ := c.support_l (G.proper _ inG).1
  obtain ⟨d,dw,md,dd⟩ := joint_bound_l Z c.nat mw bw
  obtain ⟨e,inj,full,ground,η,args,row,truth⟩ :=
    law G inG (x := Bit_l M l U) (fun _ _ => Iff.rfl)
  let X := η.bound 0
  have trueX φ (fc : φ.FreeClosed) : Formula.satisfies (row_l (fun i => e (a i)) X) φ ↔ S φ := by
    refine Iff.trans (Formula.closed_env_l φ fc ?_) (truth φ fc)
    exact funext fun i => Fin.cases rfl (fun k => (args k).symm) i
  refine ⟨q,d,S,inG,dw,dd,law,e,inj,full,ground,X,row,?_,trueX⟩
  intro W v φ fc
  exact (c.variant_type_l G inG dw (fun i t h => md i (bd i t h)) law e inj full ground row v φ fc).trans
    (trueX φ fc).symm

open WindowPower

/-- 在同一个原始扩张的一次超幂里，给出全部消息的内部有限表。
表中的每一行仍以同一组原参数满足同一个完整标准型。 -/
defₛ Packed_l (E : Structure.{u}) (ν : E.Domain) (h : Nat → E.Domain)
    (X : E.Domain) (a : Fin n → E.Domain) (T : Formula 1 (n+1) → Prop) : Prop :=
  ∃ D : Filter Nat, D.IsUltrafilter ∧ (∀ k, D.sets (fun i => k ≤ i)) ∧
    let W := world E D
    let j := diag E D
    W.Models ZFC ∧ Pe_d j ∧ W.IsOmega (j ν) ∧ (∀ r, Mv_ssy_d W r) ∧
    (∃ b, W.mem b (j ν) ∧ ∀ i, E.mem i ν → W.mem (j i) b) ∧
    ∃ I F, ExactTable_l W I (j ν) (fun k => j (h k)) (j X) F ∧
      ∀ Y, W.mem Y F → ∀ φ, φ.FreeClosed →
        (Formula.satisfies (row_l (fun i => j (a i)) Y) φ ↔ T φ)

theoremₛ pack_l (W : M.Models ZFC) (hw : M.IsOmega ω) {d X h}
    (marks : Marks_l M ω h) (cut : M.mem d (h 0)) (same : Uniform_l M ω d X a)
    (typeX : ∀ φ, φ.FreeClosed → (Formula.satisfies (row_l a X) φ ↔ T φ)) :
    Packed_l M ω h X a T := by
  obtain ⟨D,u,tail⟩ := YesMetaZFC.Logic.FirstOrder.Ultrapower.tail_ultrafilter_l
  have z := ZFC.models_zf_l (zfc_l W u)
  let I := kp_pair_l (ZF.modelsKP z)
  obtain ⟨F,all,law⟩ := same.table_l W hw marks cut u tail I
  refine ⟨D,u,tail,zfc_l W u,elementary_l W u,omega_l W u hw,?_,
    ⟨point M D h,height_l W hw marks tail⟩,I,F,all,?_⟩
  · apply full_system_l z (omega_l W u hw) I (increasing_l u marks) (A := diag M D X)
    intro r
    obtain ⟨Y,_,p⟩ := all.cover r
    exact ⟨Y,p⟩
  · exact fun Y yf φ fc => ((law Y yf).2 φ fc).trans (typeX φ fc)

/-- 从任意指定的实际 Cohen 泛型出发，同一列标记既可在原自然数序上
得到精确的尾相等障碍，又可在一次初等扩大后得到全体同型的合法行。 -/
theoremₛ separate_and_pack_l (W : M.Models ZFC)
    (coin : Coin M (ZFC.models_zf_l W) ω Y B R o l)
    (count : ∃ d : Nat → M.Domain, Function.Surjective d)
    (sat : Mv_saturated_d (FirstOrderSemantics.model_l M))
    (G : Generic_d M B R B U) (a : Fin n → M.Domain) {b} (bw : M.mem b ω) :
    let z := ZFC.models_zf_l W
    let E := extension_l M z B R B U
    let x := Bit_l M l U
    ∃ h T, Marks_l M ω h ∧ (∀ k, M.mem b (h k)) ∧
      (∀ r : Nat → Prop,
        let y := Twist_l h x r
        Added_l M W ω B R l y ∧
          ∃ V, Generic_d M B R B V ∧ (∀ i, M.mem i ω → (Bit_l M l V i ↔ y i)) ∧
            Pointed_l M z ω B R a y T V) ∧
      (∀ r t, Together_l M ω (Twist_l h x r) (Twist_l h x t) ↔ TailEq_l r t) ∧
      (∀ r t, Together_l M ω (Twist_l h x (repeat_l r)) (Twist_l h x (repeat_l t)) ↔ r = t) ∧
      E.Models ZFC ∧ (∀ r, Mv_ssy_d E r ↔ Mv_ssy_d M r) ∧
      ∃ e : M.Domain → E.Domain, Function.Injective e ∧
        (∀ i, Gval_d M B R B U i (e i)) ∧
        (∀ d y, E.mem y (e d) ↔ ∃ i, M.mem i d ∧ e i = y) ∧
        E.IsOmega (e ω) ∧ Marks_l E (e ω) (fun k => e (h k)) ∧
        ∃ X, (∀ y, E.mem y X ↔ ∃ i, M.mem i ω ∧ x i ∧ e i = y) ∧
          (∀ φ, φ.FreeClosed → (Formula.satisfies (row_l (fun i => e (a i)) X) φ ↔ T φ)) ∧
          Packed_l E (e ω) (fun k => e (h k)) X (fun i => e (a i)) T := by
  let z := ZFC.models_zf_l W
  let E := extension_l M z B R B U
  let x := Bit_l M l U
  let kp := ZF.modelsKP z
  have ns := gh_nonstandard_l kp coin.nat sat
  obtain ⟨q,d,T,inG,dw,bd,law,e,inj,full,ground,X,row,uniform,typeX⟩ :=
    coin.uniform_l sat G a bw
  obtain ⟨h,marks,above,all⟩ := coin.anchored_l count G inG dw
  have high k : M.mem b (h k) := by
    have ord := coin.nat.isOrdinal kp
    rcases ord.compare_eq_l z.1 bw dw with eq | l | l
    · exact eq.symm ▸ above k
    · exact (ord.mem (marks.inside k)).transitive _ (above k) _ l
    · exact (KP.mem_irrefl_d kp _ (bd _ l)).elim
  have ready (r : Nat → Prop) :
      Added_l M W ω B R l (Twist_l h x r) ∧
        ∃ V, Generic_d M B R B V ∧ (∀ i, M.mem i ω → (Bit_l M l V i ↔ Twist_l h x r i)) ∧
          Pointed_l M z ω B R a (Twist_l h x r) T V := by
    obtain ⟨V,g,v,p⟩ := all r
    exact ⟨coin.added_l W ns g p,V,g,p,law g v p⟩
  have link r := together_iff_l coin.nat ns marks (ready r).1
  have ext := preserves_zfc_l coin.order W G
  have we := image_omega_kp_l e inj full z (ZF.modelsKP (ZFC.models_zf_l ext)) coin.nat
  have lift {i j} (m : M.mem i j) : E.mem (e i) (e j) := (image_member_l e inj full).mpr m
  have emarks : Marks_l E (e ω) (fun k => e (h k)) := by
    refine ⟨fun i => lift (marks.inside _),fun i j l => lift (marks.inc i j l),?_⟩
    intro y yw
    obtain ⟨i,iw,rfl⟩ := (full _ _).mp yw
    obtain ⟨k,m⟩ := marks.high _ iw
    exact ⟨k,lift m⟩
  exact ⟨h,T,marks,high,ready,link,fun r t => (link _ _).trans (repeat_iff_l r t),
    ext,fun r => (ssy_forcing_l z coin.nat ns coin.order G r).symm,
    e,inj,ground,full,we,emarks,X,row,typeX,pack_l ext we emarks (lift (above 0)) uniform typeX⟩

end Coin
end YesMetaZFC.Model.Forcing.Internal.SparseCohen
