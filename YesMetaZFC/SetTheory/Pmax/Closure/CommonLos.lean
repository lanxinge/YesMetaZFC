import YesMetaZFC.SetTheory.Pmax.Closure.CommonTruth
import YesMetaZFC.Model.SetTheory.Source.Basic
import YesMetaZFC.SetTheory.Definitional.Project.PureLift

/-! # 全跨行代表族的 Łoś 对应 -/
namespace YesMetaZFC.SetTheory.Pmax
open Definitional.Project InnerModel Internal FilterZF
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

private noncomputable def Cl_large_d (U : M.Domain) (p : M.Domain → Prop) : Prop :=
  ∃ A, M.mem A U ∧ ∀ i, M.mem i A → p i

private theorem cl_large_congr_l {δ U : M.Domain} (base : Base_d δ U) {p q : M.Domain → Prop}
    (eq : ∀ i, M.mem i δ → (p i ↔ q i)) : Cl_large_d U p ↔ Cl_large_d U q :=
  ⟨fun ⟨A,hA,h⟩ => ⟨A,hA,fun i hi => (eq i (base.bounds A hA i hi)).mp (h i hi)⟩,
    fun ⟨A,hA,h⟩ => ⟨A,hA,fun i hi => (eq i (base.bounds A hA i hi)).mpr (h i hi)⟩⟩

private theorem cl_large_and_l {δ U : M.Domain} (base : Base_d δ U) (p q : M.Domain → Prop) :
    Cl_large_d U (fun i => p i ∧ q i) ↔ Cl_large_d U p ∧ Cl_large_d U q := by
  constructor
  · rintro ⟨A,au,h⟩
    exact ⟨⟨A,au,fun i hi => (h i hi).1⟩,⟨A,au,fun i hi => (h i hi).2⟩⟩
  · rintro ⟨⟨A,au,h⟩,⟨B,bu,g⟩⟩
    obtain_dep ⟨C,cu,ca,cb⟩ := base.meet A B au bu
    exact ⟨C,cu,fun i hi => ⟨h i (ca i hi),g i (cb i hi)⟩⟩

private theorem cl_large_not_l {X δ U A B : M.Domain} (u : Sf_ultra_d X δ U) (aX : M.mem A X) (bX : M.mem B X)
    {p : M.Domain → Prop} (a : ∀ i, M.mem i A ↔ M.mem i δ ∧ p i)
    (b : ∀ i, M.mem i B ↔ M.mem i δ ∧ ¬ p i) : Cl_large_d U (fun i => ¬ p i) ↔ ¬ Cl_large_d U p := by
  have ac i : M.mem i B ↔ M.mem i δ ∧ ¬ M.mem i A := (b i).trans (and_congr_right fun hi =>
    ⟨fun hp ha => hp ((a i).mp ha).2,fun ha hp => ha ((a i).mpr ⟨hi,hp⟩)⟩)
  constructor
  · intro hn hy
    obtain_dep ⟨S,su,hs⟩ := (cl_large_and_l u.base _ _).mpr ⟨hy,hn⟩
    obtain_dep ⟨i,hi⟩ := u.proper S su
    exact (hs i hi).2 (hs i hi).1
  · intro hn
    rcases u.decides A B aX (fun i hi => ((a i).mp hi).1) bX ac with au | bu
    · exact (hn ⟨A,au,fun i hi => ((a i).mp hi).2⟩).elim
    · exact ⟨B,bu,fun i hi => ((b i).mp hi).2⟩

private theorem cl_point_eval_l {δ Y R : M.Domain} (ne : ∃ x, M.mem x Y) {n m} {f : Fin n → M.Domain}
    (fn : ∀ i, Fn0_d δ Y (f i)) (φ : Formula 1 (n+m)) (closed : φ.FreeClosed)
    (a : Fin m → (smdl_structure_l I (R := R) ne).Domain) {s : M.Domain}
    (v : Fin n → (smdl_structure_l I (R := R) ne).Domain) (vv : ∀ i, Rd_entry_d s (v i).val (f i))
    (g : Nat → (smdl_structure_l I (R := R) ne).Domain) :
    Cl_point_truth_d Z ne φ f a s ↔ Formula.satisfies ⟨Fin.addCases v a,g⟩ φ := by
  constructor
  · rintro ⟨w,ww,h⟩
    have eq : w = v := funext fun i => Subtype.ext ((fn0_function_l K (fn i)).1.2 s _ _ (ww i) (vv i))
    exact eq ▸ h g
  · intro h
    exact ⟨v,vv,fun g' => (Formula.closed_env_l φ closed
      (ρ := ⟨Fin.addCases v a,g⟩) (η := ⟨Fin.addCases v a,g'⟩) rfl).mp h⟩

private noncomputable def cl_none_l {α : Sort _} : Fin 0 → α := fun i => i.elim0

private theorem cl_row_point_l {δ Y R : M.Domain} (ne : ∃ x, M.mem x Y) {n} {f : Fin n → M.Domain}
    (fn : ∀ i, Fn0_d δ Y (f i)) (φ : Formula 1 n) (closed : φ.FreeClosed) {s : M.Domain}
    (v : Fin n → (smdl_structure_l I (R := R) ne).Domain) (vv : ∀ i, Rd_entry_d s (v i).val (f i))
    (g : Nat → (smdl_structure_l I (R := R) ne).Domain) :
    Cl_point_truth_d Z (R := R) ne (n := n) (m := 0) φ f cl_none_l s ↔ Formula.satisfies ⟨v,g⟩ φ := by
  let D := (smdl_structure_l I (R := R) ne).Domain
  have eq : Fin.addCases (motive := fun _ => D) v (cl_none_l : Fin 0 → D) = v := by
    funext i
    exact Fin.addCases (fun j => Fin.addCases_left j) (fun j => j.elim0) i
  simpa only [eq] using cl_point_eval_l Z ne (n := n) (m := 0) fn φ closed cl_none_l v vv g

private noncomputable def cl_witness_places_l (n : Nat) : Fin (n+1) → Fin (n+1) := Fin.cases (Fin.last n) Fin.castSucc

private theorem cl_witness_point_l {δ Y R : M.Domain} (ne : ∃ x, M.mem x Y) {n} {f : Fin n → M.Domain}
    (fn : ∀ i, Fn0_d δ Y (f i)) (φ : Formula 1 (n+1)) (closed : φ.FreeClosed) {s : M.Domain}
    (v : Fin n → (smdl_structure_l I (R := R) ne).Domain) (vv : ∀ i, Rd_entry_d s (v i).val (f i))
    (x : (smdl_structure_l I (R := R) ne).Domain) (g : Nat → (smdl_structure_l I (R := R) ne).Domain) :
    Cl_point_truth_d Z ne (φ.rename (cl_witness_places_l n)) f (fun _ => x) s ↔
      Formula.satisfies ⟨Fin.cases x v,g⟩ φ := by
  refine (cl_point_eval_l Z ne fn _ (Definitional.Formula.freeClosed_rename .. |>.mpr closed)
    (fun _ => x) v vv g).trans ?_
  rw [Formula.satisfies_rename]
  apply Formula.closed_env_l φ closed
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · have e : Fin.last n = (0 : Fin 1).natAdd n := Fin.ext (by simp)
    change Fin.addCases v (fun _ : Fin 1 => x) (Fin.last n) = x
    rw [e]
    exact Fin.addCases_right 0
  · have e : j.castSucc = j.castAdd 1 := Fin.ext rfl
    change Fin.addCases v (fun _ : Fin 1 => x) j.castSucc = v j
    rw [e]
    exact Fin.addCases_left j

/-- 保留纯成员原子，把布尔联结词与全称量词归到否定、合取和存在。 -/
private noncomputable def cl_los_normal_m : {n : Nat} → Formula 0 n → Formula 1 n
  | _, .truth => .truth
  | _, .falsum => .falsum
  | _, .mem x y => .mem x y
  | _, .atom _ h _ => (Nat.not_lt_zero _ h).elim
  | _, .neg φ => .neg (cl_los_normal_m φ)
  | _, .conj φ ψ => .conj (cl_los_normal_m φ) (cl_los_normal_m ψ)
  | _, .disj φ ψ => .neg (.conj (.neg (cl_los_normal_m φ)) (.neg (cl_los_normal_m ψ)))
  | _, .imp φ ψ => .neg (.conj (cl_los_normal_m φ) (.neg (cl_los_normal_m ψ)))
  | _, .iff φ ψ => .conj (.neg (.conj (cl_los_normal_m φ) (.neg (cl_los_normal_m ψ))))
    (.neg (.conj (cl_los_normal_m ψ) (.neg (cl_los_normal_m φ))))
  | _, .existsE φ => .existsE (cl_los_normal_m φ)
  | _, .forallE φ => .neg (.existsE (.neg (cl_los_normal_m φ)))

private theorem cl_los_normal_sat_l {n} (φ : Formula 0 n) (ρ : Env M n) :
    Formula.satisfies ρ (cl_los_normal_m φ) ↔ Formula.satisfies ρ (pure_raise_m φ) := by
  classical
  induction φ <;> simp only [cl_los_normal_m,pure_raise_m,Formula.satisfies_neg_iff,Formula.satisfies_conj_iff,
    Formula.satisfies_disj_iff,Formula.satisfies_imp_iff,Formula.satisfies_iff_iff,Formula.satisfies_exists_iff,
    Formula.satisfies_forall_iff, *]
  case disj => exact Classical.not_and_iff_not_or_not.trans (or_congr Classical.not_not Classical.not_not)
  case imp => exact ⟨fun h hp => Classical.byContradiction fun hq => h ⟨hp,hq⟩,fun h ⟨p,q⟩ => q (h p)⟩
  case iff => exact ⟨fun h => ⟨fun p => Classical.byContradiction fun q => h.1 ⟨p,q⟩,
    fun q => Classical.byContradiction fun p => h.2 ⟨q,p⟩⟩,
    fun h => ⟨fun ⟨p,q⟩ => q (h.mp p),fun ⟨q,p⟩ => p (h.mpr q)⟩⟩
  case forallE => simp only [not_exists,Classical.not_not]

/-- 同一共同商的整行语义使用跨行代表。见证选择在更晚工作行完成，仍取旧载体中的值。 -/
theorem cl_common_los_l {ω δ X Y S c U R G o P C T W : M.Domain} (hw : M.IsOmega ω)
    (cover : Cl_work_cover_d Z ω δ X) (src : Smem_d I c Y S) (tr : M.TransitiveSet Y)
    (yX : M.mem Y X) (dX : M.mem δ X) (u : Sf_ultra_d X δ U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R o G P C T)
    (row : ∀ x, M.mem x W ↔ ∃ f, M.mem f G ∧ Fn0_d δ Y f ∧ Rd_entry_d f x P)
    (ne : ∃ x, M.mem x W) {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (f : Fin n → M.Domain) (fg : ∀ i, M.mem (f i) G) (fn : ∀ i, Fn0_d δ Y (f i))
    (η : Env (smdl_structure_l I (R := T) ne) n) (edge : ∀ i, Rd_entry_d (f i) (η.bound i).val P) :
    Formula.satisfies η φ ↔ ∃ A, M.mem A U ∧ ∀ s, M.mem s A →
      Cl_point_truth_d Z (R := S) src.1.2.1 (m := 0) φ f cl_none_l s := by
  classical
  let L := smdl_structure_l I (R := S) src.1.2.1
  let N := smdl_structure_l I (R := T) ne
  obtain_dep ⟨z,zy⟩ := src.1.2.1
  let γ : Nat → L.Domain := fun _ => ⟨z,zy⟩
  let good {n} (φ : Formula 1 n) (f : Fin n → M.Domain) (s : M.Domain) :=
    Cl_point_truth_d Z (R := S) src.1.2.1 (m := 0) φ f cl_none_l s
  have point {n} {f : Fin n → M.Domain} (fn : ∀ i, Fn0_d δ Y (f i)) {s} (sd : M.mem s δ) :
      ∃ v : Fin n → L.Domain, ∀ i, Rd_entry_d s (v i).val (f i) := by
    apply Classical.axiomOfChoice (r := fun (i : Fin n) (x : L.Domain) => Rd_entry_d s x.val (f i))
    intro i
    obtain_dep ⟨x,hx,ix⟩ := (fn i).2.1 s sd
    exact ⟨⟨x,hx⟩,ix⟩
  have eval {n} {f : Fin n → M.Domain} (fn : ∀ i, Fn0_d δ Y (f i)) (φ : Formula 1 n)
      (closed : φ.FreeClosed) {s} {v : Fin n → L.Domain} (ev : ∀ i, Rd_entry_d s (v i).val (f i)) :
      good φ f s ↔ Formula.satisfies ⟨v,γ⟩ φ := cl_row_point_l Z src.1.2.1 fn φ closed v ev γ
  have truth {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (f : Fin n → M.Domain) (fg : ∀ i, M.mem (f i) G) :
      ∃ A, M.mem A X ∧ ∀ s, M.mem s A ↔ M.mem s δ ∧ good φ f s := by
    exact cl_common_truth_l Z cover src tr yX dX (n := n) (m := 0) φ closed f
      (fun i => ((pool (f i)).mp (fg i)).1) cl_none_l
  have not' {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (f : Fin n → M.Domain)
      (fg : ∀ i, M.mem (f i) G) (fn : ∀ i, Fn0_d δ Y (f i)) :
      Cl_large_d U (fun s => ¬ good φ f s) ↔ ¬ Cl_large_d U (good φ f) := by
    obtain_dep ⟨A,hA,aa⟩ := truth φ closed f fg
    obtain_dep ⟨B,hB,bb⟩ := truth (.neg φ) closed f fg
    refine cl_large_not_l u hA hB aa (fun s => (bb s).trans (and_congr_right fun sd => ?_))
    obtain_dep ⟨v,ev⟩ := point fn sd
    exact (eval fn (.neg φ) closed ev).trans ((Formula.satisfies_neg_iff ..).trans (not_congr (eval fn φ closed ev).symm))
  let E := fun {n} (φ : Formula 1 n) => ∀ (f : Fin n → M.Domain), (∀ i, M.mem (f i) G) →
    (∀ i, Fn0_d δ Y (f i)) → ∀ (η : Env N n), (∀ i, Rd_entry_d (f i) (η.bound i).val P) →
      (Formula.satisfies η φ ↔ Cl_large_d U (good φ f))
  have ex {n} (φ : Formula 1 (n+1)) (closed : φ.FreeClosed) (ih : E φ) : E (.existsE φ) := by
    intro f fg fn η edge
    rw [Formula.satisfies_exists_iff]
    constructor
    · rintro ⟨x,hx⟩
      obtain_dep ⟨g,gg,gf,gx⟩ := (row x.val).mp x.property
      obtain_dep ⟨B,bu,large⟩ := (ih (Fin.cases g f) (Fin.cases gg fg) (Fin.cases gf fn) (η.push x) (Fin.cases gx edge)).mp hx
      refine ⟨B,bu,fun s sb => ?_⟩
      obtain_dep ⟨v,ev⟩ := point (f := Fin.cases g f) (Fin.cases gf fn) (u.base.bounds B bu s sb)
      have eq : (⟨(fun j : Fin n => v j.succ),γ⟩ : Env L n).push (v 0) = ⟨v,γ⟩ := by
        rw [Env.mk.injEq]
        exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
      exact (eval fn (.existsE φ) closed (fun i => ev i.succ)).mpr
        ((Formula.satisfies_exists_iff ..).mpr ⟨v 0,eq.symm ▸ (eval (f := Fin.cases g f) (Fin.cases gf fn) φ closed ev).mp (large s sb)⟩)
    · rintro ⟨B,bu,large⟩
      obtain_dep ⟨A,aX,aa⟩ := truth (.existsE φ) closed f fg
      have au := u.upward B A bu aX (fun s sa => ((aa s).mp sa).1)
        (fun s sb => (aa s).mpr ⟨u.base.bounds B bu s sb,large s sb⟩)
      have cl : (φ.rename (cl_witness_places_l n)).FreeClosed := (Definitional.Formula.freeClosed_rename ..).mpr closed
      obtain_dep ⟨g,gX,gf,choice⟩ := cl_common_witness_l Z hw cover src tr yX dX aX _ cl f
        (fun i => ((pool (f i)).mp (fg i)).1) (fun s sd sa => by
          obtain_dep ⟨v,ev⟩ := point fn sd
          obtain_dep ⟨x,hx⟩ := (Formula.satisfies_exists_iff ..).mp
            ((eval fn (.existsE φ) closed ev).mp ((aa s).mp sa).2)
          have e : (⟨v,γ⟩ : Env L n).push x = ⟨Fin.cases x v,γ⟩ := by
            rw [Env.mk.injEq]
            exact ⟨funext (Fin.cases rfl (fun _ => rfl)),rfl⟩
          exact ⟨x,(cl_witness_point_l Z src.1.2.1 fn φ closed v ev x γ).mpr (e ▸ hx)⟩)
      have gg := (pool g).mpr ⟨gX,gf.mono_target_l (fun x xy => by
        obtain_dep ⟨D,d,S,J,Q,sub,own,work⟩ := cover [Y] (by simpa using yX)
        exact sub x (work.transitive Y (own Y (by simp)) x xy))⟩
      obtain_dep ⟨x,_,gx⟩ := model.map.projection.2.2 g gg
      let w : N.Domain := ⟨x,(row x).mpr ⟨g,gg,gf,gx⟩⟩
      refine ⟨w,(ih (Fin.cases g f) (Fin.cases gg fg) (Fin.cases gf fn) (η.push w) (Fin.cases gx edge)).mpr
        ⟨A,au,fun s sa => ?_⟩⟩
      have sd := ((aa s).mp sa).1
      obtain_dep ⟨v,ev⟩ := point fn sd
      obtain_dep ⟨y,yy,sy⟩ := gf.2.1 s sd
      let t : L.Domain := ⟨y,yy⟩
      exact (eval (f := Fin.cases g f) (Fin.cases gf fn) φ closed (v := Fin.cases t v) (Fin.cases sy ev)).mpr
        ((cl_witness_point_l Z src.1.2.1 fn φ closed v ev t γ).mp (choice s t sa sy))
  have neg {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (ih : E φ) : E (.neg φ) := by
    intro f fg fn η edge
    rw [Formula.satisfies_neg_iff,ih f fg fn η edge]
    refine (not' φ closed f fg fn).symm.trans (cl_large_congr_l u.base fun s sd => ?_)
    obtain_dep ⟨v,ev⟩ := point fn sd
    exact (not_congr (eval fn φ closed ev)).trans ((Formula.satisfies_neg_iff ..).symm.trans (eval fn (.neg φ) closed ev).symm)
  have conj' {n} (φ ψ : Formula 1 n) (cφ : φ.FreeClosed) (cψ : ψ.FreeClosed) (ih : E φ) (jh : E ψ) : E (.conj φ ψ) := by
    intro f fg fn η edge
    refine (Formula.satisfies_conj_iff ..).trans ((and_congr (ih f fg fn η edge)
      (jh f fg fn η edge)).trans ((cl_large_and_l u.base _ _).symm.trans (cl_large_congr_l u.base fun s sd => ?_)))
    obtain_dep ⟨v,ev⟩ := point fn sd
    exact (and_congr (eval fn φ cφ ev) (eval fn ψ cψ ev)).trans
      ((Formula.satisfies_conj_iff ..).symm.trans (eval fn (.conj φ ψ) ⟨cφ,cψ⟩ ev).symm)
  have core {n} (φ : Formula 0 n) (closed : φ.FreeClosed) : (cl_los_normal_m φ).FreeClosed ∧ E (cl_los_normal_m φ) := by
    induction φ <;> simp only [Definitional.Formula.FreeClosed] at closed
    case falsum =>
      refine ⟨trivial,?_⟩
      intro f fg fn η edge
      refine (Formula.satisfies_falsum_iff ..).trans ?_
      exact iff_of_false id (fun ⟨A,au,h⟩ => by
        obtain_dep ⟨s,sa⟩ := u.proper A au
        obtain_dep ⟨v,ev⟩ := point fn (u.base.bounds A au s sa)
        exact (Formula.satisfies_falsum_iff ..).mp ((eval fn .falsum closed ev).mp (h s sa)))
    case truth =>
      refine ⟨trivial,?_⟩
      intro f fg fn η edge
      refine (Formula.satisfies_truth_iff ..).trans ⟨fun _ => ⟨δ,u.base.top,fun s sd => ?_⟩,fun _ => True.intro⟩
      obtain_dep ⟨v,ev⟩ := point fn sd
      exact (eval fn .truth closed ev).mpr ((Formula.satisfies_truth_iff ..).mpr True.intro)
    case atom s h ts => exact (Nat.not_lt_zero _ h).elim
    case mem a b =>
      refine ⟨closed,?_⟩
      intro f fg fn η edge
      cases a with
      | free i => simp at closed
      | bound i =>
        cases b with
        | free j => simp at closed
        | bound j =>
          refine (Formula.satisfies_mem_iff ..).trans ((model.relation _ _ _ _ (edge i) (edge j)).trans ?_)
          constructor
          · rintro ⟨A,au,h⟩
            refine ⟨A,au,fun s sa => ?_⟩
            obtain_dep ⟨v,ev⟩ := point fn (u.base.bounds A au s sa)
            obtain_dep ⟨x,_,y,_,sx,sy,xy⟩ := h s sa
            have xi := (fn0_function_l K (fn i)).1.2 s _ _ sx (ev i)
            have yj := (fn0_function_l K (fn j)).1.2 s _ _ sy (ev j)
            have mem := ((cl_mem_graph_l K rel).mp xy).2.2
            exact (eval fn (.mem (.bound i) (.bound j)) closed ev).mpr ((Formula.satisfies_mem_iff ..).mpr
              ((smem_member_l I src.1 src.2 (v i) (v j)).mpr (xi ▸ yj ▸ mem)))
          · rintro ⟨A,au,h⟩
            refine ⟨A,au,fun s sa => ?_⟩
            obtain_dep ⟨v,ev⟩ := point fn (u.base.bounds A au s sa)
            have xX x (xy : M.mem x Y) : M.mem x X := by
              obtain_dep ⟨D,d,S,J,Q,sub,own,work⟩ := cover [Y] (by simpa using yX)
              exact sub x (work.transitive Y (own Y (by simp)) x xy)
            have e := (Formula.satisfies_mem_iff ..).mp ((eval fn (.mem (.bound i) (.bound j)) closed ev).mp (h s sa))
            exact_pack ⟨(v i).val,xX _ (v i).property,(v j).val,xX _ (v j).property,ev i,ev j,
              (cl_mem_graph_l K rel).mpr ⟨xX _ (v i).property,xX _ (v j).property,
                (smem_member_l I src.1 src.2 (v i) (v j)).mp e⟩⟩
    case neg φ ih =>
      obtain_dep ⟨c,h⟩ := ih closed
      exact ⟨c,neg _ c h⟩
    case existsE φ ih =>
      obtain_dep ⟨c,h⟩ := ih closed
      exact ⟨c,ex _ c h⟩
    case forallE φ ih =>
      obtain_dep ⟨c,h⟩ := ih closed
      exact ⟨c,neg _ c (ex _ c (neg _ c h))⟩
    case conj φ ψ ih jh =>
      obtain_dep ⟨a,p⟩ := ih closed.1
      obtain_dep ⟨b,q⟩ := jh closed.2
      exact ⟨⟨a,b⟩,conj' _ _ a b p q⟩
    case disj φ ψ ih jh =>
      obtain_dep ⟨a,p⟩ := ih closed.1
      obtain_dep ⟨b,q⟩ := jh closed.2
      exact ⟨⟨a,b⟩,neg _ ⟨a,b⟩ (conj' _ _ a b (neg _ a p) (neg _ b q))⟩
    case imp φ ψ ih jh =>
      obtain_dep ⟨a,p⟩ := ih closed.1
      obtain_dep ⟨b,q⟩ := jh closed.2
      exact ⟨⟨a,b⟩,neg _ ⟨a,b⟩ (conj' _ _ a b p (neg _ b q))⟩
    case iff φ ψ ih jh =>
      obtain_dep ⟨a,p⟩ := ih closed.1
      obtain_dep ⟨b,q⟩ := jh closed.2
      exact ⟨⟨⟨a,b⟩,⟨b,a⟩⟩,conj' _ _ ⟨a,b⟩ ⟨b,a⟩ (neg _ ⟨a,b⟩ (conj' _ _ a b p (neg _ b q)))
        (neg _ ⟨b,a⟩ (conj' _ _ b a q (neg _ a p)))⟩
  have c' := (core (source_core_l φ) (source_core_closed_l φ closed)).1
  have raised := (core (source_core_l φ) (source_core_closed_l φ closed)).2 f fg fn η edge
  have sem {L : Structure.{u}} (ρ : Env L n) := (cl_los_normal_sat_l (source_core_l φ) ρ).trans
    ((pure_raise_sat_l (source_core_l φ) ρ).trans (source_core_sat_l φ ρ))
  refine (sem η).symm.trans (raised.trans (cl_large_congr_l u.base fun s sd => ?_))
  obtain_dep ⟨v,ev⟩ := point fn sd
  exact (eval fn _ c' ev).trans ((sem ⟨v,γ⟩).trans (eval fn φ closed ev).symm)

/-- 常值实参在整行商中保留全部原生公式的真值。 -/
theorem cl_common_constant_truth_l {ω δ X Y S c U R G o P C T W : M.Domain} (hw : M.IsOmega ω)
    (cover : Cl_work_cover_d Z ω δ X) (src : Smem_d I c Y S) (tr : M.TransitiveSet Y)
    (yX : M.mem Y X) (dX : M.mem δ X) (u : Sf_ultra_d X δ U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R o G P C T)
    (row : ∀ x, M.mem x W ↔ ∃ f, M.mem f G ∧ Fn0_d δ Y f ∧ Rd_entry_d f x P)
    (ne : ∃ x, M.mem x W) {n} (φ : Formula 1 n) (closed : φ.FreeClosed)
    (ρ : Env (smdl_structure_l I (R := S) src.1.2.1) n)
    (η : Env (smdl_structure_l I (R := T) ne) n) (f : Fin n → M.Domain)
    (fg : ∀ i, M.mem (f i) G) (fn : ∀ i, Fn0_d δ Y (f i))
    (edge : ∀ i, Rd_entry_d (f i) (η.bound i).val P)
    (const : ∀ i s, M.mem s δ → Rd_entry_d s (ρ.bound i).val (f i)) :
    Formula.satisfies ρ φ ↔ Formula.satisfies η φ := by
  have read := cl_common_los_l Z hw cover src tr yX dX u rel pool model row ne φ closed f fg fn η edge
  refine Iff.trans ?_ read.symm
  constructor
  · intro h
    exact ⟨δ,u.base.top,fun s sd => (cl_row_point_l Z src.1.2.1 fn φ closed ρ.bound (fun i => const i s sd) ρ.free).mpr h⟩
  · rintro ⟨A,au,h⟩
    obtain_dep ⟨s,sa⟩ := u.proper A au
    exact (cl_row_point_l Z src.1.2.1 fn φ closed ρ.bound (fun i => const i s (u.base.bounds A au s sa)) ρ.free).mp (h s sa)

/-- 原始商行的外延性由源中的实际相等真值集与原商核直接给出。 -/
theorem cl_common_extensional_l {ω δ X Y S c U R G o P C T W : M.Domain} (hw : M.IsOmega ω)
    (cover : Cl_work_cover_d Z ω δ X) (src : Smem_d I c Y S) (tr : M.TransitiveSet Y)
    (yX : M.mem Y X) (dX : M.mem δ X) (u : Sf_ultra_d X δ U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R o G P C T)
    (row : ∀ x, M.mem x W ↔ ∃ f, M.mem f G ∧ Fn0_d δ Y f ∧ Rd_entry_d f x P)
    (ne : ∃ x, M.mem x W) : Extensional (smdl_structure_l I (R := T) ne) := by
  let L := smdl_structure_l I (R := S) src.1.2.1
  let N := smdl_structure_l I (R := T) ne
  refine ⟨fun x y eq => ?_⟩
  obtain_dep ⟨f,fg,ff,fx⟩ := (row x.val).mp x.property
  obtain_dep ⟨g,gg,gf,gy⟩ := (row y.val).mp y.property
  let φ : Formula 1 2 := Formula.extensionalEq (.bound 0) (.bound 1)
  have cl : φ.FreeClosed := (Formula.extensionalEq_freeClosed_iff ..).mpr ⟨rfl,rfl⟩
  let η : Env N 2 := ⟨Fin.cases x (fun _ => y),fun _ => x⟩
  have yes : Formula.satisfies η φ := (Formula.satisfies_atom_extensionalEq_iff ..).mpr eq
  have fg₀ : ∀ i, M.mem (Fin.cases f (fun _ : Fin 1 => g) i) G := Fin.cases fg (fun _ => gg)
  have fn : ∀ i, Fn0_d δ Y (Fin.cases f (fun _ : Fin 1 => g) i) := Fin.cases ff (fun _ => gf)
  obtain_dep ⟨A,au,h⟩ := (cl_common_los_l Z hw cover src tr yX dX u rel pool model row ne φ cl
    (Fin.cases f (fun _ => g)) fg₀ fn η (Fin.cases fx (fun _ => gy))).mp yes
  have ext : Extensional L := (rf_ext_mem_l I Z.1 tr src).native_l I src.1.2.1
  obtain_dep ⟨z,zy⟩ := src.1.2.1
  apply Subtype.ext
  apply (rp_kernel_l I Z.1 u.base model.map fx gy).mpr
  refine ⟨A,au,fun s sa => ?_⟩
  obtain_dep ⟨v,ev,ht⟩ := h s sa
  let ρ : Env L 2 := ⟨v,fun _ => ⟨z,zy⟩⟩
  have ht' := (cl_row_point_l Z src.1.2.1 fn φ cl v ev ρ.free).mp (h s sa)
  have eq : (v 0).val = (v 1).val := congrArg Subtype.val
    ((Formula.satisfies_extensionalEq_iff_eq ext ρ (.bound 0) (.bound 1)).mp ht')
  have e : Rd_entry_d s (v 0).val f := ev 0
  exact ⟨(v 0).val,(((pool f).mp fg).2.bound_l e).2,e,eq.symm ▸ ev 1⟩

/-- 同一个常值图保持原生理论。此处固定公式是原 Project AST。 -/
theorem cl_common_models_l {ω δ X Y S c U R G o P C T W : M.Domain} (hw : M.IsOmega ω)
    (cover : Cl_work_cover_d Z ω δ X) (src : Smem_d I c Y S) (tr : M.TransitiveSet Y)
    (yX : M.mem Y X) (dX : M.mem δ X) (u : Sf_ultra_d X δ U)
    (rel : Rd_fun_d .mem X X X R) (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f)
    (model : Rp_model_d I δ X U R o G P C T)
    (row : ∀ x, M.mem x W ↔ ∃ f, M.mem f G ∧ Fn0_d δ Y f ∧ Rd_entry_d f x P)
    (ne : ∃ x, M.mem x W) {𝒯 : Theory} (h : (smdl_structure_l I (R := S) src.1.2.1).Models 𝒯) :
    (smdl_structure_l I (R := T) ne).Models 𝒯 := by
  refine ⟨cl_common_extensional_l Z hw cover src tr yX dX u rel pool model row ne,fun φ hφ => ?_⟩
  obtain_dep ⟨a,ha⟩ := src.1.2.1
  apply (Structure.satisfiesSentence_iff ..).mpr
  intro g
  let ρ : Env (smdl_structure_l I (R := S) src.1.2.1) 0 := ⟨Fin.elim0,fun _ => ⟨a,ha⟩⟩
  exact (cl_common_constant_truth_l Z hw cover src tr yX dX u rel pool model row ne φ.formula φ.freeClosed
    ρ ⟨Fin.elim0,g⟩ Fin.elim0 (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)).mp
    ((Structure.satisfiesSentence_iff ..).mp (h.2 φ hφ) ρ.free)

/-- 常值图在实际工作行内生成，并在同一个整行代表池中投影。 -/
theorem cl_common_constant_class_l {ω δ X Y U G P C a : M.Domain} (hw : M.IsOmega ω)
    (cover : Cl_work_cover_d Z ω δ X) (yX : M.mem Y X) (dX : M.mem δ X) (ay : M.mem a Y)
    (pool : ∀ f, M.mem f G ↔ M.mem f X ∧ Fn0_d δ X f) (map : Rp_map_d I δ X U G P C) :
    ∃ g b, M.mem g G ∧ Fn0_d δ Y g ∧ Rd_entry_d g b P ∧
      ∀ n y, Rd_entry_d n y g ↔ M.mem n δ ∧ y = a := by
  obtain_dep ⟨V,d,T,J,Q,sub,own,work⟩ := cover [Y,δ] (by simpa using ⟨yX,dX⟩)
  have yV := own Y (by simp)
  obtain_dep ⟨g,_,gV,_,gf,gc⟩ := sc_constant_l Z hw work.transitive work.model work.theory
    (own δ (by simp)) (work.transitive Y yV a ay)
  have gY : Fn0_d δ Y g := gf.retarget_l (fun i y e => ((gc i y).mp e).2.symm ▸ ay)
  have gg := (pool g).mpr ⟨sub g gV,gY.mono_target_l (fun x xy => sub x (work.transitive Y yV x xy))⟩
  obtain_dep ⟨b,_,gb⟩ := map.projection.2.2 g gg
  exact_pack ⟨g,b,gg,gY,gb,gc⟩

end YesMetaZFC.SetTheory.Pmax
