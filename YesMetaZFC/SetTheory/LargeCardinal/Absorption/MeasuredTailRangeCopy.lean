import YesMetaZFC.SetTheory.LargeCardinal.Absorption.MeasuredTailRangeRecursion

/-! # 正规后继复制的末模型取值方程 -/
namespace YesMetaZFC.SetTheory.LargeCardinal
open Definitional.Project InnerModel Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local notation "I" => kp_pair_l (ZF.modelsKP Z)

/-- 当返回像落在指定阶段的像内，沿原终点嵌入分解为到该阶段的实际返回图。 -/
theorem nm_range_factor_l {ω c d e X Y W r j H : M.Domain}
    (ret : Smap_d I ω c e X W r) (into : Smap_d I ω d e Y W j) (range : M.IsRangeOf I H r)
    (sub : ∀ x, M.mem x H → ∃ y, Rd_entry_d y x j) :
    ∃ p, Smap_d I ω c d X Y p ∧
      (∀ x y z, Rd_entry_d x y p → Rd_entry_d y z j → Rd_entry_d x z r) ∧
      ∀ z, M.mem z H ↔ ∃ x y, Rd_entry_d x y p ∧ Rd_entry_d y z j := by
  let ρ : Env M 2 := ⟨Fin.cases r (fun _ => j),fun _ => j⟩
  let φ : BinarySchema 2 := {code := closedₛ .existsE (.conj
    (rd_entry0_m (.bound 2) .newest (.bound 3)) (rd_entry0_m (.bound 1) .newest (.bound 4)))}
  have sat x y : φ.denote ρ x y ↔ ∃ z, Rd_entry_d x z r ∧ Rd_entry_d y z j := by
    simp only [φ,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,rd_entry0_sat_l Z.1]
    rfl
  obtain ⟨p,fp,ps⟩ := ZF.exists_setFunctionFromTo_of_denote Z I φ ρ (source := X) (target := Y) (by
    intro x hx
    obtain ⟨z,_,xz⟩ := ret.1.1.2.2 x hx
    obtain ⟨y,yz⟩ := sub z ((range z).mpr ⟨x,xz⟩)
    exact ⟨y,(sat x y).mpr ⟨z,xz,yz⟩⟩)
    (fun x _ y w xy xw => by
      obtain ⟨z,xz,yz⟩ := (sat x y).mp xy
      obtain ⟨v,xv,wv⟩ := (sat x w).mp xw
      exact into.1.2 y w z yz ((ret.1.1.1.2 x z v xz xv).symm ▸ wv))
    (fun x y _ xy => into.1.1.input_mem_of_pairMember ((sat x y).mp xy).choose_spec.2)
  have table x y := (ps x y).trans (and_congr_right fun _ => sat x y)
  have commute x y z (xy : Rd_entry_d x y p) (yz : Rd_entry_d y z j) : Rd_entry_d x z r := by
    obtain ⟨_,w,xw,yw⟩ := (table x y).mp xy
    exact into.1.1.1.2 y w z yw yz ▸ xw
  refine ⟨p,smap_factor_l I Z ret into fp commute,commute,fun z => (range z).trans ⟨?_,?_⟩⟩
  · rintro ⟨x,xz⟩
    obtain ⟨y,yz⟩ := sub z ((range z).mpr ⟨x,xz⟩)
    exact ⟨x,y,(table x y).mpr ⟨ret.1.1.input_mem_of_pairMember xz,z,xz,yz⟩,yz⟩
  · exact fun ⟨x,y,xy,yz⟩ => ⟨x,commute x y z xy yz⟩

/-- “在模型内是定义域为指定集合的函数”随完整初等图双向搬运。 -/
theorem nm_tail_sfun_l {ω c d X R Y S j D D' f f' : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (j₀ : Smap_d I ω c d X Y j)
    (dd : Rd_entry_d D D' j) (ff : Rd_entry_d f f' j) : Sfun_d X D f ↔ Sfun_d Y D' f' := by
  let ρ : Env (smdl_structure_l I (R := R) src.1.2.1) 2 :=
    ⟨Fin.cases ⟨D,j₀.1.1.input_mem_of_pairMember dd⟩ (fun _ => ⟨f,j₀.1.1.input_mem_of_pairMember ff⟩),
      fun _ => ⟨f,j₀.1.1.input_mem_of_pairMember ff⟩⟩
  let η : Env (smdl_structure_l I (R := S) dst.1.2.1) 2 :=
    ⟨Fin.cases ⟨D',j₀.1.1.output_mem_of_pairMember dd⟩ (fun _ => ⟨f',j₀.1.1.output_mem_of_pairMember ff⟩),
      fun _ => ⟨f',j₀.1.1.output_mem_of_pairMember ff⟩⟩
  let φ : Formula 1 2 := .existsE (fn0_m (.bound 1) .newest (.bound 2))
  have cl : φ.FreeClosed := fn0_m_freeClosed _ _ _ rfl rfl rfl
  have move := smap_source_l I Z hw src.1 dst.1 j₀ φ cl ρ η (Fin.cases dd (fun _ => ff))
  have read {b X R D f : M.Domain} (tx : M.TransitiveSet X) (src : Smem_d I b X R)
      (dX : M.mem D X) (fX : M.mem f X) :
      Formula.satisfies (⟨Fin.cases ⟨D,dX⟩ (fun _ => ⟨f,fX⟩),fun _ => ⟨f,fX⟩⟩ :
        Env (smdl_structure_l I (R := R) src.1.2.1) 2) φ ↔ Sfun_d X D f := by
    let N := smdl_structure_l I (R := R) src.1.2.1
    let d : N.Domain := ⟨D,dX⟩
    let v : N.Domain := ⟨f,fX⟩
    let ζ : Env N 2 := ⟨Fin.cases d (fun _ => v),fun _ => v⟩
    have ex := smem_ext_l I src.1 src.2 tx Z.1
    have native : Formula.satisfies ζ φ ↔ ∃ B : N.Domain, Fn0_d d B v := by
      simp only [φ,Formula.satisfies_exists_iff]
      exact exists_congr fun B => fn0_sat_l ex (ζ.push B) (.bound 1) .newest (.bound 2)
    exact native.trans ((rf_fun_native_l I src.1.2.1 ex d v).symm.trans (rf_fun_mem_l I Z.1 tx src dX))
  exact (read tx src (j₀.1.1.input_mem_of_pairMember dd) (j₀.1.1.input_mem_of_pairMember ff)).symm.trans
    (move.trans (read ty dst (j₀.1.1.output_mem_of_pairMember dd) (j₀.1.1.output_mem_of_pairMember ff)))

/-- 同一正规后继的源侧复制像，由末模型中旧像函数在该种子处求值精确给出。 -/
theorem nm_tail_copy_eval_l {ω c d e b X R Y S Y' T W V π j l l' D D' u U a K z H H' : M.Domain}
    (hw : M.IsOmega ω) (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (ty' : M.TransitiveSet Y') (tw : M.TransitiveSet W)
    (src : Smem_d I c X R) (dst : Smem_d I d Y S) (next : Smem_d I e Y' T) (last : Smem_d I b W V)
    (ret : Smap_d I ω c d X Y π) (step : Smap_d I ω d e Y Y' j)
    (cone : Smap_d I ω d b Y W l) (cone' : Smap_d I ω e b Y' W l')
    (comm : ∀ x y w, Rd_entry_d x y j → Rd_entry_d y w l' → Rd_entry_d x w l)
    (dd : Rd_entry_d D D' π) (uu : Rd_entry_d u U π) (dk : Rd_entry_d D' K l) (az : Rd_entry_d a z l')
    (ord : M.IsOrdinal D') (theory : Sc_theory_d I ω X R) (collect : Sc_collection_d I ω X R)
    (target : Nm_normal_step_d Z ω Y S Y' e j D' U a)
    (old : ∀ w, M.mem w H ↔ ∃ x y, Rd_entry_d x y π ∧ Rd_entry_d y w l)
    (new : Nm_tail_eval_d W K z H H') :
    ∃ c' X' R' i π' r, Smem_d I c' X' R' ∧ M.TransitiveSet X' ∧
      Smap_d I ω c c' X X' i ∧ Smap_d I ω c' e X' Y' π' ∧ Smap_d I ω c' b X' W r ∧ M.IsRangeOf I H' r ∧
      (∀ x y x' y', Rd_entry_d x y π → Rd_entry_d x x' i → Rd_entry_d y y' j → Rd_entry_d x' y' π') ∧
      (∀ x w, Rd_entry_d x w r ↔ M.mem x X' ∧ ∃ y, Rd_entry_d x y π' ∧ Rd_entry_d y w l') ∧
      M.MemberSubset H H' := by
  let kp := ZF.modelsKP Z
  obtain ⟨b',X',R',i,π',F,c₀,p,C,Q,s,m',tx',ei,er,ecomm,owned,model,wf,wc,bj,ci,range⟩ :=
    nm_tail_copy_l Z hw tx ty ty' src dst next ret step dd uu ord theory collect target
  obtain ⟨r,rr,rs⟩ := smap_comp_l I Z er cone'
  have thy := theory.map_l I Z hw src.1 dst.1 ret
  have ⟨trace,E,de,ae,_⟩ := target
  obtain ⟨o,empty⟩ := KP.exists_empty kp
  have emb : Spred_emb_d I ω Y o Y' o j := ⟨d,S,e,T,dst.empty_pred_l I empty,next.empty_pred_l I empty,step⟩
  have dec {g f v w : M.Domain} (lfg : Rd_entry_d g f l)
      (ev : Ee_value_d j a g v) (vw : Rd_entry_d v w l') : Rd_entry_d z w f := by
    obtain ⟨g',gg',av⟩ := ev
    obtain ⟨f',_,gf'⟩ := cone'.1.1.2.2 g' (step.1.1.output_mem_of_pairMember gg')
    have ff' := cone.1.1.1.2 g f' f (comm g g' f' gg' gf') lfg
    exact ff' ▸ (cone'.entry_l Z hw ty' tw next last az vw gf').mp av
  have rang w : M.mem w H' ↔ ∃ x, Rd_entry_d x w r := by
    constructor
    · intro h
      obtain ⟨wW,f,fH,⟨B,BW,ff⟩,zw⟩ := (new w).mp h
      obtain ⟨x,g,xg,gf⟩ := (old f).mp fH
      have sf : Sfun_d W K f := ⟨cone.1.1.output_mem_of_pairMember gf,B,BW,ff⟩
      have sg := (nm_tail_sfun_l Z hw ty tw dst last cone dk gf).mpr sf
      have sx := (nm_tail_sfun_l Z hw tx ty src dst ret dd xg).mpr sg
      obtain ⟨v,hv,gv,_⟩ := ed_evaluation_l Z hw emb ty ty' de ae sg
      obtain ⟨w',_,vw'⟩ := cone'.1.1.2.2 v hv
      have eq := (fn0_function_l kp ff).1.2 z w' w (dec gf gv vw') zw
      obtain ⟨y,yv⟩ := (range v).mpr ⟨x,g,sx.1,sx.function_l tx,xg,gv⟩
      exact ⟨y,(rs y w).mpr ⟨er.1.1.input_mem_of_pairMember yv,v,yv,eq ▸ vw'⟩⟩
    · rintro ⟨x,xw⟩
      obtain ⟨_,v,xv,vw⟩ := (rs x w).mp xw
      obtain ⟨f,g,hf,ff,fg,gv⟩ := (range v).mp ⟨x,xv⟩
      obtain ⟨h,_,gh⟩ := cone.1.1.2.2 g (ret.1.1.output_mem_of_pairMember fg)
      have sf := sc_function_domain_l (theory.algebra_l I kp tx src) hf ff
      have sg := (nm_tail_sfun_l Z hw tx ty src dst ret dd fg).mp sf
      have sh := (nm_tail_sfun_l Z hw ty tw dst last cone dk gh).mp sg
      exact (new w).mpr ⟨rr.1.1.output_mem_of_pairMember xw,h,(old h).mpr ⟨f,g,fg,gh⟩,sh.2,dec gh gv vw⟩
  refine ⟨b',X',R',i,π',r,m',tx',ei,er,rr,rang,ecomm,rs,?_⟩
  intro w hw₀
  obtain ⟨x,y,xy,yw⟩ := (old w).mp hw₀
  obtain ⟨x',hx',xx'⟩ := ei.1.1.2.2 x (ret.1.1.input_mem_of_pairMember xy)
  obtain ⟨y',hy',yy'⟩ := step.1.1.2.2 y (ret.1.1.output_mem_of_pairMember xy)
  obtain ⟨z,_,yz⟩ := cone'.1.1.2.2 y' hy'
  have eq := cone.1.1.1.2 y z w (comm y y' z yy' yz) yw
  exact (rang w).mpr ⟨x',(rs x' w).mpr ⟨hx',y',ecomm x y x' y' xy xx' yy',eq ▸ yz⟩⟩

end YesMetaZFC.SetTheory.LargeCardinal
