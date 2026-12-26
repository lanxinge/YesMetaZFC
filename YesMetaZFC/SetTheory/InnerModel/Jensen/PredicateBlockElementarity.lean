import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeProgramFormula
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateGradeElementaryMap
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateFixedSyntax
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSigmaQuery

/-! # 单表存在块的内部程序判据与统一编译
-/

namespace YesMetaZFC.SetTheory.InnerModel
open Definitional.Project Internal
universe u
variable {M : Structure.{u}}
variable {ω X Y c e R S j f i x y a b r A n z t h D F q : M.Domain}
variable {p u v w η χ E B s T N ξ σ τ K l : M.Domain}

variable (l : M.Models KP) in
/-- 在合法低表上运行一个内部程序。返回图的两个坐标，与支撑程序的读法一致。 -/
set_predicate Rgi_program_d / rgi_program_m (ω c X D σ t y a i s) in M using l,(kp_pair_l l),l.1 :=
  ⟪∃ z ∈ X, kpair0_sat_l(z,t,y) ∧ ∃ v, Rg_input_d(X,D,σ,v) ∧ Ssk_wit_d(ω,c,X,v,a,i,s,z)⟫

variable (l : M.Models KP) in
/-- 用内部的一级程序代替对外部公式和元数的量化。 -/
set_predicate Rgi_map_d / rgi_map_m (ω c X D σ e Y E τ j) in M using l,(kp_pair_l l),l.1 :=
  ⟪∀ a n F r, Ss1_formula_d(ω,a,n,F,r) → ∀ i ∈ ω, ∀ t u x y s h,
    rd_entry0_sat_l(t,u,j) → rd_entry0_sat_l(x,y,j) → rd_entry0_sat_l(s,h,j) →
      (Rgi_program_d(ω,c,X,D,σ,t,x,a,i,s) ↔ Rgi_program_d(ω,e,Y,E,τ,u,y,a,i,h))⟫

variable (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
local_alias "K" => ZF.models_kpi_l Z
include Z

/-- 代码确为一级程序时，外部的固定解释式逐点计算内部程序。 -/
theoremₛ rgi_program_l (hw : M.IsOmega ω) (lx : Ra_level_d A X)
    (sx : Spred_d I c X A R) (low : M.MemberSubset σ X)
    (code : Ss1_formula_d I ω a n F r) (iw : M.mem i ω) (hs : M.mem s X) :
    Rg_program_d sx D σ t x a i s ↔ Rgi_program_d k ω c X D σ t x a i s := by
  haveₛ⟨_,oa,lev⟩ := lx
  have cl := ja_value_closed_l K oa lev
  exact exists_congr fun z => and_congr_right fun zx => and_congr_right fun _ =>
    exists_congr fun w => and_congr_right fun input =>
      rs_run_iff_l Z sx hw oa lev cl zx (input.mem_l Z cl.1 low) code iw hs

/-- 只需对一个固定的五参数解释式应用存在块初等性，
即可处理模型内部长度任意的一级程序。 -/
theoremₛ Rg_map_d.internal_l (hw : M.IsOmega ω)
    (lx : Ra_level_d A X) (ly : Ra_level_d B Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (low : M.MemberSubset σ X) (sub : M.MemberSubset τ Y)
    (map : Ra_delta_map_d k X Y j) (blocks : Rg_map_d sx sy D σ E τ j) :
    Rgi_map_d k ω c X D σ e Y E τ j := by
  haveₛ⟨_,oa,left⟩ := id lx
  haveₛ⟨_,ob,right⟩ := id ly
  have tx := ja_value_trans_l K left
  have cx := (lx.closed_l K).1
  have fn := map.inject.1
  haveₛ⟨φ,s1,cl,read⟩ := rg_program_formula_l Z
  intro a n F r code i iw t u x y s h tu xy sh
  have hs := fn.input_mem_of_pairMember sh
  have hh := fn.output_mem_of_pairMember sh
  have aa := map.fixed_program_l Z hw tx cx hs code.1
  have ii := map.natural_l Z hw tx iw (cx.naturals_l Z hw hs _ iw)
  let v : Fin 5 → M.Domain := fun l => [t,x,a,i,s].get l
  let w : Fin 5 → M.Domain := fun l => [u,y,a,i,h].get l
  have val : ∀ l, Rd_entry_d (v l) (w l) j := by rowₛ
  have src := (read (D := D) sx tx cx low v (fun l => fn.input_mem_of_pairMember (val l))).trans
    (rgi_program_l Z hw lx sx low code iw hs)
  have dst := (read (D := E) sy (ja_value_trans_l K right) (ly.closed_l K).1 sub w
    (fun l => fn.output_mem_of_pairMember (val l))).trans (rgi_program_l Z hw ly sy sub code iw hh)
  exact src.symm.trans ((blocks s1 cl val).trans dst)

/-- 将任意元数的存在块矩阵编成带默认值的程序矩阵。
先从末槽 w 拆出理论输入，再把三个分量放回原公式的开头。
第零槽留给程序的返回值，矩阵不依赖这个槽。 -/
theoremₛ rgi_matrix_l {l : Nat} {φ : Formula 1 (l+3)} (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    ∃ ψ : Formula 1 (l+2), Pr_sigma1_d ψ ∧ ψ.FreeClosed ∧
      ∀ {c X A R} (sx : Spred_d I c X A R), M.TransitiveSet X →
        let N := smdl_structure_l I (R := R) sx.1.2.1
        ∀ (η : Env N (l+1)) (y : N.Domain) (v : Fin l → M.Domain),
          (∀ i, (η.bound i.castSucc).val = v i) →
          ∀ a p T, M.mem a X → M.mem p X → M.mem T X →
          Rd_triple_d (η.bound (Fin.last l)).val a p T →
          (Formula.satisfies (η.push y) ψ ↔
            Rs_sat_d sx φ (Fin.cases a (Fin.cases p (Fin.cases T v)))) := by
  let last : Fin (l+5) := (Fin.last l).succ.succ.succ.succ
  let tag : Formula 1 (l+5) := rd_triple0_m (.bound last) (.bound 0) (.bound 1) (.bound 2)
  have dt : tag.IsDelta0 := rd_triple0_delta_l ..
  have ct : tag.FreeClosed := by closedₛ [tag]
  let f : Fin (l+3) → Fin (l+5) :=
    Fin.cases 0 (Fin.cases 1 (Fin.cases 2 fun i => i.castSucc.succ.succ.succ.succ))
  haveₛ⟨χ,s1,cl,law⟩ := pr_s1_guard_l (.pure dt) (pr_base_closed_l _ ct)
    (pr.bind_l fun i => .bound (f i)) ((Definitional.Formula.freeClosed_rename f φ).mpr hc)
  refine ⟨.existsE (.existsE (.existsE χ)),.existsE (.existsE (.existsE s1)),cl,?_⟩
  intro c X A R sx tx N η y v vals a p T ax px tx' key
  have test (u q b : N.Domain) :
      Formula.satisfies ((((η.push y).push u).push q).push b) χ ↔
        Rd_triple_d (η.bound (Fin.last l)).val b.val q.val u.val ∧
        Rs_sat_d sx φ (Fin.cases b.val (Fin.cases q.val (Fin.cases u.val v))) := by
    let ξ := (((η.push y).push u).push q).push b
    refine (law ξ).trans (and_congr ((pr_base_sat_l I k sx tx ξ _ dt).trans (rd_triple0_sat_l Z.1 ..)) ?_)
    change Formula.satisfies ξ (φ.rename f) ↔ _
    rw [Formula.satisfies_rename]
    refine (rs_sat_iff_l sx hc _).symm.trans (iff_of_eq ?_)
    exact congrArg (Rs_sat_d sx φ)
      (funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl vals))))
  simp only [Formula.satisfies_exists_iff]
  constructor
  · rintro ⟨u,q,b,hit⟩
    haveₛ⟨other,run⟩ := (test u q b).mp hit
    obtain ⟨rfl,rfl,rfl⟩ := key.unique_l other
    exact run
  intro hit
  exact ⟨⟨T,tx'⟩,⟨p,px⟩,⟨a,ax⟩,(test ..).mpr ⟨key,hit⟩⟩

/-- 任意长的有限实参列只再加一个可写的返回槽。
中间的赋值图沿有界初等映射取像后，所有槽号仍相同。 -/
theoremₛ Ra_delta_map_d.assign_l (hw : M.IsOmega ω)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cx : Rd_closed_d X)
    (map : Ra_delta_map_d k X Y j) {l : Nat} {u : Fin (l+2) → M.Domain}
    (num : ∀ i, Num_d i.val (u i)) {v w : Fin l → M.Domain}
    (val : ∀ i, Rd_entry_d (v i) (w i) j) (xx : M.mem x X) :
    ∃ b s h, Num_d (l+1) b ∧ M.IsSetFunctionFromTo I s b X ∧ M.IsSetFunctionFromTo I h b Y ∧
      Rd_entry_d s h j ∧ (∀ i : Fin l, Rd_entry_d (u i.succ.castSucc) (v i) s) ∧
      ∀ i : Fin l, Rd_entry_d (u i.succ.castSucc) (w i) h := by
  let a : Fin (l+1) → M.Domain := Fin.cases x v
  have fn := map.inject.1
  haveₛ⟨b,s,nb,fs,read⟩ := ra_s1_assign_l Z hw (fun i => u i.castSucc) a (fun i => num i.castSucc)
    (Fin.cases xx fun i => fn.input_mem_of_pairMember (val i))
  have bw := num_mem_l Z.1 hw nb
  have sx := rd_finite_seq_mem_l Z hw cx xx bw fs
  chaseₛ [fn] at s as ⟨h,hy,sh⟩
  haveₛ⟨_,fh⟩ := map.finite_image_l Z hw tx cx bw (fn0_of_function_l k fs) sh
  have inside : Fn0_d b Y h := fh.retarget_l fun _ _ ⟨z,key,zh⟩ =>
    (key.mem_l M ty (ty _ hy _ zh)).2
  refine ⟨b,s,h,nb,fs,fn0_function_l k inside,sh,fun i => read i.succ,fun i => ?_⟩
  have pos := num_mem_l Z.1 hw (num i.succ.castSucc)
  have fixed := map.natural_l Z hw tx pos (cx.naturals_l Z hw xx _ pos)
  have line : Rd_entry_d (u i.succ.castSucc) (v i) s := read i.succ
  transferₛ from line via map.delta using [fixed,val i,sh,rd_entry0_delta_l] reading rd_entry0_sat_l

/-- 为任一存在块生成单一的内部程序。在不同载体上只需改变实际赋值 s。
程序忽略图的输出槽，因而可以在任意一对内部坐标上查询成功性。 -/
theoremₛ rgi_compile_l (hw : M.IsOmega ω) {l : Nat} {φ : Formula 1 (l+3)}
    (pr : Pr_sigma1_d φ) (hc : φ.FreeClosed) :
    ∃ a n F r, ∃ u : Fin (l+2) → M.Domain,
      Ss1_formula_d I ω a n F r ∧ (∀ i, Num_d i.val (u i)) ∧
      ∀ {c X A R D σ b s} (sx : Spred_d I c X A R), M.TransitiveSet X → Rd_closed_d X →
      M.MemberSubset σ X → Num_d (l+1) b → M.IsSetFunctionFromTo I s b X →
      ∀ (v : Fin l → M.Domain), (∀ i, M.mem (v i) X) →
      (∀ i, Rd_entry_d (u i.succ.castSucc) (v i) s) →
      ∀ t x, M.mem t X → M.mem x X →
        (Rg_block_d sx D σ φ v ↔ Rgi_program_d k ω c X D σ t x a (u 0) s) := by
  haveₛ⟨ψ,s1,cl,read⟩ := rgi_matrix_l Z pr hc
  haveₛ⟨a,n,F,r,u,code,num,program⟩ := pr_s1_code_l I Z hw s1 cl
  refine ⟨a,n,F,r,u,code,num,?_⟩
  intro c X A R D σ b s sx tr cx low nb fs v inside args t x tx xx
  let N := smdl_structure_l I (R := R) sx.1.2.1
  let values : Fin l → N.Domain := fun i => ⟨v i,inside i⟩
  have eval {w i q T} (wx : M.mem w X) (ix : M.mem i X) (qx : M.mem q X)
      (tx' : M.mem T X) (tag : Rd_triple_d w i q T) (y : N.Domain) :
      Ssk_wit_d I ω c X w a (u 0) s y.val ↔
        Rs_sat_d sx φ (Fin.cases i (Fin.cases q (Fin.cases T v))) := by
    let z : N.Domain := ⟨w,wx⟩
    let η : Env N (l+1) := ⟨Fin.lastCases z values,fun _ => z⟩
    have old (j : Fin l) : (η.bound j.castSucc).val = v j :=
      congrArg (fun x : N.Domain => x.val)
        (Fin.lastCases_castSucc (motive := fun _ => N.Domain) (last := z) (cast := values) j)
    have last : (η.bound (Fin.last l)).val = w :=
      congrArg (fun x : N.Domain => x.val)
        (Fin.lastCases_last (motive := fun _ => N.Domain) (last := z) (cast := values))
    have slots (j : Fin l) : Rd_entry_d (u j.succ.castSucc) (η.bound j.castSucc).val s := by
      rw [old]
      exact args j
    exact (program.default_read_l Z hw sx tr wx code.1 num nb fs η slots last y).trans
      (read sx tr η y v old i q T ix qx tx' (last.symm ▸ tag))
  constructor
  · rintro ⟨T,tx',q,qx,i,ix,run,is',hit⟩
    haveₛ⟨w,tag⟩ := pc_triple_exists_l k i q T
    have input : Rg_input_d X D σ w := ⟨i,is',q,qx,T,tx',hit,tag⟩
    haveₛ⟨z,zx,pair⟩ := cx.pair_l k tx xx
    exact ⟨z,zx,pair,w,input,(eval (input.mem_l Z cx low) ix qx tx' tag ⟨z,zx⟩).mpr run⟩
  rintro ⟨z,zx,_,w,input,run⟩
  have wx := input.mem_l Z cx low
  obtain ⟨i,is',q,qx,T,tx',hit,tag⟩ := input
  exact ⟨T,tx',q,qx,i,low _ is',(eval wx (low _ is') qx tx' tag ⟨z,zx⟩).mp run,is',hit⟩

/-- 由内部检验反射任意元数的单表存在块。只需要两个载体传递并对基本运算封闭。
两侧执行同一程序，赋值由实际图边相连。 -/
theoremₛ Rgi_map_d.blocks_l (hw : M.IsOmega ω)
    (tx : M.TransitiveSet X) (ty : M.TransitiveSet Y) (cx : Rd_closed_d X) (cy : Rd_closed_d Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (low : M.MemberSubset σ X) (sub : M.MemberSubset τ Y)
    (map : Ra_delta_map_d k X Y j) (test : Rgi_map_d k ω c X D σ e Y E τ j) :
    Rg_map_d sx sy D σ E τ j := by
  intro l φ pr hc v w val
  haveₛ⟨a,n,F,r,u,code,num,read⟩ := rgi_compile_l Z hw pr hc
  haveₛ⟨x,xx⟩ := sx.1.2.1
  have fn := map.inject.1
  chaseₛ [fn] at x as ⟨y,yy,xy⟩
  haveₛ⟨b,s,h,nb,fs,fh,sh,src,dst⟩ := map.assign_l Z hw tx ty cx num val xx
  have one := read (D := D) sx tx cx low nb fs v (fun i => fn.input_mem_of_pairMember (val i))
    src x x xx xx
  have two := read (D := E) sy ty cy sub nb fh w
    (fun i => fn.output_mem_of_pairMember (val i)) dst y y yy yy
  exact one.trans ((test _ _ _ _ code _ (num_mem_l Z.1 hw (num 0)) _ _ _ _ _ _ xy xy sh).trans two.symm)

/-- 对一个有界初等映射，单表存在块初等性等价于内部程序判据。 -/
theoremₛ rgi_map_iff_l (hw : M.IsOmega ω)
    (lx : Ra_level_d A X) (ly : Ra_level_d B Y)
    (sx : Spred_d I c X A R) (sy : Spred_d I e Y B S)
    (low : M.MemberSubset σ X) (sub : M.MemberSubset τ Y)
    (map : Ra_delta_map_d k X Y j) :
    Rg_map_d sx sy D σ E τ j ↔ Rgi_map_d k ω c X D σ e Y E τ j := by
  refine ⟨fun blocks => Rg_map_d.internal_l Z hw lx ly sx sy low sub map blocks,?_⟩
  intro test l φ pr hc v w val
  haveₛ⟨_,_,left⟩ := id lx
  haveₛ⟨_,_,right⟩ := id ly
  exact test.blocks_l Z hw (ja_value_trans_l K left) (ja_value_trans_l K right)
    (lx.closed_l K).1 (ly.closed_l K).1 sx sy low sub map pr hc val

end YesMetaZFC.SetTheory.InnerModel
