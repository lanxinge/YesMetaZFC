import YesMetaZFC.SetTheory.InnerModel.DoddJensen.CoverActiveAction

/-! # 商移位保持有界真值并与常值图交换

选择同一坐标上的有限多个代表，逐个移动。原表和目标表的命中集
有共同实参，在该行使用大层移位的有界初等性。
-/

namespace YesMetaZFC.SetTheory.InnerModel.Dj_shift_base_d
open Definitional.Project
universe u
variable {M : Structure.{u}} {η W Ξ T g R L a N j f u x y z w b : M.Domain}
  (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
variable (e : Dj_shift_base_d k η W Ξ T g) (t : Dj_collapse_m k R η L a W N j Ξ)
  (q : Dj_shift_quot_d η W Ξ j t.F t.B t.U g b) (s : Dj_site_m t)
include e q

theoremₛ send_l (fw : M.mem f s.W) (fx : Dj_output_d t.F t.B f s.ξ x)
    (fu : Rd_entry_d f u g) :
    M.mem u s.W ∧ ∃ y, Rd_entry_d x y b ∧ Dj_output_d t.F t.B u s.ξ y := by
  obtain ⟨fn,fa⟩ := (s.win.pool f).mp fw
  have un := e.fn_l Z s.low fn fu
  have ua := e.image s.low fa fn fu
  have uw := (s.win.pool u).mpr ⟨un,ua⟩
  obtain_dep ⟨y,_,uy⟩ := t.total_l Z s uw
  exact ⟨uw,y,(q.2 x y).mpr ⟨s.v,s.low,s.δ,s.win.move,s.ξ,s.coord,f,fa,u,ua,fn,un,fu,fx,uy⟩,uy⟩

theoremₛ represent_l (fw : M.mem f s.W) (fx : Dj_output_d t.F t.B f s.ξ x) (xy : Rd_entry_d x y b) :
    ∃ u, M.mem u s.W ∧ Rd_entry_d f u g ∧ Dj_output_d t.F t.B u s.ξ y := by
  obtain_dep ⟨u,_,fu⟩ := e.inject.1.2.2 f (e.stock _ ((s.win.pool _).mp fw).2)
  obtain_dep ⟨uw,_,xz,uz⟩ := e.send_l Z t q s fw fx fu
  exact ⟨u,uw,fu,(fn0_function_l k q.1).1.2 _ _ _ xz xy ▸ uz⟩

theoremₛ delta_l {n} {φ : Formula 1 n} (hd : φ.IsDelta0) (hc : φ.FreeClosed) (ρ σ : Env M n)
    (args : ∀ i, Rd_entry_d (ρ.bound i) (σ.bound i) b) :
    Formula.satisfies ρ φ ↔ Formula.satisfies σ φ := by
  obtain_dep ⟨s,f,fw,rows⟩ := t.tuple_l Z ρ.bound fun i => (q.1.bound_l (args i)).1
  obtain_dep ⟨u,read⟩ := dj_fin_rows_l fun i => e.represent_l Z t q s (fw i) (rows i) (args i)
  have uw i := (read i).1
  have left := t.delta_l Z s hd hc f fw ρ rows
  have right := t.delta_l Z s hd hc u uw σ fun i => (read i).2.2
  have both := s.win.inter_l Z left right
  obtain_dep ⟨i,iv,first,last⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) both
  have ff j := s.win.functions _ (fw j)
  have uu j := s.win.functions _ (uw j)
  obtain_dep ⟨p,ip⟩ := dj_point_coords_l ff iv
  obtain_dep ⟨r,ir⟩ := dj_point_coords_l uu iv
  have ie := t.family.limit.1.transitive s.v s.low i iv
  exact (first p ip).symm.trans ((e.delta hd hc ⟨p,fun _ => i⟩ ⟨r,fun _ => i⟩
    (fun j => e.point_l Z ie (ff j) (uu j) (read j).2.1 (ip j) (ir j))).trans (last r ir))

/-- 两条路径在原层上相同，故特别在临界列上相同。 -/
theoremₛ constant_l (xy : Rd_entry_d x y g) (xz : Rd_entry_d x z t.g) (yw : Rd_entry_d y w t.g) :
    Rd_entry_d z w b := by
  obtain_dep ⟨s,_⟩ := t.onto_l Z (t.map.inject.1.output_mem_of_pairMember xz)
  obtain_dep ⟨f,fw,fz,con⟩ := t.constant_l Z s xz
  obtain_dep ⟨l,lw,lv,last⟩ := t.constant_l Z s yw
  obtain_dep ⟨u,_,fu⟩ := e.inject.1.2.2 f (e.stock _ ((s.win.pool _).mp fw).2)
  obtain_dep ⟨uw,v,zv,uv⟩ := e.send_l Z t q s fw fz fu
  let p : Dj_val_m s := ⟨u,v,uw,uv⟩
  let r : Dj_val_m s := ⟨l,w,lw,lv⟩
  obtain_dep ⟨i,iv,eq⟩ := s.win.realize_l Z (s.win.principal_l Z s.coord) (p.eq_l Z r)
  have ie := t.family.limit.1.transitive s.v s.low i iv
  have iy := (e.row_l Z ie fu xy).mp (con i iv)
  have vw : v = w := (eq y y iy (last i iv)).mp rfl
  exact vw ▸ zv

end YesMetaZFC.SetTheory.InnerModel.Dj_shift_base_d
