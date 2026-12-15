import Proofs.BlsG2Add.X86Selected

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 7600000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)

private theorem mix_observed (s : Cpu) (b m : GPR) (off : Val) (len : Nat) (live : s.ms = none) :
    selectorEvents (selectWith (indexed b off) len m) s =
      [(s.rip,loadQ .rdx (indexed b off) len,[⟨false,atWord s b off,8⟩]),
       (s.rip+BitVec.ofNat 64 len,xorQ .rdx .rax,[]),
       (s.rip+BitVec.ofNat 64 len+3#64,⟨.bin .and .q (.reg .rdx) (.reg m),3⟩,[]),
       (s.rip+BitVec.ofNat 64 len+6#64,xorQ .rax .rdx,[])] := by
  let a := step (loadQ .rdx (indexed b off) len) s
  let d := step (xorQ .rdx .rax) a
  let t := step ⟨.bin .and .q (.reg .rdx) (.reg m),3⟩ d
  have aa : a = _ := load_indexed s .rdx b off len live
  have dd : d = _ := step_xor_reg_reg (s := a) (len := 3) .q .rdx .rax (by rw [aa]; exact live)
  have tt : t = _ := step_and_reg_reg (s := d) (len := 3) .q .rdx m (by rw [dd,aa]; exact live)
  change [(s.rip,_,(access s (loadQ .rdx (indexed b off) len)).getD []),(a.rip,_,[]),(d.rip,_,[]),(t.rip,_,[])] = _
  rw [observed_load,tt,dd,aa]
  simp only [BitVec.add_assoc]
  rfl

private theorem tail_observed (s : Cpu) (live : s.ms = none) :
    selectorEvents selectTail s = [(s.rip,bump,[]),(s.rip+4#64,limit,[]),(s.rip+11#64,branch,[])] := by
  let t := step bump s
  have next : t.rip = s.rip+4#64 := by
    simp [t,bump,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.writeOperand]
  have tLive : t.ms = none := by
    simp [t,bump,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.writeOperand]
  have test := step_cmp_reg_imm (s := t) (len := 7) .q .rcx 288 tLive
  change [(s.rip,bump,[]),(t.rip,limit,[]),((step limit t).rip,branch,[])] = _
  rw [limit,test,next,BitVec.add_assoc]
  rfl

private theorem selection_cycle_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (index : s.regs.get .rcx = t.regs.get .rcx)
    (ptr : ∀ r ∈ ([.r13,.rsp,.rbx,.rbp,.r12] : List GPR), s.regs.get r = t.regs.get r) :
    selectorEvents selectCycle s = selectorEvents selectCycle t := by
  let head := [loadQ .rax (indexed .r13) 5]
  let a := selectWith (indexed .rsp) 4 .r15
  let b := selectWith (indexed .rsp 768) 8 .r14
  let c := selectWith (indexed .rbx) 4 .r11
  let d := selectWith (indexed .rbp) 5 .r10
  let store := [storeQ (indexed .r12) .rax 4]
  have phase0 (u : Cpu) (live : u.ms = none) : selectorEvents head u =
      [(u.rip,loadQ .rax (indexed .r13) 5,[⟨false,atWord u .r13 0,8⟩])] := by
    change [(u.rip,_,(access u (loadQ .rax (indexed .r13) 5)).getD [])] = _
    rw [observed_load]
    rfl
  have holds0 (u : Cpu) (live : u.ms = none) :
      (execute head u).rip = u.rip+5#64 ∧ (execute head u).ms = none ∧
      ∀ r ≠ .rax, (execute head u).regs.get r = u.regs.get r := by
    change (step (loadQ .rax (indexed .r13) 5) u).rip = _ ∧
      (step (loadQ .rax (indexed .r13) 5) u).ms = _ ∧
      ∀ r ≠ .rax, (step (loadQ .rax (indexed .r13) 5) u).regs.get r = u.regs.get r
    have effect := load_indexed u .rax .r13 0 5 live
    rw [effect]
    exact ⟨rfl,live,fun r h => Regs.get_set_ne _ _ _ _ (Ne.symm h)⟩
  have paired (b m : GPR) (off : Val) (len : Nat) {u v : Cpu}
      (lu : u.ms = none) (lv : v.ms = none) (pc : u.rip = v.rip)
      (ind : u.regs.get .rcx = v.regs.get .rcx) (source : u.regs.get b = v.regs.get b) :
      selectorEvents (selectWith (indexed b off) len m) u =
        selectorEvents (selectWith (indexed b off) len m) v := by
    rw [mix_observed _ _ _ _ _ lu,mix_observed _ _ _ _ _ lv,pc,atWord,atWord,ind,source]
  let su := execute head s
  let tu := execute head t
  have sp := holds0 s ls
  have tp := holds0 t lt
  have pc0 : su.rip = tu.rip := sp.1.trans ((congrArg (·+5#64) pc).trans tp.1.symm)
  have keep0 (r : GPR) (nr : r ≠ .rax) (eq : s.regs.get r = t.regs.get r) :
      su.regs.get r = tu.regs.get r := (sp.2.2 r nr).trans (eq.trans (tp.2.2 r nr).symm)
  let sv := execute a su
  let tv := execute a tu
  let sw := execute b sv
  let tw := execute b tv
  let sy := execute c sw
  let ty := execute c tw
  let sz := execute d sy
  let tz := execute d ty
  have fa := select_with su .rsp .r15 0 4 sp.2.1 (by decide)
  have ga := select_with tu .rsp .r15 0 4 tp.2.1 (by decide)
  have fb := select_with sv .rsp .r14 768 8 fa.2.2.2.1 (by decide)
  have gb := select_with tv .rsp .r14 768 8 ga.2.2.2.1 (by decide)
  have fc := select_with sw .rbx .r11 0 4 fb.2.2.2.1 (by decide)
  have gc := select_with tw .rbx .r11 0 4 gb.2.2.2.1 (by decide)
  have fd := select_with sy .rbp .r10 0 5 fc.2.2.2.1 (by decide)
  have gd := select_with ty .rbp .r10 0 5 gc.2.2.2.1 (by decide)
  have pc1 : sv.rip = tv.rip := fa.2.2.2.2.trans ((congrArg (·+13#64) pc0).trans ga.2.2.2.2.symm)
  have pc2 : sw.rip = tw.rip := fb.2.2.2.2.trans ((congrArg (·+17#64) pc1).trans gb.2.2.2.2.symm)
  have pc3 : sy.rip = ty.rip := fc.2.2.2.2.trans ((congrArg (·+13#64) pc2).trans gc.2.2.2.2.symm)
  have pc4 : sz.rip = tz.rip := fd.2.2.2.2.trans ((congrArg (·+14#64) pc3).trans gd.2.2.2.2.symm)
  have regs (r : GPR) (x : r ≠ .rax) (y : r ≠ .rdx) (same : s.regs.get r = t.regs.get r) :
      sv.regs.get r = tv.regs.get r ∧ sw.regs.get r = tw.regs.get r ∧
      sy.regs.get r = ty.regs.get r ∧ sz.regs.get r = tz.regs.get r := by
    have out1 := (fa.2.1 r x y).trans ((keep0 r x same).trans (ga.2.1 r x y).symm)
    have out2 := (fb.2.1 r x y).trans (out1.trans (gb.2.1 r x y).symm)
    have out3 := (fc.2.1 r x y).trans (out2.trans (gc.2.1 r x y).symm)
    exact ⟨out1,out2,out3,(fd.2.1 r x y).trans (out3.trans (gd.2.1 r x y).symm)⟩
  have idx := regs .rcx (by decide) (by decide) index
  have g0 : selectorEvents head s = selectorEvents head t := by
    rw [phase0 _ ls,phase0 _ lt,pc,atWord,atWord,ptr .r13 (by decide),index]
  have g1 := paired .rsp .r15 0 4 sp.2.1 tp.2.1 pc0
    (keep0 .rcx (by decide) index) (keep0 .rsp (by decide) (ptr .rsp (by decide)))
  have g2 := paired .rsp .r14 768 8 fa.2.2.2.1 ga.2.2.2.1 pc1 idx.1
    (regs .rsp (by decide) (by decide) (ptr .rsp (by decide))).1
  have g3 := paired .rbx .r11 0 4 fb.2.2.2.1 gb.2.2.2.1 pc2 idx.2.1
    (regs .rbx (by decide) (by decide) (ptr .rbx (by decide))).2.1
  have g4 := paired .rbp .r10 0 5 fc.2.2.2.1 gc.2.2.2.1 pc3 idx.2.2.1
    (regs .rbp (by decide) (by decide) (ptr .rbp (by decide))).2.2.1
  have g5 : selectorEvents store sz = selectorEvents store tz := by
    change [(sz.rip,_,(access sz (storeQ (indexed .r12) .rax 4)).getD [])] =
      [(tz.rip,_,(access tz (storeQ (indexed .r12) .rax 4)).getD [])]
    rw [observed_store,observed_store,pc4,atWord,atWord,idx.2.2.2,
      (regs .r12 (by decide) (by decide) (ptr .r12 (by decide))).2.2.2]
  have g6 : selectorEvents selectTail (execute store sz) = selectorEvents selectTail (execute store tz) := by
    change selectorEvents selectTail (step (storeQ (indexed .r12) .rax 4) sz) =
      selectorEvents selectTail (step (storeQ (indexed .r12) .rax 4) tz)
    let lastS := step (storeQ (indexed .r12) .rax 4) sz
    let lastT := step (storeQ (indexed .r12) .rax 4) tz
    have rs : lastS = _ := store_indexed _ _ _ _ fd.2.2.2.1
    have rt : lastT = _ := store_indexed _ _ _ _ gd.2.2.2.1
    have readyS : lastS.ms = none := by rw [rs]; exact fd.2.2.2.1
    have readyT : lastT.ms = none := by rw [rt]; exact gd.2.2.2.1
    have next : lastS.rip = lastT.rip := by rw [rs,rt,pc4]
    change selectorEvents selectTail lastS = selectorEvents selectTail lastT
    rw [tail_observed _ readyS,tail_observed _ readyT,next]
  have shape : selectCycle = head ++ (a ++ (b ++ (c ++ (d ++ (store ++ selectTail))))) := rfl
  rw [shape]
  simp only [selector_events_append]
  rw [g0,g1,g2,g3,g4,g5,g6]

theorem selection_public {s t : Cpu} (a : SelectorReady s) (b : SelectorReady t) (pc : s.rip = t.rip)
    (ptr : ∀ r ∈ ([.r13,.rsp,.rbx,.rbp,.r12] : List GPR), s.regs.get r = t.regs.get r)
    (n : Nat) (fits : n ≤ 36) :
    selectEvents s n = selectEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have x := selector_loop s a n (by omega)
    have y := selector_loop t b n (by omega)
    have whereAt : (selectionCPU n s).rip = (selectionCPU n t).rip := by rw [x.pc,y.pc,pc]
    have index : (selectionCPU n s).regs.get .rcx = (selectionCPU n t).regs.get .rcx := by rw [x.index,y.index]
    have bases (r : GPR) (h : r ∈ ([.r13,.rsp,.rbx,.rbp,.r12] : List GPR)) :
        (selectionCPU n s).regs.get r = (selectionCPU n t).regs.get r := by
      have same := ptr r h
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl <;>
        rw [x.kept _ (by decide) (by decide) (by decide),y.kept _ (by decide) (by decide) (by decide),same]
    exact congrArg₂ List.append (ih (by omega)) (selection_cycle_public x.live y.live whereAt index bases)

end Crypto.BlsG2Add.X86_64
