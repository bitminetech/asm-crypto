import Proofs.BlsPsi.ARMConjugation

namespace Crypto.BlsPsi.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsPsi2 (readCoordinate)
open Crypto.BlsPsi2.ARM64 (PlatformFrame platform_of_x18)

structure ProductAt {base : Address} (c : Invocation base) (y : Bool) (s t : State) : Prop where
  pc : t.pc = base+BitVec.ofNat 64 (if y then 264 else 204)
  stack : t.sp = s.sp
  live : t.status = .Running
  x19 : t.readReg64 .x19 = s.readReg64 .x19
  x20 : t.readReg64 .x20 = s.readReg64 .x20
  x21 : t.readReg64 .x21 = s.readReg64 .x21
  x22 : t.readReg64 .x22 = s.readReg64 .x22
  platform : PlatformFrame s t
  value : readCoordinate t.mem (s.sp+coordinateOffset y) =
    BlsFp6Mul.product (constantValue y) (readCoordinate s.mem (s.sp+192#64))
  outside : ∀ p, ¬(resultCoordinate c.cpu y).Contains p → ¬(mulFrame c.cpu).Contains p → t.mem.cells p = s.mem.cells p

def coordinateProduct (y : Bool) (s : State) := multiplied (mulEntered y s)

private def keepMul (r : Nat) : Bool := r == 18 || r == 19 || r == 20 || r == 21 || r == 22

set_option maxRecDepth 16000 in
theorem coordinate_product {base : Address} (c : Invocation base) (y : Bool) (s : State)
    (pc : s.pc = base+BitVec.ofNat 64 (mulArgsSite y))
    (stack : s.sp = c.cpu.sp-384#64) (constant : s.readReg64 .x21 = (multipliersArea base).base)
    (keeps : ∀ p, constantMember base p → s.mem.cells p = c.cpu.mem.cells p)
    (effect : MulEffect (mulEntered y s) (coordinateProduct y s)) :
    ProductAt c y s (coordinateProduct y s) := by
  let e := mulEntered y s
  let t := coordinateProduct y s
  have pointers := mul_pointers y s
  have dst : Mul.result e = resultCoordinate c.cpu y := by
    change (⟨e.readReg64 .x0,96⟩ : Region) = _
    rw [pointers.result,stack,mul_result_shape]
  have left : Mul.left e = mulConstant base y := by
    change (⟨e.readReg64 .x1,96⟩ : Region) = _
    rw [pointers.constant,constant,mul_constant_shape]
  have work : Mul.stackRegion e = mulFrame c.cpu := by
    change (⟨e.sp-384#64,384⟩ : Region) = _
    rw [pointers.stack,stack,mul_frame_shape]
  have offset : BitVec.ofNat 64 ((mulSite y).offset+4) = BitVec.ofNat 64 (if y then 264 else 204) := by
    cases y <;> rfl
  have endPC := effect.ret.trans ((mul_return pc).trans (congrArg (base+·) offset))
  have move := Crypto.AES128CTR.ARM64.decoded_register_frame keepMul (mulArgs y) s (by cases y <;> decide +kernel)
  have kept (r : BitVec 5) (active : keepMul r.toNat = true) (lr : Reg.gpr r ≠ .lr) :
      e.readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (entered_register (mulSite y) (mulReady y s) (.gpr r) lr).trans (move.regs r active)
  have x18 : t.readReg64 .x18 = s.readReg64 .x18 :=
    (congrFun effect.abi.nonvolatile (0 : Fin 13)).trans (kept 18#5 (by decide) (by decide))
  have x19 : t.readReg64 .x19 = s.readReg64 .x19 :=
    (congrFun effect.abi.nonvolatile (1 : Fin 13)).trans (kept 19#5 (by decide) (by decide))
  have x20 : t.readReg64 .x20 = s.readReg64 .x20 :=
    (congrFun effect.abi.nonvolatile (2 : Fin 13)).trans (kept 20#5 (by decide) (by decide))
  have x21 : t.readReg64 .x21 = s.readReg64 .x21 :=
    (congrFun effect.abi.nonvolatile (3 : Fin 13)).trans (kept 21#5 (by decide) (by decide))
  have x22 : t.readReg64 .x22 = s.readReg64 .x22 :=
    (congrFun effect.abi.nonvolatile (4 : Fin 13)).trans (kept 22#5 (by decide) (by decide))
  have stage : PlatformFrame s t := platform_of_x18 x18 (effect.abi.vectors.trans move.vectors)
    (effect.abi.fpsr.trans move.fpsr) (effect.abi.threadPointer.trans move.threadPointer)
  refine ⟨endPC,effect.abi.stack.trans pointers.stack,effect.live,x19,x20,x21,x22,stage,?_,?_⟩
  · have answer := effect.value
    rw [left,pointers.mem,coordinate_constant c y keeps] at answer
    change readCoordinate t.mem (e.readReg64 .x0) =
      BlsFp6Mul.product (constantValue y) (readCoordinate s.mem (e.readReg64 .x2)) at answer
    rw [pointers.result,pointers.temporary] at answer
    exact answer
  · intro p output frame
    exact (effect.outside p (dst.symm ▸ output) (work.symm ▸ frame)).trans (congrArg (fun m => m.cells p) pointers.mem)

theorem multiplication_paired {base : Address} {c d : Invocation base} {s t : State} {y : Bool} {past}
    (priorL : LinkedExecution (imageAt base) c.cpu past s)
    (priorR : LinkedExecution (imageAt base) d.cpu past t)
    (same : SamePublic c.cpu d.cpu)
    (pcL : s.pc = base+BitVec.ofNat 64 (mulArgsSite y))
    (pcR : t.pc = base+BitVec.ofNat 64 (mulArgsSite y))
    (stackL : s.sp = c.cpu.sp-384#64) (stackR : t.sp = d.cpu.sp-384#64)
    (constL : s.readReg64 .x21 = (multipliersArea base).base)
    (constR : t.readReg64 .x21 = (multipliersArea base).base)
    (liveL : s.status = .Running) (liveR : t.status = .Running)
    (keepsL : ∀ p, constantMember base p → s.mem.cells p = c.cpu.mem.cells p)
    (keepsR : ∀ p, constantMember base p → t.mem.cells p = d.cpu.mem.cells p)
    (reducedL : BlsFp6Mul.reduced (BlsPsi2.readCoordinate s.mem (s.sp+192#64)))
    (reducedR : BlsFp6Mul.reduced (BlsPsi2.readCoordinate t.mem (t.sp+192#64))) :
    ∃ events, events.length = 1183 ∧
      LinkedExecution (imageAt base) s events (coordinateProduct y s) ∧
      LinkedExecution (imageAt base) t events (coordinateProduct y t) ∧
      ProductAt c y s (coordinateProduct y s) ∧ ProductAt d y t (coordinateProduct y t) := by
  let left := mul_invocation c priorL pcL liveL stackL constL (known_mul_values c keepsL reducedL)
  let right := mul_invocation d priorR pcR liveR stackR constR (known_mul_values d keepsR reducedR)
  have sp : s.sp = t.sp := by rw [stackL,stackR,same.sp]
  have ptrL := mul_pointers y s
  have ptrR := mul_pointers y t
  have regs : Crypto.AES128CTR.ARM64.PublicRegisters Mul.publicEntry left.cpu right.cpu := by
    refine ⟨left.pc.trans right.pc.symm,?_,?_⟩
    · change (mulEntered y s).sp = (mulEntered y t).sp
      rw [ptrL.stack,ptrR.stack,sp]
    · intro reg member
      simp [Crypto.BlsFp2Mul.ARM64.publicEntry] at member
      rcases member with rfl | rfl | rfl | rfl
      · change (mulEntered y s).readReg64 .x0 = (mulEntered y t).readReg64 .x0
        rw [ptrL.result,ptrR.result,sp]
      · change (mulEntered y s).readReg64 .x1 = (mulEntered y t).readReg64 .x1
        rw [ptrL.constant,ptrR.constant,constL,constR]
      · change (mulEntered y s).readReg64 .x2 = (mulEntered y t).readReg64 .x2
        rw [ptrL.temporary,ptrR.temporary,sp]
      · change (mulEntered y s).readReg64 .lr = (mulEntered y t).readReg64 .lr
        rw [mul_return pcL,mul_return pcR]
  obtain ⟨trace,len,a,b⟩ := mul_paired left right regs
  have setupL := mul_entered pcL liveL (priorL.keeps_code (c.loaded .wrapper))
  have setupR := mul_entered pcR liveR (priorR.keeps_code (d.loaded .wrapper))
  have samePC : s.pc = t.pc := pcL.trans pcR.symm
  rw [← samePC,← sp] at setupR
  refine ⟨_,?_,setupL.append a,setupR.append b,coordinate_product c y s pcL stackL constL keepsL (mul_effect left),
    coordinate_product d y t pcR stackR constR keepsR (mul_effect right)⟩
  rw [List.length_append,len]
  rfl

end Crypto.BlsPsi.ARM64
