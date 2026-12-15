import Proofs.P256PointAffine.X86FourProducts

namespace Crypto.P256.PointAffine.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (moveArgument addressArgument)
open Crypto.P256.ModMul.X86_64 (PublicPointers public_trace)

set_option maxRecDepth 18000
set_option maxHeartbeats 7500000

structure SameWork (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rbp = t.regs.get .rbp
  output : s.regs.get .rbx = t.regs.get .rbx
  pool : s.regs.get .r15 = t.regs.get .r15

theorem SameWork.address {s t : Cpu} (h : SameWork s t) (op : Operand) :
    slotAddress s op = slotAddress t op := by cases op <;> simp only [slotAddress, h.stack, h.input, h.output]

theorem SameWork.after {s t u v : Cpu} (h : SameWork s t) (a : Registers s u)
    (b : Registers t v) (pc : u.rip = v.rip) : SameWork u v :=
  ⟨pc, a.stack.trans (h.stack.trans b.stack.symm), a.input.trans (h.input.trans b.input.symm),
    a.output.trans (h.output.trans b.output.symm), a.table.trans (h.pool.trans b.table.symm)⟩

private theorem slot_observed (dst : GPR) (op : Operand) (s : Cpu) :
    Image.parent.observes s (slot dst op) = some [] := by
  cases op <;> rfl

private theorem arguments_public {s t : Cpu} (same : SameWork s t) (i : ProductIndex)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (arguments (product i)) s = parentTrace (arguments (product i)) t := by
  let op := product i
  let d := slot .rdi op.output
  let l := slot .rsi op.left
  let r := slot .rdx op.right
  let m := moveArgument .rcx .r15
  have dData (s : Cpu) : Image.parent.observes s d = some [] := slot_observed _ _ _
  have lData (s : Cpu) : Image.parent.observes s l = some [] := slot_observed _ _ _
  have rData (s : Cpu) : Image.parent.observes s r = some [] := slot_observed _ _ _
  have mData (s : Cpu) : Image.parent.observes s m = some [] := rfl
  have trace (q : Cpu) (live : q.ms = none) :
      parentTrace [d, l, r, m] q =
        [(q.rip, d, []), (q.rip + BitVec.ofNat 64 d.len, l, []),
          (q.rip + BitVec.ofNat 64 d.len + BitVec.ofNat 64 l.len, r, []),
          (q.rip + BitVec.ofNat 64 d.len + BitVec.ofNat 64 l.len + BitVec.ofNat 64 r.len, m, [])] := by
    let one := withArgument q .rdi (slotAddress q op.output) d.len
    let two := withArgument one .rsi (slotAddress one op.left) l.len
    have dStep : step d q = one := slot_step q _ _ live
    have lStep : step l one = two := slot_step one _ _ live
    have rStep : step r two = withArgument two .rdx (slotAddress two op.right) r.len := slot_step two _ _ live
    simp only [parentTrace, dData, lData, rData, mData, Option.getD_some, dStep, lStep, rStep]
    rfl
  change parentTrace [d, l, r, m] s = parentTrace [d, l, r, m] t
  rw [trace s liveS, trace t liveT, same.pc]

private theorem child_canonical {base : Val} {a : Authority} {s : Cpu} (r : Resources base a s) :
    canonical (multiplyBase base) = true := by
  have first := (r.access (.leaf .multiply)).code 0 (by decide +kernel)
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, ← linked_multiplier] using first.1

theorem product_trace_public {base : Val} {a b : Authority} {s t : Cpu}
    (i : ProductIndex) (same : SameWork s t) (pc : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (aReady : Resources base a s) (bReady : Resources base b t)
    (ra : ProductResult base i s (performed i s)) (rb : ProductResult base i t (performed i t)) :
    productEvents i s = productEvents i t := by
  have ea := entered_effect base i s aReady.live pc (child_canonical aReady)
  have eb := entered_effect base i t bReady.live (same.pc.symm.trans pc) (child_canonical bReady)
  have shared : PublicPointers (entered i s) (entered i t) :=
    ⟨ea.stack.trans ((congrArg (fun p => p - 8#64) same.stack).trans eb.stack.symm),
      ea.output.trans ((same.address _).trans eb.output.symm),
      ea.left.trans ((same.address _).trans eb.left.symm),
      ea.right.trans ((same.address _).trans eb.right.symm),
      ea.modulus.trans (same.pool.trans eb.modulus.symm)⟩
  have leaf := public_trace ea.pc eb.pc ra.child rb.child shared
  have preparedA := prepare (product i) s aReady.live
  have bs := prepare (product i) t bReady.live
  have argsPC := preparedA.pc.trans ((congrArg (fun p => p + BitVec.ofNat 64 (((arguments (product i)).map Instr.len).sum))
    same.pc).trans bs.pc.symm)
  have argsSP := preparedA.stack.trans (same.stack.trans bs.stack.symm)
  dsimp only [productEvents]
  rw [arguments_public same i aReady.live bReady.live, argsPC, argsSP, leaf]

attribute [local irreducible] performed in
theorem products_trace_public {base : Val} {a b : Authority} {s t : Cpu} (same : SameWork s t)
    (pc : s.rip = base + 85#64) (ra : ProductControls base a s) (rb : ProductControls base b t) :
    allProductEvents s = allProductEvents t := by
  have a2 := ra.r0.registers.trans ra.r1.registers
  have b2 := rb.r0.registers.trans rb.r1.registers
  have a3 := a2.trans ra.r2.registers
  have b3 := b2.trans rb.r2.registers
  have same1 := same.after ra.r0.registers rb.r0.registers (ra.r0.pc.trans rb.r0.pc.symm)
  have same2 := same.after a2 b2 (ra.r1.pc.trans rb.r1.pc.symm)
  have same3 := same.after a3 b3 (ra.r2.pc.trans rb.r2.pc.symm)
  have trace0 := product_trace_public 0 same pc ra.s0 rb.s0 ra.r0 rb.r0
  have trace1 := product_trace_public 1 same1 ra.r0.pc ra.s1 rb.s1 ra.r1 rb.r1
  have trace2 := product_trace_public 2 same2 ra.r1.pc ra.s2 rb.s2 ra.r2 rb.r2
  have trace3 := product_trace_public 3 same3 ra.r2.pc ra.s3 rb.s3 ra.r3 rb.r3
  simp only [allProductEvents, trace0, trace1, trace2, trace3]

end Crypto.P256.PointAffine.X86_64
