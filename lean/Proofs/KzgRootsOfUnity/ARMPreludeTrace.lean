import Proofs.KzgRootsOfUnity.ARMPureTrace
import Proofs.KzgRootsOfUnity.ARMMemoryTrace

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64
open Crypto.HMACSHA256.ARM64 (decodedEvents_append)

set_option maxHeartbeats 1500000 in
theorem prelude_events {base : Word} {s t : State} {k : Nat} (lower : 1 ≤ k) (upper : k ≤ 32)
    (leftOrder : s.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k))
    (rightOrder : t.readReg64 .x20 = BitVec.ofNat 64 (2 ^ k))
    (leftPc : s.pc = base + 0x28#64) (rightPc : t.pc = base + 0x28#64) (stack : s.sp = t.sp)
    (left : PreludeGrants base s) (right : PreludeGrants base t) :
    preludeTrace s = preludeTrace t := by
  let a := afterOrder s
  let b := afterOrder t
  let c := afterExponentLoad a
  let d := afterExponentLoad b
  let e := afterExponentShift c
  let f := afterExponentShift d
  obtain ⟨al, aneg, apc₀, am, asp, _⟩ := order_count k lower upper s leftOrder
  obtain ⟨bl, bneg, bpc₀, bm, bsp, _⟩ := order_count k lower upper t rightOrder
  have apc : a.pc = base + 0x38#64 := by rw [apc₀, leftPc, BitVec.add_assoc]; rfl
  have bpc : b.pc = base + 0x38#64 := by rw [bpc₀, rightPc, BitVec.add_assoc]; rfl
  have addrA : a.pc + BitVec.ofNat 64 (arm64ExponentOffset - 0x38) = exponentAddress base := by
    rw [apc, BitVec.add_assoc]
    rfl
  have addrB : b.pc + BitVec.ofNat 64 (arm64ExponentOffset - 0x38) = exponentAddress base := by
    rw [bpc, BitVec.add_assoc]
    rfl
  have ar (i : Fin 4) :
      a.mem.canRead (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [am]
    exact left.readable i
  have br (i : Fin 4) :
      b.mem.canRead (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [bm]
    exact right.readable i
  have readA := exponent_load a (exponentAddress base) addrA (by simpa using ar 0) (ar 1) (ar 2) (ar 3)
  have readB := exponent_load b (exponentAddress base) addrB (by simpa using br 0) (br 1) (br 2) (br 3)
  obtain ⟨_, _, _, _, cl, cr, cpc, csp, cm, _⟩ := readA
  obtain ⟨_, _, _, _, dl, dr, dpc, dsp, dm, _⟩ := readB
  have traceA := exponent_load_events a (exponentAddress base) addrA (by simpa using ar 0) (ar 1) (ar 2) (ar 3)
  have traceB := exponent_load_events b (exponentAddress base) addrB (by simpa using br 0) (br 1) (br 2) (br 3)
  have loadsEqual : Crypto.HMACSHA256.ARM64.decodedEvents exponentLoad a =
      Crypto.HMACSHA256.ARM64.decodedEvents exponentLoad b := by
    rw [traceA, traceB, apc, bpc, asp, bsp, stack]
  have points : c.pc = d.pc := cpc.trans (congrArg (· + 12#64) (apc.trans bpc.symm) |>.trans dpc.symm)
  have spaces : c.sp = d.sp := csp.trans (asp.trans (stack.trans (bsp.symm.trans dsp.symm)))
  obtain ⟨_, _, _, _, epc, esp, em, _⟩ := exponent_shift_words c k lower upper (cl.trans al) (cr.trans aneg)
  obtain ⟨_, _, _, _, fpc, fsp, fm, _⟩ := exponent_shift_words d k lower upper (dl.trans bl) (dr.trans bneg)
  have eStack : e.sp = s.sp := esp.trans (csp.trans asp)
  have fStack : f.sp = t.sp := fsp.trans (dsp.trans bsp)
  have eAligned : e.spAligned = true := by simpa only [State.spAligned, eStack] using left.aligned
  have fAligned : f.spAligned = true := by simpa only [State.spAligned, fStack] using right.aligned
  have ew (i : Fin 4) : e.mem.canWrite (e.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [em, cm, am, eStack]
    exact left.writable i
  have fw (i : Fin 4) : f.mem.canWrite (f.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [fm, dm, bm, fStack]
    exact right.writable i
  have storePc : e.pc = f.pc := epc.trans (congrArg (· + 40#64) points |>.trans fpc.symm)
  have storeSp : e.sp = f.sp := eStack.trans (stack.trans fStack.symm)
  have ePos := exponent_store_position e eAligned ew
  have fPos := exponent_store_position f fAligned fw
  have argsAgree := generator_argument_events
    (s := Crypto.ARM64.Imported.runDecoded writeExponent e)
    (t := Crypto.ARM64.Imported.runDecoded writeExponent f)
    (ePos.1.trans ((congrArg (· + 8#64) storePc).trans fPos.1.symm))
    (ePos.2.trans (storeSp.trans fPos.2.symm))
  unfold preludeTrace preludePrefixTrace
  rw [order_events (leftPc.trans rightPc.symm) stack, loadsEqual, exponent_shift_events points spaces,
    decodedEvents_append, decodedEvents_append, exponent_store_events e eAligned ew,
    exponent_store_events f fAligned fw, storePc, storeSp, argsAgree]

end Crypto.Kzg.RootsOfUnity.ARM64
