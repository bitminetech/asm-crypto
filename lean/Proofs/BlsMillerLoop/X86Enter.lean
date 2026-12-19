import Proofs.BlsMillerLoop.X86Call
import Proofs.BlsMillerLoop.X86Arguments
import Proofs.BlsMillerLoop.X86Field
import Proofs.BlsMillerLoop.Dispatch

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.X86_64 (byteView_write64 read64_write64)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMiller (Inputs)

variable {s t start : X86.Cpu} {b : Buffers} {len : Word} {left right : List Row}
  {r : Row} {f : Fp12} {add : Bool} {v : Crypto.BlsMillerLoop.State}
  (base : Word) (site : Nat) (delta : Int)

theorem call_link (s : X86.Cpu) :
    (entered base site delta s).mem.readSize .q ((entered base site delta s).regs.get .rsp) =
      base + BitVec.ofNat 64 (site+5) :=
  read64_write64 _ _ _

theorem Prepared.child (h : Prepared s t len) (top : s.regs.get .rsp = (X86_64.stack start).body) :
    (entered base site delta t).regs.get .rsp = (X86_64.stack start).child := by
  rw [call_sp,h.stack,top]
  rfl

theorem Prepared.dispatch (h : Prepared s t len) (top : s.regs.get .rsp = (X86_64.stack start).body)
    (fits : (X86_64.stack start).fits) :
    Dispatch (X86_64.stack start) (X86_64.memory s) (X86_64.memory (entered base site delta t)) := by
  have valid : (X86_64.stack start).returnSlot.Valid := by
    rw [← Stack.slice_link]
    exact HMACSHA256.regionSlice_valid _ _ _ (Stack.valid fits) (by exact Nat.le_trans (by decide : 2712+8 ≤ 2776) (Nat.le_refl _))
  intro p away
  change (Crypto.X86_64.byteView (t.mem.writeSize .q (t.regs.get .rsp - 8#64)
    (base + BitVec.ofNat 64 (site+5)))).cells p = _
  rw [h.memory,h.stack,top,byteView_write64]
  apply write64_cells_outside
  exact caller_outside_delta _ valid p away

theorem Prepared.double (h : Prepared s t len) (top : s.regs.get .rsp = (X86_64.stack start).body)
    (fits : (X86_64.stack start).fits) (frame : Frame b (X86_64.stack start).full)
    (args : DoubleArgs b left.length t) (walk : Walk b (X86_64.memory s) false left (r::right) f) :
    let u := entered base site delta t
    Walk b (X86_64.memory u) false left (r::right) f ∧
      Inputs (BlsMillerDouble.X86_64.locations u) (X86_64.memory u) := by
  have next := (h.dispatch base site delta top fits).walk fits frame walk
  exact ⟨next,(args.called base site delta).inputs next⟩

theorem Prepared.addition (h : Prepared s t len) (top : s.regs.get .rsp = (X86_64.stack start).body)
    (fits : (X86_64.stack start).fits) (frame : Frame b (X86_64.stack start).full)
    (args : AddArgs b left.length t) (walk : Walk b (X86_64.memory s) true left (r::right) f) :
    let u := entered base site delta t
    Walk b (X86_64.memory u) true left (r::right) f ∧
      Inputs (BlsMillerAdd.X86_64.locations u) (X86_64.memory u) := by
  have next := (h.dispatch base site delta top fits).walk fits frame walk
  exact ⟨next,(args.called base site delta).inputs next⟩

theorem SquareArgs.called (h : SquareArgs b t) :
    SquareArgs b (entered base site delta t) :=
  ⟨h.input,h.result⟩

theorem Prepared.square (h : Prepared s t len) (top : s.regs.get .rsp = (X86_64.stack start).body)
    (fits : (X86_64.stack start).fits) (frame : Frame b (X86_64.stack start).full)
    (args : t.regs.get .rdi = b.f ∧ t.regs.get .rsi = b.work)
    (value : Holds b (X86_64.memory s) v) :
    let u := entered base site delta t
    SquareArgs b u ∧ Holds b (X86_64.memory u) v :=
  ⟨SquareArgs.called base site delta ⟨args.1,args.2⟩,
    (h.dispatch base site delta top fits).holds fits frame value⟩

theorem MultiplyArgs.called (h : MultiplyArgs b t) :
    MultiplyArgs b (entered base site delta t) :=
  ⟨h.input,h.line,h.result⟩

theorem Prepared.multiply (h : Prepared s t len) (top : s.regs.get .rsp = (X86_64.stack start).body)
    (fits : (X86_64.stack start).fits) (frame : Frame b (X86_64.stack start).full)
    (args : t.regs.get .rdi = b.f ∧ t.regs.get .rsi = b.work ∧ t.regs.get .rdx = b.temp)
    (count : left.length + (right.length + 1) = b.count)
    (value : Pending b (X86_64.memory s) add left right r f) :
    let u := entered base site delta t
    MultiplyArgs b u ∧ Pending b (X86_64.memory u) add left right r f ∧
      BlsFp12MulLineStandard.canonicalInputs (BlsFp12MulLineStandard.X86_64.inputValue u) := by
  have a : MultiplyArgs b t := ⟨args.1,args.2.1,args.2.2⟩
  have next := (h.dispatch base site delta top fits).pending fits frame count value
  have ports := a.called base site delta
  exact ⟨ports,next,ports.canonical next⟩

#print axioms call_link
#print axioms Prepared.child
#print axioms Prepared.dispatch
#print axioms Prepared.double
#print axioms Prepared.addition
#print axioms SquareArgs.called
#print axioms Prepared.square
#print axioms MultiplyArgs.called
#print axioms Prepared.multiply

end Crypto.BlsMillerLoop.X86_64
