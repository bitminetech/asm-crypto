import Proofs.BlsMillerLoop.RISCVFieldInputs
import Proofs.BlsMillerLoop.FieldSlice

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

structure FieldReady (b : Buffers) (k : Stack) (start s : Crypto.RISCV64.CPU) : Prop where
  aligned : Aligned b
  fits : k.fits
  top : s.reg 2 = k.child
  sa : (s.reg 2).toNat % 16 = 0
  access : Access b k.full (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true)
  placed : Mapped start s
  link : (s.reg 1).toNat % 2 = 0

variable {b : Buffers} {k : Stack} {s start : Crypto.RISCV64.CPU} {m : Arm64.Memory}

theorem FieldReady.available (v : FieldReady b k start s) {n : Nat} (room : n ≤ k.depth) :
    n ≤ (s.reg 2).toNat := by rw [v.top];exact room.trans (Stack.available v.fits)

theorem SquareArgs.slice (a : SquareArgs b s) (v : FieldReady b k start s)
    (room : 2528 ≤ k.depth) :
    FieldSlice b k (fun _ => BlsFp12Square.RISCV64.inputArea s) (BlsFp12Square.RISCV64.outputArea s)
      (BlsFp12Square.RISCV64.frame s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have eq : BlsFp12Square.RISCV64.frame s = HMACSHA256.stackRegion k.child 2528 := by
    rw [square_stack,v.top]
  have grants := v.access.squareSlice v.fits room eq
  rw [← a.areas.1,← a.areas.2] at grants
  exact grants

theorem SquareTable.separate (t : SquareTable b k s m)
    (a : SquareArgs b s) (v : FieldReady b k start s) (room : 2528 ≤ k.depth)
    (p : Word) (w : (BlsFp12Square.RISCV64.scope s).exclusive p) :
    ¬(BlsFp12Square.RISCV64.scope s).shared p := by
  have g := a.slice v room
  have hit := g.writes (p := p) w
  rintro (⟨j,code⟩|constant|input)
  · exact (t.code j).outside p hit code
  · exact t.noWrite hit constant
  · exact g.avoidInput (p := p) w 0 input

theorem MultiplyArgs.slice (a : MultiplyArgs b s) (v : FieldReady b k start s)
    (room : 1840 ≤ k.depth) :
    FieldSlice b k (BlsFp12MulLineStandard.RISCV64.inputArea s) (BlsFp12MulLineStandard.RISCV64.outputArea s)
      (BlsFp12MulLineStandard.RISCV64.frame s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
  have eq : BlsFp12MulLineStandard.RISCV64.frame s = HMACSHA256.stackRegion k.child 1840 := by
    rw [mullinestandard_stack,v.top]
  have grants := v.access.lineSlice v.fits room eq
  rw [← a.areas.1,← a.areas.2] at grants
  exact grants

theorem LineTable.separate (t : LineTable b k s m)
    (a : MultiplyArgs b s) (v : FieldReady b k start s) (room : 1840 ≤ k.depth)
    (p : Word) (w : (BlsFp12MulLineStandard.RISCV64.scope s).exclusive p) :
    ¬(BlsFp12MulLineStandard.RISCV64.scope s).shared p := by
  have g := a.slice v room
  have hit := g.writes (p := p) w
  rintro (⟨j,code⟩|constant|⟨j,input⟩)
  · exact (t.code j).outside p hit code
  · exact t.noWrite hit constant
  · exact g.avoidInput (p := p) w j input

#print axioms FieldReady.available
#print axioms SquareArgs.slice
#print axioms SquareTable.separate
#print axioms MultiplyArgs.slice
#print axioms LineTable.separate

end Crypto.BlsMillerLoop.RISCV64
