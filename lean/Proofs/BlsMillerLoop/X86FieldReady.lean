import Proofs.BlsMillerLoop.X86FieldInputs
import Proofs.BlsMillerLoop.FieldSlice

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.Baseline (Authority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]

structure FieldReady (b : Buffers) (k : Stack) (start s : X86.Cpu) (auth : Authority) : Prop where
  aligned : Aligned b
  fits : k.fits
  top : s.regs.get .rsp = k.child
  sa : (s.regs.get .rsp).toNat % 16 = 8
  access : Access b k.full (fun p => X86.canonical p = true ∧ auth.readable p)
    (fun p => X86.canonical p = true ∧ auth.writable p)
  placed : Placed start s auth
  link : k.link = 8
  live : s.ms = none
  target : X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

variable {b : Buffers} {k : Stack} {s start : X86.Cpu} {m : Arm64.Memory} {auth : Authority}

theorem FieldReady.available (v : FieldReady b k start s auth) {n : Nat} (room : n ≤ k.depth) :
    n ≤ (s.regs.get .rsp).toNat := by rw [v.top];exact room.trans (Stack.available v.fits)

theorem SquareArgs.slice (a : SquareArgs b s) (v : FieldReady b k start s auth)
    (room : 2344 ≤ k.depth) :
    FieldSlice b k (fun _ => BlsFp12Square.X86_64.inputArea s) (BlsFp12Square.X86_64.outputArea s)
      (BlsFp12Square.X86_64.frame s) (fun p => X86.canonical p = true ∧ auth.readable p)
    (fun p => X86.canonical p = true ∧ auth.writable p) := by
  have eq : BlsFp12Square.X86_64.frame s = HMACSHA256.stackRegion k.child 2344 := by
    rw [square_stack,v.top]
  have grants := v.access.squareSlice v.fits room eq
  rw [← a.areas.1,← a.areas.2] at grants
  exact grants

theorem SquareTable.separate (t : SquareTable b k s m)
    (a : SquareArgs b s) (v : FieldReady b k start s auth) (room : 2344 ≤ k.depth)
    (p : Word) (w : (BlsFp12Square.X86_64.scope s).exclusive p) :
    ¬(BlsFp12Square.X86_64.scope s).shared p := by
  have g := a.slice v room
  have hit := g.writes (p := p) w
  rintro (⟨j,code⟩|constant|incoming|input)
  · exact (t.code j).outside p hit code
  · exact t.noWrite hit constant
  · have link : BlsFp12Square.X86_64.incoming s = k.returnSlot := link_eq v.top v.link
    rw [link] at incoming
    exact g.link (p := p) w incoming
  · exact g.avoidInput (p := p) w 0 input

theorem MultiplyArgs.slice (a : MultiplyArgs b s) (v : FieldReady b k start s auth)
    (room : 1704 ≤ k.depth) :
    FieldSlice b k (BlsFp12MulLineStandard.X86_64.inputArea s) (BlsFp12MulLineStandard.X86_64.outputArea s)
      (BlsFp12MulLineStandard.X86_64.frame s) (fun p => X86.canonical p = true ∧ auth.readable p)
    (fun p => X86.canonical p = true ∧ auth.writable p) := by
  have eq : BlsFp12MulLineStandard.X86_64.frame s = HMACSHA256.stackRegion k.child 1704 := by
    rw [mullinestandard_stack,v.top]
  have grants := v.access.lineSlice v.fits room eq
  rw [← a.areas.1,← a.areas.2] at grants
  exact grants

theorem LineTable.separate (t : LineTable b k s m)
    (a : MultiplyArgs b s) (v : FieldReady b k start s auth) (room : 1704 ≤ k.depth)
    (p : Word) (w : (BlsFp12MulLineStandard.X86_64.scope s).exclusive p) :
    ¬(BlsFp12MulLineStandard.X86_64.scope s).shared p := by
  have g := a.slice v room
  have hit := g.writes (p := p) w
  rintro (⟨j,code⟩|constant|incoming|⟨j,input⟩)
  · exact (t.code j).outside p hit code
  · exact t.noWrite hit constant
  · have link : BlsFp12MulLineStandard.X86_64.incoming s = k.returnSlot := link_eq v.top v.link
    rw [link] at incoming
    exact g.link (p := p) w incoming
  · exact g.avoidInput (p := p) w j input

#print axioms FieldReady.available
#print axioms SquareArgs.slice
#print axioms SquareTable.separate
#print axioms MultiplyArgs.slice
#print axioms LineTable.separate

end Crypto.BlsMillerLoop.X86_64
