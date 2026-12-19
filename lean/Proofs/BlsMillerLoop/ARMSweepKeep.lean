import Proofs.BlsMillerLoop.ARMSweepEffect

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)

structure InPass (s t : Arm64.State) : Prop where
  x19 : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  x22 : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  x20 : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  x21 : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  x23 : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  x24 : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  x27 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  x28 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  x29 : t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29)
  vregs : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tpidrEl0 : t.tpidrEl0 = s.tpidrEl0

variable {s t u : Arm64.State} {b : Buffers} {base : Word} {i : Nat}

theorem Carried.pass (h : Carried s t) : InPass s t :=
  ⟨h.x19,h.x22,h.x20,h.x21,h.x23,h.x24,h.x18,h.x27,h.x28,h.x29,h.vregs,h.fpsr,h.tpidrEl0⟩

theorem InPass.trans (a : InPass s t) (b : InPass t u) : InPass s u :=
  ⟨b.x19.trans a.x19,b.x22.trans a.x22,b.x20.trans a.x20,b.x21.trans a.x21,b.x23.trans a.x23,b.x24.trans a.x24,b.x18.trans a.x18,b.x27.trans a.x27,b.x28.trans a.x28,b.x29.trans a.x29,b.vregs.trans a.vregs,b.fpsr.trans a.fpsr,b.tpidrEl0.trans a.tpidrEl0⟩

theorem bump_saved (s : Arm64.State) : InPass s (runDecoded bump s) := by
  constructor <;> rfl

def SweepMemory (s : Arm64.State) := s.mem

structure Advanced (phase : Sweep) (base : Word) (b : Buffers) (i : Nat) (s t : Arm64.State) : Prop where
  kept : InPass s t
  stack : t.sp = s.sp
  row : t.readReg64 .x25 = b.row (i+1)
  count : t.readReg64 .x26 = BitVec.ofNat 64 (b.count - (i+1))
  pc : t.pc = base + BitVec.ofNat 64 (phase.next i b.count)
  mem : memory t = SweepMemory s
  live : t.status = s.status

theorem Sweep.advanced (phase : Sweep) (v : b.Valid) (hi : i < b.count)
    (pos : s.pc = base + BitVec.ofNat 64 phase.bumpAt)
    (row : s.readReg64 .x25 = b.row i) (left : s.readReg64 .x26 = BitVec.ofNat 64 (b.count - i)) :
    Advanced phase base b i s (phase.advance s) := by
  obtain ⟨a,b',_⟩ := next_row v hi row left
  obtain ⟨_,_,_,_,sp,m,l⟩ := bumped s
  rw [phase.effect v hi pos row left]
  have h := bump_saved s
  exact ⟨⟨h.x19,h.x22,h.x20,h.x21,h.x23,h.x24,h.x18,h.x27,h.x28,h.x29,h.vregs,h.fpsr,h.tpidrEl0⟩,sp,a,b',rfl,m,l⟩

#print axioms Carried.pass
#print axioms InPass.trans
#print axioms bump_saved
#print axioms Sweep.advanced

end Crypto.BlsMillerLoop.ARM64
