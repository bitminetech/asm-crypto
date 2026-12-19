import Proofs.BlsMillerLoop.ARMInitialize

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
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)

structure Fixed (s t : Arm64.State) : Prop where
  x19 : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  x22 : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  x20 : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  x21 : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  x18 : t.readReg64 (.gpr 18) = s.readReg64 (.gpr 18)
  x27 : t.readReg64 (.gpr 27) = s.readReg64 (.gpr 27)
  x28 : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)
  x29 : t.readReg64 (.gpr 29) = s.readReg64 (.gpr 29)
  vregs : t.vregs = s.vregs
  fpsr : t.fpsr = s.fpsr
  tpidrEl0 : t.tpidrEl0 = s.tpidrEl0

structure Arguments (b : Buffers) (s : Arm64.State) : Prop extends Pointers b s where
  pairs : s.readReg64 (.gpr 20) = b.pairs
  size : s.readReg64 (.gpr 21) = BitVec.ofNat 64 b.count

structure Index (i : Nat) (s : Arm64.State) : Prop where
  idx : s.readReg64 (.gpr 24) = BitVec.ofNat 64 i
  parameter : s.readReg64 (.gpr 23) = BlsMillerLoop.parameter

variable {s t u : Arm64.State} {i : Nat} {b : Buffers}

theorem Fixed.refl (s : Arm64.State) : Fixed s s := by constructor <;> rfl

theorem InPass.fixed (h : InPass s t) : Fixed s t :=
  ⟨h.x19,h.x22,h.x20,h.x21,h.x18,h.x27,h.x28,h.x29,h.vregs,h.fpsr,h.tpidrEl0⟩

theorem Fixed.trans (h : Fixed s t) (g : Fixed t u) : Fixed s u :=
  ⟨g.x19.trans h.x19,g.x22.trans h.x22,g.x20.trans h.x20,g.x21.trans h.x21,g.x18.trans h.x18,g.x27.trans h.x27,g.x28.trans h.x28,g.x29.trans h.x29,g.vregs.trans h.vregs,g.fpsr.trans h.fpsr,g.tpidrEl0.trans h.tpidrEl0⟩

theorem Arguments.keep (a : Arguments b s) (h : Fixed s t) : Arguments b t :=
  ⟨⟨h.x19.trans a.acc,h.x22.trans a.work⟩,h.x20.trans a.pairs,h.x21.trans a.size⟩

theorem Index.keep (h : Index i s) (p : InPass s t) : Index i t :=
  ⟨p.x24.trans h.idx,p.x23.trans h.parameter⟩

def xAddr (base : Word) := base + BitVec.ofInt 64 arm64XDelta

def setupBits : List Instr :=
  [.adr false .x9 (BitVec.ofInt 64 (arm64XDelta - 392)),
   .ldr .W64 .X64 false .x23 (.Offset .x9 0#64),.moveWide .W64 .MOVZ .x24 62 0]

theorem bits_checked : checkStraightLine program (seedEnd true) setupBits = true := by decide +kernel

structure FirstBit (base : Word) (s t : Arm64.State) : Prop where
  fixed : Fixed s t
  index : Index 62 t
  pc : t.pc = base + 404#64
  sp : t.sp = s.sp
  mem : t.mem = s.mem
  live : t.status = s.status

theorem first_bit (base : Word) (s : Arm64.State) (pc : s.pc = base + 392#64)
    (value : s.mem.read64 (xAddr base) = parameter)
    (read : s.mem.canRead (xAddr base) 8 = true) :
    FirstBit base s (runDecoded setupBits s) := by
  have atX : base + (392#64 + BitVec.ofInt 64 (arm64XDelta - 392)) = xAddr base := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals first | apply Fixed.mk | apply Index.mk | skip
  all_goals simp (config := {decide := true}) [setupBits,runDecoded,Arm64.execInstWithSvc,
    Arm64.execLdr,Arm64.evalAddrMode,Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg,Arm64.State.writeReg,Arm64.State.readReg64,
    Arm64.State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.State.advancePC,
    Arm64.execMoveWide,Arm64.Memory.readSized,Arm64.MemWidth.bytes,pc,BitVec.add_assoc,atX,read,value]

#print axioms Fixed.refl
#print axioms InPass.fixed
#print axioms Fixed.trans
#print axioms Arguments.keep
#print axioms Index.keep
#print axioms bits_checked
#print axioms first_bit

end Crypto.BlsMillerLoop.ARM64
