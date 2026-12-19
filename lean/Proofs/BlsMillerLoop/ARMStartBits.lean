import Proofs.BlsMillerLoop.ARMFirstBit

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
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

def bits (s : Arm64.State) := runDecoded setupBits s
def bitEvents (s : Arm64.State) := decodedEvents setupBits s

theorem bit_length (s : Arm64.State) : (bitEvents s).length = 3 := rfl

theorem bit_events (base : Word) (s : Arm64.State) (pc : s.pc = base + 392#64)
    (read : s.mem.canRead (xAddr base) 8 = true) :
    bitEvents s = [⟨base+392#64,base+396#64,s.sp,s.sp,[]⟩,
      ⟨base+396#64,base+400#64,s.sp,s.sp,[⟨false,xAddr base,8⟩]⟩,
      ⟨base+400#64,base+404#64,s.sp,s.sp,[]⟩] := by
  have atX : base + (392#64 + BitVec.ofInt 64 (arm64XDelta - 392)) = xAddr base := rfl
  simp (config := {decide := true}) [bitEvents,setupBits,decodedEvents,instructionObservation,
    Crypto.ARM64.Imported.dataAccesses,Arm64.execInstWithSvc,Arm64.execLdr,Arm64.evalAddrMode,
    Arm64.checkAddrSPAligned,Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.State.writeReg,
    Arm64.State.readReg64,Arm64.State.writeReg64,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.State.advancePC,Arm64.execMoveWide,Arm64.Memory.readSized,Arm64.MemWidth.bytes,
    pc,BitVec.add_assoc,atX,read]

theorem Initialized.begin (g : Initialized base b k xs s)
    (value : s.mem.read64 (xAddr base) = parameter)
    (read : s.mem.canRead (xAddr base) 8 = true) :
    Path base s (bitEvents s) (bits s) ∧ FirstBit base s (bits s) ∧
    Active base b k (bits s) ∧ Holds b (memory (bits s)) (BlsMillerLoop.start xs) := by
  have h := g.active
  have f := first_bit base s g.pos value read
  have path : Path base s (bitEvents s) (bits s) :=
    fragment_exact h.placed bits_checked g.pos (f.live.trans h.live)
  have mem : memory (bits s) = memory s := f.mem
  refine ⟨path,f,h.advance path f.sp (f.live.trans h.live),?_⟩
  rw [mem]
  exact g.value

#print axioms bit_length
#print axioms bit_events
#print axioms Initialized.begin

end Crypto.BlsMillerLoop.ARM64
