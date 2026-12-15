import Proofs.Secp256k1PointMul.ARMBaseCopy
import Proofs.Secp256k1PointMul.ARMSeed

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_write caller_outside_delta)
open Crypto.HMACSHA256 (stackRegion regionSlice stackRegion_slice regionSlice_valid regionSlice_inside
  regionSlices_disjoint disjoint_subsets)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside decodedEvents)
open Crypto.Poly1305.ARM64 (reserveLocals callerEnter enter_caller run_append checkStraightLine)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)

set_option maxRecDepth 19000
set_option maxHeartbeats 11000000

def callerStack (s : State) : Region := stackRegion s.sp 928

def savedRegion (s : State) : Region := regionSlice (callerStack s) 832 96

def inputBuffer (s : State) : Region := ⟨s.readReg64 .x0, 96⟩

def scalarBuffer (s : State) : Region := ⟨s.readReg64 .x1, 32⟩

def outputBuffer (s : State) : Region := ⟨s.readReg64 .x2, 96⟩

structure Invocation (base : BitVec 64) (s : State) : Prop where
  pc : s.pc = base
  live : s.status = .Running
  aligned : s.spAligned = true
  input : Readable s.mem (inputBuffer s)
  scalar : Readable s.mem (scalarBuffer s)
  output : Writable s.mem (outputBuffer s)
  stackRead : Readable s.mem (callerStack s)
  stackWrite : Writable s.mem (callerStack s)
  table : Readable s.mem (constants base)
  inputAligned : (inputBuffer s).base.toNat % 8 = 0
  scalarAligned : (scalarBuffer s).base.toNat % 8 = 0
  outputAligned : (outputBuffer s).base.toNat % 8 = 0
  separate : (outputBuffer s).Disjoint (inputBuffer s)
  separateScalar : (outputBuffer s).Disjoint (scalarBuffer s)
  stackInput : (callerStack s).Disjoint (inputBuffer s)
  stackScalar : (callerStack s).Disjoint (scalarBuffer s)
  stackOutput : (callerStack s).Disjoint (outputBuffer s)
  stackTable : (callerStack s).Disjoint (constants base)
  outputTable : (outputBuffer s).Disjoint (constants base)
  loaded : ∀ r, (imageAt base r).CodeLoaded s.mem
  primeWord : (readLimbs s.mem (constants base).base).value = PointAdd.prime
  inverseWord : (s.mem.read64 ((constants base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((constants base).base + 40#64)).value = infinity.y.raw.val
  coefficientWord : (readLimbs s.mem ((constants base).base + 272#64)).value = PointAdd.coefficient.raw.val

def openFrame (s : State) : State := runDecoded (callerEnter 288 ++ setup) s

structure Opened (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 44#64
  live : t.status = .Running
  stack : t.sp = s.sp - 384#64
  output : t.readReg64 .x19 = (outputBuffer s).base
  scalar : t.readReg64 .x20 = (scalarBuffer s).base
  input : t.readReg64 .x0 = (inputBuffer s).base
  table : t.readReg64 .x28 = (constants base).base
  memory : t.mem = frameMem s 96#64

private theorem opening_checked : checkStraightLine mulImage 0 (callerEnter 288 ++ setup) = true :=
  by decide +kernel

theorem saved_base (s : State) : (savedRegion s).base = s.sp - 96#64 := by
  unfold savedRegion callerStack
  rw [stackRegion_slice _ _ _ _ (by decide)]

theorem Opened.keeps {base : BitVec 64} {s t : State} (o : Opened base s t)
    (valid : (callerStack s).Valid) (p : BitVec 64) (outside : ¬(savedRegion s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  have area : (savedRegion s).Valid :=
    regionSlice_valid _ _ _ valid (by change 832 + 96 ≤ 928; decide)
  have away := caller_outside_delta _ area p outside
  rw [saved_base] at away
  rw [o.memory, frameMem]
  exact writeWords_outside _ _ _ 12 p away

theorem Invocation.writes_saved {base : BitVec 64} {s : State} (c : Invocation base s) (i : Fin 12) :
  s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  have fit : 832 + 8 * i.val + 8 ≤ (callerStack s).bytes := by
    change _ ≤ 928
    have := i.isLt
    omega
  have read := caller_region_write _ _ c.stackWrite.valid c.stackWrite.write _ _ fit
  have atSave : (callerStack s).base + BitVec.ofNat 64 832 = s.sp - 96#64 := saved_base s
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, atSave] at read
  exact read

theorem Invocation.opening {base : BitVec 64} {s : State} (c : Invocation base s) :
    LinkedExecution (imageAt base) s (decodedEvents (callerEnter 288 ++ setup) s) (openFrame s) ∧
      Opened base s (openFrame s) := by
  have frameAligned := aligned_saves c.aligned
  let reserved := reserveLocals (enteredState s 96#64) 288
  have shape : openFrame s = runDecoded setup reserved := by
    rw [openFrame, run_append, enter_caller s 288 c.aligned frameAligned c.writes_saved]
  have set := setup_effect reserved
  have reservedPC : reserved.pc = s.pc + 32#64 := by
    simp [reserved, reserveLocals, enteredState, Arm64.State.advancePC, Arm64.State.setPC, BitVec.add_assoc]
  have reservedSp : reserved.sp = s.sp - 384#64 := by
    change s.sp - 96#64 - 288#64 = _
    bv_omega
  have live : (openFrame s).status = .Running := by
    rw [shape, set.status]
    exact c.live
  refine ⟨fragment opening_checked (by simpa using c.pc) (c.loaded .main) live, ?_⟩
  rw [shape]
  refine ⟨?_, shape ▸ live, set.stack.trans reservedSp, ?_, ?_, ?_, ?_, set.memory⟩
  · rw [set.pc, reservedPC, c.pc, BitVec.add_assoc]; rfl
  · rw [set.resultAddress]; rfl
  · rw [set.scalarAddress]; rfl
  · rw [set.baseAddress]; rfl
  · rw [set.modulusAddress, reservedPC, c.pc, BitVec.add_assoc]; rfl

end Crypto.Secp256k1.PointMul.ARM64
