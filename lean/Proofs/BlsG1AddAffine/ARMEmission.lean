import Proofs.BlsG1AddAffine.ARMCopy
import Proofs.BlsG1AddAffine.ARMResources
import Proofs.BlsG1Double.Output

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG1AddAffine.ARM64

open Arm64 (State Reg Instr)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append addImm)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget copyPair)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)

structure CopyArguments (before after : State) (source destination width : Word) : Prop where
  source : pairSource after = source
  target : pairTarget after = destination
  memory : after.mem = before.mem
  pc : after.pc = before.pc + width
  stack : after.sp = before.sp
  live : after.status = before.status

private theorem affine_args (s : State) :
    CopyArguments s (runDecoded (copyArguments .x21 0) s) (s.readReg64 .x21) (s.readReg64 .x19) 8 := by
  constructor <;>
    simp (config := {decide := true}) [copyArguments, pairSource, pairTarget, runDecoded, addImm,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.writeReg, State.writeReg64,
      State.readReg, State.readReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc, addWithCarry64_add]

private theorem generic_args (s : State) :
    CopyArguments s (runDecoded (copyArguments .sp 480) s) (s.sp + 480) (s.readReg64 .x19) 8 := by
  constructor <;>
    simp (config := {decide := true}) [copyArguments, pairSource, pairTarget, runDecoded, addImm,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.writeReg, State.writeReg64,
      State.readReg, State.readReg64, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc, addWithCarry64_add]

structure CopyReady (s : State) (source output : Word) (pairs : Nat) : Prop where
  sourceValid : (copiedRegion source (2*pairs)).Valid
  outputValid : (copiedRegion output (2*pairs)).Valid
  separated : (copiedRegion output (2*pairs)).Disjoint (copiedRegion source (2*pairs))
  reads : ∀ i : Fin (2*pairs), s.mem.canRead (source + BitVec.ofNat 64 (8*i.val)) 8 = true
  writes : ∀ i : Fin (2*pairs), s.mem.canWrite (output + BitVec.ofNat 64 (8*i.val)) 8 = true

structure CopyDone (s out : State) (source output : Word) (pairs : Nat) (width : Word) : Prop where
  memory : out.mem = copyWords s.mem output source (2*pairs)
  outside : ∀ p, ¬(copiedRegion output (2*pairs)).Contains p → out.mem.cells p = s.mem.cells p
  pc : out.pc = s.pc + width
  stack : out.sp = s.sp
  live : out.status = s.status

theorem copy_effect {s initial : State} {source output width : Word} {pairs : Nat}
    (setup : CopyArguments s initial source output width) (ready : CopyReady s source output pairs) :
    CopyDone s (runDecoded (List.replicate pairs emitPair).flatten initial) source output pairs
      (width + BitVec.ofNat 64 (8*pairs)) := by
  have same : emitPair = copyPair := rfl
  rw [same]
  have facts := copy_prefix initial pairs
    (by rw [setup.target]; exact ready.outputValid)
    (by rw [setup.source]; exact ready.sourceValid)
    (.inr (by rw [setup.target, setup.source]; exact ready.separated))
    (fun i => by rw [setup.memory, setup.source]; exact ready.reads i)
    (fun i => by rw [setup.memory, setup.target]; exact ready.writes i)
    pairs (Nat.le_refl _)
  have memory := facts.memory
  rw [setup.memory, setup.source, setup.target] at memory
  refine ⟨memory, ?_, ?_, facts.stack.trans setup.stack, facts.live.trans setup.live⟩
  · intro p outside
    rw [memory]
    exact writeWords_outside _ _ _ _ p (caller_outside_delta _ ready.outputValid p outside)
  · rw [facts.pc, setup.pc, BitVec.add_assoc]

theorem affine_copy (s : State) (ready : CopyReady s (s.readReg64 .x21) (s.readReg64 .x19) 6) :
    CopyDone s (runDecoded (copyResult .x21 0 6) s) (s.readReg64 .x21) (s.readReg64 .x19) 6 56 := by
  rw [copyResult, run_append]
  exact copy_effect (affine_args s) ready

theorem generic_copy (s : State) (ready : CopyReady s (s.sp + 480) (s.readReg64 .x19) 9) :
    CopyDone s (runDecoded (copyResult .sp 480 9) s) (s.sp + 480) (s.readReg64 .x19) 9 80 := by
  rw [copyResult, run_append]
  exact copy_effect (generic_args s) ready

private theorem one_args (s : State) (base : Word) (site : Nat) (target : BitVec 12)
    (pc : s.pc = base + BitVec.ofNat 64 site) :
    CopyArguments s (runDecoded (oneArguments site target) s)
      (onePool base).base (s.readReg64 .x19 + target.zeroExtend 64) 12 := by
  have table : BitVec.ofNat 64 site + BitVec.ofInt 64 (arm64MontgomeryOneDelta - 56 - site) + 56#64 = 52976#64 := by
    rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← show BitVec.ofInt 64 56 = 56#64 by rfl,
      ← BitVec.ofInt_add]
    have arithmetic : (site : Int) + (arm64MontgomeryOneDelta - 56 - site) + 56 = 52976 := by
      unfold arm64MontgomeryOneDelta
      omega
    exact congrArg (BitVec.ofInt 64) arithmetic
  constructor <;>
    simp (config := {decide := true}) [oneArguments, onePool, pairSource, pairTarget, runDecoded, addImm,
      Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, State.writeReg,
      State.writeReg64, State.readReg, State.readReg64, State.advancePC, Arm64.RegFile.read,
      Arm64.RegFile.write, pc, BitVec.add_assoc, addWithCarry64_add]
  rw [← BitVec.add_assoc (BitVec.ofNat 64 site) _ (56#64), table]

theorem write_one (s : State) (base : Word) (site : Nat) (target : BitVec 12)
    (pc : s.pc = base + BitVec.ofNat 64 site)
    (ready : CopyReady s (onePool base).base (s.readReg64 .x19 + target.zeroExtend 64) 3) :
    CopyDone s (runDecoded (writeOne site target) s)
      (onePool base).base (s.readReg64 .x19 + target.zeroExtend 64) 3 36 := by
  rw [writeOne, run_append]
  exact copy_effect (one_args s base site target pc) ready

end Crypto.BlsG1AddAffine.ARM64
