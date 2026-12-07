import Proofs.SHA512Blocks.ARM64SeedResult
import Proofs.SHA512Blocks.ARM64FinalFrame
import Proofs.SHA512Block.ARM64SeedDigestReference

namespace Crypto.SHA512Blocks.ARM64.Caller

open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (nativeSaved decoded_register_frame)
open Crypto.Reference.SHA512Block (Word compress seedBlock)
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.SHA512Block.ARM64

private theorem entry_keepsPointers (s : Arm64.State) (r : BitVec 5)
    (one : r = 19#5 ∨ r = 20#5) :
    (shortEntry s).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  rcases one with rfl | rfl <;>
    simp (config := {decide := true}) [shortEntry, shortCall, shortArgs, seedCallCode, shortBranch,
      staticCount, runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.shiftVal,
      Arm64.shift64, Arm64.evalLogical, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.readReg64, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write]

set_option maxRecDepth 8192 in
theorem digestStart_pointers {base : Word} (s : Arm64.State) (pc : s.pc = base + 152#64)
    (call : Subcall (shortEntry s) 1#64) :
    (digestStart s).readReg64 .x19 = hashAddress (shortEntry s) ∧
      (digestStart s).readReg64 .x20 = s.readReg64 .x20 := by
  let back := shortReturned s
  have reg := decoded_register_frame nativeSaved digestReset back (by decide +kernel)
  have keep (r : BitVec 5) (good : nativeSaved r.toNat = true) (chosen : r = 19#5 ∨ r = 20#5) :
      (digestStart s).readReg64 (.gpr r) = s.readReg64 (.gpr r) :=
    (reg.regs r good).trans ((call.result.registers.regs r good).trans (entry_keepsPointers _ _ chosen))
  exact ⟨(keep 19#5 (by decide) (by decide)).trans (shortEntry_effect s pc).context.symm,
    keep 20#5 (by decide) (by decide)⟩

private theorem digestReset_memory (s : Arm64.State) : (runDecoded digestReset s).mem = s.mem := rfl

set_option maxRecDepth 8192 in
theorem fixedSeedDigest_reference {base : Word} (s : Arm64.State) (seed : Vector UInt8 32)
    (pad : SeedPadPlacement s)
    (pc : (finalPadLength s).pc = base + 152#64)
    (copied : ∀ i : Fin 32, s.mem.read8 (s.readReg64 .x21 + BitVec.ofNat 64 i.val) = seed[i.val].toBitVec)
    (compressor : Subcall (shortEntry (finalPadLength s)) 1#64)
    (output : DigestOutputGrant (digestStart (finalPadLength s))) (i : Fin 64) :
    let padded := finalPadLength s
    let hash := compress (seedBlock seed) (inputHash (shortEntry padded))
    (emitDigest (digestStart padded) 8).mem.read8 (s.readReg64 .x20 + BitVec.ofNat 64 i.val) =
      hash.bytes[i.val].toBitVec := by
  let padded := finalPadLength s
  have ptr := digestStart_pointers padded pc compressor
  have outPtr := ptr.2.trans (finalPadLength_pointers s pad).2.1
  have reference := shortEntry_result s seed pad pc copied compressor
  have mem : (digestStart padded).mem = (shortReturned padded).mem := digestReset_memory _
  have result := emitDigest_reference (digestStart padded) output _ (fun j => by
    rw [mem, ptr.1, wordOffset]
    exact reference j) i
  exact (congrArg (fun target => (emitDigest (digestStart padded) 8).mem.read8
    (target + BitVec.ofNat 64 i.val)) outPtr).symm.trans result

end Crypto.SHA512Blocks.ARM64.Caller
