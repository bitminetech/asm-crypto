import Proofs.SHA512Block.X86SeedFinal
import Proofs.SHA512Block.X86SeedDigestReference

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (returnCode restoredState restored_stack_and_link)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.Reference.SHA512Block (initial compress seedBlock hashSeed)

def finalZeroed (s : Cpu) := step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ (finalDigestStored s)

private def zeroStatus (s : Cpu) := step ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩ s

private theorem zeroStatus_memory (s : Cpu) (live : s.ms = none) : (zeroStatus s).mem = s.mem := by
  simp [zeroStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip]

private theorem finalRestore_memory (s : Cpu) (initial : s.ms = none) (live : (zeroStatus s).ms = none)
    (link : canonical ((zeroStatus s).mem.readSize .q ((zeroStatus s).regs.get .rsp + 8#64 + 48#64)) = true) :
    (run finalRestoreCode s).mem = s.mem := by
  let tail := zeroStatus s
  have restore : run (returnCode 8#64 4) tail = restoredState tail 8#64 4 :=
    caller_leave_execution tail 8#64 4 live link
  have done : run finalRestoreCode s = run (returnCode 8#64 4) tail := rfl
  exact (congrArg Cpu.mem (done.trans restore)).trans
    ((restored_stack_and_link tail 8#64 4).2.2.trans (zeroStatus_memory s initial))

theorem finalReturned_memory (s : Cpu) (emitLive : (finalDigestStored s).ms = none)
    (live : (finalZeroed s).ms = none)
    (link : canonical ((finalZeroed s).mem.readSize .q ((finalZeroed s).regs.get .rsp + 8#64 + 48#64)) = true) :
    (finalReturned s).mem = (finalDigestStored s).mem :=
  finalRestore_memory (finalDigestStored s) emitLive live link

structure SeedFinalData (s : Cpu) (seed : Vector UInt8 32) : Prop where
  block : initialBlock (blockPrepared (finalBlockEntry s)) = seedBlock seed
  hash : inputHash (blockPrepared (finalBlockEntry s)) = initial
  context : (finalCompressed s).regs.get .rbx = hashAddress (blockPrepared (finalBlockEntry s))
  destination : (finalCompressed s).regs.get .rbp = s.regs.get .rsi
  separate : ∀ i j : Fin 8, 64 ≤
    (digestAddress (finalCompressed s) i.val + BitVec.ofNat 64 j.val - (finalCompressed s).regs.get .rbp).toNat
  zeroedLive : (finalZeroed s).ms = none
  returnCanonical : canonical ((finalZeroed s).mem.readSize .q ((finalZeroed s).regs.get .rsp + 8#64 + 48#64)) = true

private theorem emitFromBlock (entry complete : Cpu) (seed : Vector UInt8 32)
    (result : OneBlockResult entry complete)
    (block : initialBlock (blockPrepared entry) = seedBlock seed)
    (iv : inputHash (blockPrepared entry) = initial)
    (context : complete.regs.get .rbx = hashAddress (blockPrepared entry))
    (separate : ∀ i j : Fin 8, 64 ≤ (digestAddress complete i.val + BitVec.ofNat 64 j.val - complete.regs.get .rbp).toNat)
    (i : Fin 64) : (run finalEmitCode complete).mem.read (complete.regs.get .rbp + BitVec.ofNat 64 i.val) =
      (hashSeed seed)[i.val].toBitVec := by
  have digest (j : Fin 8) : complete.mem.readSize .q (digestAddress complete j.val) =
      (compress (seedBlock seed) initial).words.get j := by
    have word := result.digest j
    rw [block, iv] at word
    rw [digestAddress, context]
    exact word
  exact finalEmit_reference complete result.live separate _ digest i

attribute [local irreducible] run blockPrepared blockReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem seedFinal_reference (base : Val) (authority : Authority) (s : Cpu) (seed : Vector UInt8 32)
    (place : SeedFinalPlacement base authority s) (data : SeedFinalData s seed) (i : Fin 64) :
    (finalReturned s).mem.read (s.regs.get .rsi + BitVec.ofNat 64 i.val) = (hashSeed seed)[i.val].toBitVec := by
  let completed := finalCompressed s
  have result := oneBlock_result (finalBlockEntry s) place.data
  have saved := emitFromBlock (finalBlockEntry s) completed seed result data.block data.hash data.context data.separate i
  have stored := finalEmit_effect completed result.live data.separate
  rw [finalReturned_memory s stored.live data.zeroedLive data.returnCanonical, ← data.destination]
  exact saved

end Crypto.SHA512Block.X86_64
