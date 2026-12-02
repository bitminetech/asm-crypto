import Proofs.AES128CTR.ARM64CounterBatch
import Proofs.AES128CTR.ARM64EncryptExecution

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Keccak256.ARM64 (decodeChunk)

def batchEncryptCall : List Arm64.Instr :=
  [.logicalShift .W64 .ORR .x0 .xzr .x19 .LSL 0,
    .addSubImm .W64 .ADD .x1 .sp 0#12 false, .bl 0x7c#64]

theorem batch_encrypt_bound :
    ((ctrXorInstructions.drop (0x7c / 4)).take 3).mapM decodeChunk = some batchEncryptCall := by
  decide +kernel

def batchEncryptEntry (s : Arm64.State) : Arm64.State := runDecoded batchEncryptCall (runBatch s 4)

theorem batch_encrypt_call_effect (s : Arm64.State) :
    let out := runDecoded batchEncryptCall s
    encrypt4Input out = s.sp ∧ out.readReg64 .x0 = s.readReg64 .x19 ∧
      out.readReg64 .lr = s.pc + 12#64 ∧ out.pc = s.pc + 0x84#64 ∧
      out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status := by
  simp (config := {decide := true}) [batchEncryptCall, runDecoded, encrypt4Input, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub,
    Crypto.ARM64.Imported.addWithCarry64_add, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

theorem batch_encrypt_call_registers (s : Arm64.State) :
    let out := runDecoded batchEncryptCall s
    out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x23 = s.readReg64 .x23 ∧ counterRegisters out = counterRegisters s := by
  simp (config := {decide := true}) [batchEncryptCall, runDecoded, counterRegisters, Arm64.execInstWithSvc,
    Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.execAddSubImm, Arm64.evalAddSub,
    Crypto.ARM64.Imported.addWithCarry64_add, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.RegFile.read, Arm64.RegFile.write]

theorem batch_encrypt_entry_effect (s : Arm64.State) (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let call := batchEncryptEntry s
    encrypt4Input call = s.sp ∧ call.readReg64 .x0 = s.readReg64 .x19 ∧
      call.readReg64 .lr = s.pc + 64#64 ∧ call.pc = s.pc + 184#64 ∧
      planeFrom call (encrypt4Input call) = batchWords (counterRegisters s) (ctrMode s) ∧
      call.sp = s.sp ∧ call.status = s.status := by
  obtain ⟨value, _, sp, status, pc, regs⟩ := batch_words_effect s zero writes
  obtain ⟨input, key, link, target, mem, callSP, live⟩ := batch_encrypt_call_effect (runBatch s 4)
  refine ⟨input.trans sp, key.trans (regs.regs 19 (by decide)), ?_, ?_, ?_, callSP.trans sp, live.trans status⟩
  · change (runDecoded batchEncryptCall (runBatch s 4)).readReg64 .lr = _
    rw [link, pc]
    simp [BitVec.add_assoc]
  · change (runDecoded batchEncryptCall (runBatch s 4)).pc = _
    rw [target, pc]
    simp [BitVec.add_assoc]
  · change planeFrom (runDecoded batchEncryptCall (runBatch s 4))
      (encrypt4Input (runDecoded batchEncryptCall (runBatch s 4))) = _
    rw [input, sp]
    funext i
    change (runDecoded batchEncryptCall (runBatch s 4)).mem.read64 (planeAddress s.sp i) = _
    rw [mem]
    exact congrFun value i

attribute [local irreducible] batchEncryptEntry executeEncrypt4

theorem ctr_batch_block_ref (s : Arm64.State) (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (entry : EncryptFrameAccess (batchEncryptEntry s))
    (calls : EncryptBodyAccess (encrypt4BodyEntry (batchEncryptEntry s)))
    (schedule : Crypto.Reference.AES128Schedule) (block : Fin 4)
    (represented : ∀ r : Fin 11, blockInPlanes (encrypt4Schedule (batchEncryptEntry s) r) block =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule r.val (by omega)) :
    let out := executeEncrypt4 (batchEncryptEntry s)
    blockInWords (planeFrom out s.sp) block =
      EthLib.Cryptography.Aes.cipher 10 schedule
        (Nat.repeat (EthLib.Cryptography.Aes.inc (ctrMode s).width) block.val (counterRegisters s).block) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 64#64 := by
  obtain ⟨input, _, link, _, value, sp, status⟩ := batch_encrypt_entry_effect s zero writes
  obtain ⟨_, savedSP, live, returned, _, _⟩ := encrypt4_execution_effect (batchEncryptEntry s) entry calls
  refine ⟨?_, savedSP.trans sp, live.trans status, returned.trans link⟩
  rw [← input, encrypt4_block_ref _ entry calls schedule block represented, value, batchWords_block]

def executeCtrBatch (s : Arm64.State) : Arm64.State := executeEncrypt4 (batchEncryptEntry s)

theorem ctr_batch_registers (s : Arm64.State) (zero : batchIndex s = 0#64)
    (writes : ∀ i : Fin 8, s.mem.canWrite (s.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (entry : EncryptFrameAccess (batchEncryptEntry s))
    (calls : EncryptBodyAccess (encrypt4BodyEntry (batchEncryptEntry s))) :
    let out := executeCtrBatch s
    out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
      out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22 ∧
      out.readReg64 .x23 = s.readReg64 .x23 ∧
      counterRegisters out = Nat.repeat (fun c => CounterWords.advance c (ctrMode s)) 4 (counterRegisters s) := by
  obtain ⟨_, advanced, _, _, _, afterBatch⟩ := batch_words_effect s zero writes
  have caller : let out := batchEncryptEntry s
      out.readReg64 .x19 = (runBatch s 4).readReg64 .x19 ∧ out.readReg64 .x20 = (runBatch s 4).readReg64 .x20 ∧
        out.readReg64 .x21 = (runBatch s 4).readReg64 .x21 ∧ out.readReg64 .x22 = (runBatch s 4).readReg64 .x22 ∧
        out.readReg64 .x23 = (runBatch s 4).readReg64 .x23 ∧
        counterRegisters out = counterRegisters (runBatch s 4) := by
    simpa only [batchEncryptEntry] using batch_encrypt_call_registers (runBatch s 4)
  obtain ⟨key, src, dst, left, mode, counter⟩ := caller
  obtain ⟨_, _, _, _, saved, _⟩ := encrypt4_execution_effect (batchEncryptEntry s) entry calls
  refine ⟨(saved 2).trans (key.trans (afterBatch.regs 19 (by decide))),
    (saved 3).trans (src.trans (afterBatch.regs 20 (by decide))),
    (saved 4).trans (dst.trans (afterBatch.regs 21 (by decide))),
    (saved 5).trans (left.trans (afterBatch.regs 22 (by decide))),
    (saved 6).trans (mode.trans (afterBatch.regs 23 (by decide))), ?_⟩
  have high : (executeCtrBatch s).readReg64 .x24 = (batchEncryptEntry s).readReg64 .x24 := saved 7
  have low : (executeCtrBatch s).readReg64 .x25 = (batchEncryptEntry s).readReg64 .x25 := saved 8
  have restored : counterRegisters (executeCtrBatch s) = counterRegisters (batchEncryptEntry s) := by
    simp only [counterRegisters, high, low]
  exact restored.trans (counter.trans advanced)

end Crypto.AES128CTR.ARM64
