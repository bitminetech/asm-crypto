import Proofs.AES128CTR.ARM64CTRPayload
import Proofs.AES128CTR.ARM64CallReturn
import Proofs.ARM64.ImportedMemoryLocality

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded canRead_cells_eq read8_of_cell)
open Crypto.ChaCha20 (atByte atByte_add atByte_delta)
open Crypto.HMACSHA256.ARM64 (frameMem read64_eq_of_cells savedRegister
  writeWords_canRead writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.Reference (AES128Schedule aes128CtrXor)

def xorModeArgument (s : Arm64.State) : Crypto.Reference.CTRIncrement :=
  if s.readReg64 .x5 = 0#64 then .full else .low32

def entryBatches (s : Arm64.State) : Arm64.State :=
  runCtrBatches (ctrXorEntry s) (ctrBatches (ctrXorEntry s))

def ctrXorExit (s : Arm64.State) : Arm64.State := runDecoded [ctrExhausted] (entryBatches s)

def executeCtrXor (s : Arm64.State) : Arm64.State := runDecoded (callerLeave ctrXorLocals) (ctrXorExit s)

structure CtrXorCallAccess (s : Arm64.State) : Prop where
  entry : CtrXorEntryAccess s
  iteration : ∀ i < ctrBatches (ctrXorEntry s), CtrIterationAccess (runCtrBatches (ctrXorEntry s) i)
  keySeparation : CtrKeySeparation (ctrXorEntry s)
  payload : CtrPayloadSeparation (ctrXorEntry s)
  savedRead : ∀ i : Fin 12, s.mem.canRead (savedFrame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  sourceOutsideSaved : ∀ i < (s.readReg64 .x4).toNat, 96 ≤ (atByte (s.readReg64 .x2) i - savedFrame s).toNat
  savedOutsideOutput : ∀ (i : Fin 12) (j : Fin 8), (s.readReg64 .x4).toNat ≤
    (atByte (atByte (savedFrame s) (8 * i.val)) j.val - s.readReg64 .x3).toNat

structure CtrXorAccess (s : Arm64.State) (schedule : AES128Schedule) : Prop extends CtrXorCallAccess s where
  keys : ∀ (r : Fin 11) (b : Fin 4), blockInPlanes (planeFrom (ctrXorEntry s) (ctrKeySlot (ctrXorEntry s) r)) b =
    EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule r.val (by omega)

theorem CtrXorAccess.batches {s : Arm64.State} {schedule : AES128Schedule} (access : CtrXorAccess s schedule) :
    CtrBatchesAccess (ctrXorEntry s) schedule (ctrBatches (ctrXorEntry s)) :=
  ctr_batched_keys _ _ _ access.iteration access.keys access.keySeparation

theorem stack_distance (sp : BitVec 64) (n d : Nat) (fits : d + n < 2 ^ 64) :
    (atByte sp n - (sp - BitVec.ofNat 64 d)).toNat = d + n := by
  have moved : atByte sp n = atByte (sp - BitVec.ofNat 64 d) (d + n) := by
    rw [← atByte_add]
    exact congrArg (fun base => atByte base n) (BitVec.sub_add_cancel sp (BitVec.ofNat 64 d)).symm
  rw [moved, atByte_delta _ _ fits]

private theorem saved_outside_batch (s : Arm64.State) (n : Nat) (above : 64 ≤ n) (bound : n < 160) :
    OutsideCtrBatch s (atByte s.sp n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rwa [atByte_delta _ _ (by omega)]
  · rw [show 96#64 = BitVec.ofNat 64 96 from rfl, stack_distance _ _ _ (by omega)]
    omega
  · intro slot
    have valid := slot.isLt
    have base : sboxSlot (s.sp - 96#64 - 288#64) slot = s.sp - BitVec.ofNat 64 (384 - 64 * slot.val) := by
      unfold sboxSlot
      rw [BitVec.sub_sub, show 96#64 + 288#64 = 384#64 from rfl]
      have distance : BitVec.ofNat 64 (384 - 64 * slot.val) + BitVec.ofNat 64 (64 * slot.val) = 384#64 := by
        rw [← BitVec.ofNat_add, show 384 - 64 * slot.val + 64 * slot.val = 384 by omega]
      rw [← distance, ← BitVec.sub_sub, BitVec.sub_add_cancel]
    rw [base, stack_distance _ _ _ (by omega)]
    omega
  · rw [show sboxSavedBase (s.sp - 96#64 - 288#64) = s.sp - BitVec.ofNat 64 128 by
      simp [sboxSavedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]]
    rw [stack_distance _ _ _ (by omega)]
    omega
  · rw [BitVec.sub_sub, show 96#64 + 64#64 = BitVec.ofNat 64 160 from rfl, stack_distance _ _ _ (by omega)]
    omega

theorem saved_byte_outside_ctr_batch (s before : Arm64.State) (stack : s.sp + 64#64 = savedFrame before)
    (i : Fin 12) (j : Fin 8) :
    OutsideCtrBatch s (atByte (atByte (savedFrame before) (8 * i.val)) j.val) := by
  have within := i.isLt
  have byte := j.isLt
  rw [← stack, show s.sp + 64#64 = atByte s.sp 64 from rfl, atByte_add, atByte_add]
  exact saved_outside_batch _ _ (by omega) (by omega)

theorem ctr_exit_memory (s : Arm64.State) : (ctrXorExit s).mem = (entryBatches s).mem := by
  unfold ctrXorExit
  rw [exhausted_effect]
  rfl

theorem ctr_completed_length (s : Arm64.State) : completed s (ctrBatches s) = remaining s := by
  unfold completed ctrBatches
  exact Nat.min_eq_left (by omega)

attribute [local irreducible] ctrXorEntry entryBatches ctrXorExit runCtrBatches

theorem ctr_xor_call_registers (s : Arm64.State) (access : CtrXorCallAccess s) :
    let out := executeCtrXor s
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = (entryBatches s).mem ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) := by
  let start := ctrXorEntry s
  let cursor := entryBatches s
  let exit := ctrXorExit s
  obtain ⟨_, _, _, target, count, _, memory, stack, live, _⟩ := ctr_xor_entry_effect s access.entry
  obtain ⟨_, _, exitSP, status⟩ := ctr_loop_exhausted start access.iteration
  have exitStack : exit.sp = savedFrame s - 64#64 := by
    simpa only [exit, ctrXorExit, entryBatches, start] using exitSP.trans stack
  have exitLive : exit.status = s.status := by
    simpa only [exit, ctrXorExit, entryBatches, start] using status.trans live
  have mem : exit.mem = cursor.mem := ctr_exit_memory s
  have frame := ctr_batches_frame start (ctrBatches start) access.iteration
  have saved (i : Fin 12) (j : Fin 8) : exit.mem.cells (atByte (atByte (savedFrame s) (8 * i.val)) j.val) =
      (frameMem s 96#64).cells (atByte (atByte (savedFrame s) (8 * i.val)) j.val) := by
    rw [mem, ← memory]
    unfold cursor entryBatches
    apply frame
    · exact saved_byte_outside_ctr_batch start s (by rw [stack, BitVec.sub_add_cancel]) i j
    · rw [ctr_completed_length, remaining, count, target]
      exact access.savedOutsideOutput i j
  have readable (i : Fin 12) : exit.mem.canRead (atByte (savedFrame s) (8 * i.val)) 8 = true := by
    rw [canRead_cells_eq exit.mem (frameMem s 96#64) _ _ (fun j hj => saved i ⟨j, hj⟩)]
    exact writeWords_canRead _ _ _ _ _ _ (access.savedRead i)
  have values (i : Fin 12) : exit.mem.read64 (atByte (savedFrame s) (8 * i.val)) = s.readReg64 (savedRegister i.val) := by
    rw [read64_eq_of_cells _ (saved i)]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have result := caller_restores s exit ctrXorLocals access.entry.frameAligned readable values exitStack exitLive
  exact ⟨result.1, result.2.1, result.2.2.1, result.2.2.2.1.trans mem, result.2.2.2.2⟩

theorem ctr_xor_registers (s : Arm64.State) (schedule : AES128Schedule) (access : CtrXorAccess s schedule) :
    let out := executeCtrXor s
    out.pc = s.readReg64 .lr ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.mem = (entryBatches s).mem ∧
    (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :=
  ctr_xor_call_registers s access.toCtrXorCallAccess

theorem ctr_xor_payload_ref (s : Arm64.State) (schedule : AES128Schedule) (input : ByteArray)
    (access : CtrXorAccess s schedule) (length : input.size = (s.readReg64 .x4).toNat)
    (encoded : ∀ (i : Nat) (inside : i < input.size), s.mem.read8 (atByte (s.readReg64 .x2) i) = input[i].toBitVec)
    (i : Nat) (inside : i < input.size) :
    (executeCtrXor s).mem.read8 (atByte (s.readReg64 .x3) i) =
      ((aes128CtrXor schedule (readCounter s.mem (s.readReg64 .x1)).block input (xorModeArgument s))[i]'(
        by rwa [Crypto.Reference.aes128CtrXor_size])).toBitVec := by
  let start := ctrXorEntry s
  obtain ⟨counter, _, source, target, count, mode, memory, _, _, _⟩ := ctr_xor_entry_effect s access.entry
  have size : input.size = remaining start := by unfold remaining; rw [count]; exact length
  have bytes (j : Nat) (valid : j < input.size) : start.mem.read8 (atByte (start.readReg64 .x20) j) = input[j].toBitVec := by
    rw [source, memory, ← encoded j valid]
    exact read8_of_cell _ (writeWords_outside _ _ _ _ _ (access.sourceOutsideSaved j (by rwa [← length])))
  have payload := ctr_loop_payload_ref start schedule input size bytes access.batches access.payload i inside
  rw [target, counter, ctrMode, mode] at payload
  rw [(ctr_xor_registers s schedule access).2.2.2.1]
  simpa only [entryBatches, xorModeArgument, start] using payload

theorem ctr_xor_cells (s : Arm64.State) (schedule : AES128Schedule) (access : CtrXorAccess s schedule)
    (p : BitVec 64) (save : 96 ≤ (p - savedFrame s).toNat) (outside : OutsideCtrBatch (ctrXorEntry s) p)
    (target : (s.readReg64 .x4).toNat ≤ (p - s.readReg64 .x3).toNat) :
    (executeCtrXor s).mem.cells p = s.mem.cells p := by
  let start := ctrXorEntry s
  obtain ⟨_, _, _, dest, count, _, memory, _, _, _⟩ := ctr_xor_entry_effect s access.entry
  have away : completed start (ctrBatches start) ≤ (p - start.readReg64 .x21).toNat := by
    rw [ctr_completed_length, remaining, count, dest]
    exact target
  have frame := ctr_batches_frame start (ctrBatches start) access.iteration p outside away
  rw [(ctr_xor_registers s schedule access).2.2.2.1]
  have before : start.mem.cells p = s.mem.cells p := by
    rw [memory]
    exact writeWords_outside _ _ _ _ _ save
  unfold entryBatches
  exact frame.trans before

end Crypto.AES128CTR.ARM64
