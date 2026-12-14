import Proofs.AES128CTR.ARM64EncryptBody
import Proofs.HMACSHA256.ARM64Frame

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (saveCode restoreCode enter_code enteredState restoreState return_code frameMem savedRegister
  restored_register read64_eq_of_cells writeWords_word writeWords_outside writeWords_canRead)

def encrypt4Frame (s : Arm64.State) : BitVec 64 := s.sp - 96#64
def encrypt4Input (s : Arm64.State) : BitVec 64 := s.readReg64 .x1
def encrypt4Schedule (s : Arm64.State) : Fin 11 → Planes 64 :=
  fun round => planeFrom s (s.readReg64 .x0 + BitVec.ofNat 64 (64 * round.val))

structure EncryptFrameAccess (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  frameAligned : encrypt4Frame s &&& 15#64 = 0#64
  savedRead : ∀ i : Fin 12, s.mem.canRead (encrypt4Frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  savedWrite : ∀ i : Fin 12, s.mem.canWrite (encrypt4Frame s + BitVec.ofNat 64 (8 * i.val)) 8 = true
  inputOutside : ∀ i j : Fin 8,
    96 ≤ ((planeAddress (encrypt4Input s) i + BitVec.ofNat 64 j.val) - encrypt4Frame s).toNat
  keyOutside : ∀ (round : Fin 11) (i j : Fin 8),
    96 ≤ ((planeAddress (s.readReg64 .x0 + BitVec.ofNat 64 (64 * round.val)) i +
      BitVec.ofNat 64 j.val) - encrypt4Frame s).toNat
  savedOutsideInput : ∀ (i : Fin 12) (j : Fin 8),
    64 ≤ ((encrypt4Frame s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - encrypt4Input s).toNat

def encrypt4BodyEntry (s : Arm64.State) : Arm64.State := runDecoded encryptSetup (runDecoded (saveCode 96#64) s)

set_option maxRecDepth 4096 in
theorem encrypt4_entry_effect (s : Arm64.State) (access : EncryptFrameAccess s) :
    let out := encrypt4BodyEntry s
    out.mem = frameMem s 96#64 ∧ out.sp = encrypt4Frame s ∧ out.status = s.status ∧
      scheduleRegister out = s.readReg64 .x0 ∧ blocksRegister out = encrypt4Input s ∧ out.pc = s.pc + 36#64 := by
  have entry := enter_code s 96#64 access.aligned access.frameAligned access.savedWrite
  unfold encrypt4BodyEntry
  rw [entry]
  obtain ⟨schedule, blocks, mem, sp, status, pc⟩ := encrypt_prepare (enteredState s 96#64)
  refine ⟨mem, sp, status, schedule, blocks, ?_⟩
  rw [pc]
  change s.pc + 28#64 + 8#64 = _
  simp [BitVec.add_assoc]

private theorem cancel_base (base a b : BitVec 64) : (base + a) - (base + b) = a - b := by
  rw [← BitVec.sub_sub, BitVec.add_comm base a, BitVec.add_sub_cancel]

private theorem saved_byte_distance (sp : BitVec 64) (i : Fin 12) (j : Fin 8) (size offset : Nat)
    (sizeBound : size ≤ 288) (offsetBound : offset ≤ size) :
    ((sp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) -
      (sp - BitVec.ofNat 64 size + BitVec.ofNat 64 offset)).toNat = (8 * i.val + j.val + size) - offset := by
  simp only [BitVec.sub_eq_add_neg sp, BitVec.add_assoc sp, cancel_base]
  rw [← BitVec.sub_sub, BitVec.sub_eq_add_neg _ (-BitVec.ofNat 64 size), BitVec.neg_neg, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  have start : 8 * i.val + j.val + size < 2 ^ 64 := by
    have := i.isLt
    have := j.isLt
    omega
  have off : offset < 2 ^ 64 := by omega
  have below : BitVec.ofNat 64 offset ≤ BitVec.ofNat 64 (8 * i.val + j.val + size) := by
    rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt start, Nat.mod_eq_of_lt off]
    omega
  rw [BitVec.toNat_sub_of_le below, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt start, Nat.mod_eq_of_lt off]

private theorem saved_above_scratch (sp : BitVec 64) (i : Fin 12) (j : Fin 8) :
    let byte := sp + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
    outsideSboxScratch (sp - 288#64) byte ∧ 32 ≤ (byte - sboxSavedBase (sp - 288#64)).toNat ∧
      64 ≤ (byte - (sp - 64#64)).toNat := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    unfold sboxSlot
    have limit := k.isLt
    rw [saved_byte_distance sp i j 288 (64 * k.val) (by decide) (by omega)]
    omega
  · unfold sboxSavedBase
    rw [saved_byte_distance sp i j 288 256 (by decide) (by decide)]
    omega
  · have bounded := saved_byte_distance sp i j 64 0 (by decide) (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero] at bounded
    rw [bounded]
    omega

def executeEncrypt4 (s : Arm64.State) : Arm64.State :=
  runDecoded (restoreCode 96#64) (executeEncryptBody (encrypt4BodyEntry s))

private theorem encrypt_body_status (s : Arm64.State) : (executeEncryptBody s).readReg64 .x0 = 0#64 :=
  bitslice_output_status_zero (bitsliceBody (runDecoded bitsliceInputCode
    (encryptBitsliceEntry (encryptRounds (prepareEncryptRounds s) 10) 1#16 0x24#64)))

attribute [local irreducible] encrypt4BodyEntry executeEncryptBody

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2800000 in
private theorem complete_encrypt4_frame (s prepared body : Arm64.State) (entry : EncryptFrameAccess s)
    (mem : prepared.mem = frameMem s 96#64) (stack : prepared.sp = encrypt4Frame s)
    (status : prepared.status = s.status) (schedule : scheduleRegister prepared = s.readReg64 .x0)
    (blocks : blocksRegister prepared = encrypt4Input s)
    (value : planeFrom body (blocksRegister prepared) =
      encryptWords (readSchedule prepared) (planeFrom prepared (blocksRegister prepared)))
    (zero : body.readReg64 .x0 = 0#64) (bodySP : body.sp = prepared.sp) (live : body.status = prepared.status)
    (frame : EncryptRoundMemory prepared body) :
    let out := runDecoded (restoreCode 96#64) body
    out.readReg64 .x0 = 0#64 ∧ planeFrom out (encrypt4Input s) = encryptWords (encrypt4Schedule s) (planeFrom s (encrypt4Input s)) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.readReg64 .lr ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, OutsideRoundFootprint prepared p → 96 ≤ (p - encrypt4Frame s).toNat →
        out.mem.cells p = s.mem.cells p) := by
  have returnSP : body.sp = encrypt4Frame s := bodySP.trans stack
  have ready : body.spAligned = true := by
    change ((body.sp &&& 15#64) == 0#64) = true
    rw [returnSP, entry.frameAligned]
    decide +kernel
  have allowed (i : Fin 12) : body.mem.canRead (body.sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [returnSP]
    apply frame.readable
    rw [mem]
    exact writeWords_canRead _ _ _ _ _ _ (entry.savedRead i)
  have saved (i : Fin 12) : body.mem.read64 (body.sp + BitVec.ofNat 64 (8 * i.val)) =
      s.readReg64 (savedRegister i.val) := by
    rw [returnSP]
    have kept : body.mem.read64 (encrypt4Frame s + BitVec.ofNat 64 (8 * i.val)) =
        prepared.mem.read64 (encrypt4Frame s + BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      apply frame.cells
      obtain ⟨below, saved, mix⟩ := saved_above_scratch (encrypt4Frame s) i j
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [blocks]
        exact entry.savedOutsideInput i j
      · rwa [sboxStack, stack]
      · rwa [sboxStack, stack]
      · rwa [mixStack, stack]
    rw [kept, mem]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  change let out := runDecoded (restoreCode 96#64) body; _
  dsimp only
  rw [return_code body 96#64 ready allowed]
  refine ⟨?_, ?_, ?_, live.trans status, saved 1, ?_, ?_⟩
  · refine Eq.trans ?_ zero
    simp (config := {decide := true}) [restoreState, Crypto.HMACSHA256.ARM64.restoreRegs,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x0]
  · change planeFrom body (encrypt4Input s) = _
    have originalInput : planeFrom prepared (blocksRegister prepared) = planeFrom s (encrypt4Input s) := by
      funext i
      change prepared.mem.read64 (planeAddress (blocksRegister prepared) i) = s.mem.read64 (planeAddress (encrypt4Input s) i)
      rw [blocks, mem]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ (entry.inputOutside i j)
    have originalKeys : readSchedule prepared = encrypt4Schedule s := by
      funext r i
      change prepared.mem.read64 (planeAddress (scheduleAt prepared r) i) = _
      rw [scheduleAt, schedule, mem]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ (entry.keyOutside r i j)
    rw [congrArg (planeFrom body) blocks.symm, value, originalInput, originalKeys]
  · change body.sp + 96#64 = _
    rw [returnSP, encrypt4Frame]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  · intro i
    exact (restored_register body 96#64 i).trans (saved i)
  · intro p footprint outside
    change body.mem.cells p = s.mem.cells p
    rw [frame.cells p footprint, mem]
    exact writeWords_outside _ _ _ _ _ outside

set_option maxRecDepth 8192 in
theorem encrypt4_execution_effect_with_status (s : Arm64.State) (entry : EncryptFrameAccess s)
    (calls : EncryptBodyAccess (encrypt4BodyEntry s)) :
    let out := executeEncrypt4 s
    out.readReg64 .x0 = 0#64 ∧ planeFrom out (encrypt4Input s) = encryptWords (encrypt4Schedule s) (planeFrom s (encrypt4Input s)) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.readReg64 .lr ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, OutsideRoundFootprint (encrypt4BodyEntry s) p → 96 ≤ (p - encrypt4Frame s).toNat →
        out.mem.cells p = s.mem.cells p) := by
  let prepared := encrypt4BodyEntry s
  obtain ⟨mem, stack, status, schedule, blocks, _⟩ := encrypt4_entry_effect s entry
  obtain ⟨value, _, _, bodySP, live, _, frame⟩ := encrypt_body_effect prepared calls
  exact complete_encrypt4_frame s prepared (executeEncryptBody prepared) entry
    mem stack status schedule blocks value (encrypt_body_status prepared) bodySP live frame

theorem encrypt4_execution_effect (s : Arm64.State) (entry : EncryptFrameAccess s)
    (calls : EncryptBodyAccess (encrypt4BodyEntry s)) :
    let out := executeEncrypt4 s
    planeFrom out (encrypt4Input s) = encryptWords (encrypt4Schedule s) (planeFrom s (encrypt4Input s)) ∧
      out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.readReg64 .lr ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) ∧
      (∀ p, OutsideRoundFootprint (encrypt4BodyEntry s) p → 96 ≤ (p - encrypt4Frame s).toNat →
        out.mem.cells p = s.mem.cells p) := by
  exact (encrypt4_execution_effect_with_status s entry calls).2

theorem encrypt4_cells (s : Arm64.State) (entry : EncryptFrameAccess s)
    (calls : EncryptBodyAccess (encrypt4BodyEntry s)) {p : BitVec 64}
    (outside : OutsideRoundFootprint (encrypt4BodyEntry s) p)
    (saved : 96 ≤ (p - encrypt4Frame s).toNat) :
    (executeEncrypt4 s).mem.cells p = s.mem.cells p :=
  (encrypt4_execution_effect s entry calls).2.2.2.2.2 p outside saved

theorem encrypt4_block_ref (s : Arm64.State) (entry : EncryptFrameAccess s)
    (calls : EncryptBodyAccess (encrypt4BodyEntry s)) (schedule : Crypto.Reference.AES128Schedule) (block : Fin 4)
    (represented : ∀ r : Fin 11, blockInPlanes (encrypt4Schedule s r) block =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) schedule r.val (by omega)) :
    blockInWords (planeFrom (executeEncrypt4 s) (encrypt4Input s)) block =
      EthLib.Cryptography.Aes.cipher 10 schedule (blockInWords (planeFrom s (encrypt4Input s)) block) := by
  rw [(encrypt4_execution_effect s entry calls).1]
  exact encryptWords_block _ schedule _ block represented

end Crypto.AES128CTR.ARM64
