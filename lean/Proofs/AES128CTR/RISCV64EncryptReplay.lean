import Proofs.AES128CTR.RISCV64EncryptLeaf
import Proofs.AES128CTR.RISCV64EncryptRoundReplay
import Proofs.AES128CTR.RISCV64BitsliceReplay
import Proofs.AES128CTR.RISCV64CallerData

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access Reg)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution savedBase savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot)

private def roundBudget : Nat := 619 + 242 * sboxOperations.length

def encrypt4Budget : Nat := 113 + 2 * bitsliceInstructions.length + 10 * roundBudget

set_option maxRecDepth 8192 in
theorem encrypt_leaf_fragments_checked :
    checkFragment .encrypt 0 ((callerEnter 0).map Op.core) = true ∧
    checkFragment .encrypt 0x1c (encryptForwardArguments ++ [encryptForwardCall]) = true ∧
    checkFragment .encrypt 0x2e [mixKeyReset] = true ∧
    checkFragment .encrypt 0x52 [encryptRoundStart] = true ∧
    checkFragment .encrypt 0x82 (encryptInverseArguments ++ [encryptInverseCall]) = true ∧
    checkFragment .encrypt 0x90 ((callerLeave 0).map Op.core) = true := by
  decide +kernel

private theorem forward_code (s : CPU) :
    runDecoded (encryptForwardArguments ++ [encryptForwardCall]) s = encryptForwardEntry s := by
  rw [run_append]
  rfl

private theorem inverse_code (s : CPU) :
    runDecoded (encryptInverseArguments ++ [encryptInverseCall]) s = encryptInverseEntry s := by
  rw [run_append]
  rfl

private theorem reset_code (s : CPU) : runDecoded [mixKeyReset] s = mixKeyReset.step s := rfl
private theorem rounds_code (s : CPU) : runDecoded [encryptRoundStart] s = encryptRoundStart.step s := rfl

structure Encrypt4Permissions (base : BitVec 64) (s : CPU) : Prop where
  savedRead : ∀ slot ∈ frameSlots, (Access.read (savedBase s + savedOffset 0 slot) .double).permitted s.mem = true
  savedWrite : ∀ slot ∈ frameSlots, (Access.write (savedBase s + savedOffset 0 slot) .double).permitted s.mem = true
  stackRead : ∀ i : Fin 40, (Access.read (savedBase s - 320#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  stackWrite : ∀ i : Fin 40, (Access.write (savedBase s - 320#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true
  dataRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (encrypt4Buffer s) i) .double).permitted s.mem = true
  dataWrite : ∀ i : Fin 8, (Access.write (mixLaneAddress (encrypt4Buffer s) i) .double).permitted s.mem = true
  keyRead : ∀ (r : Fin 11) (i : Fin 8),
    (Access.read (mixLaneAddress (s.reg 10#5 + BitVec.ofNat 64 (64 * r.val)) i) .double).permitted s.mem = true
  direction : ∀ inverse, (Access.read (bitsliceDirectionAddress base inverse) .double).permitted s.mem = true

private theorem transpose_permits (base : BitVec 64) {s t : CPU} {events : List (List Access)}
    (run : CtrNativeRun base s events t) (stack : t.reg 2#5 = savedBase s)
    (data : t.reg 10#5 = encrypt4Buffer s) {inverse : Bool}
    (mode : t.reg 11#5 = bitsliceDirectionAddress base inverse) (perms : Encrypt4Permissions base s) : BitslicePermissions t := by
  have slot (i : Fin 2) : leafStack t + BitVec.ofNat 64 (8 * i.val) =
      savedBase s - 320#64 + BitVec.ofNat 64 (8 * (38 + i.val)) := by
    rw [leafStack, stack, Nat.mul_add, BitVec.ofNat_add, ← BitVec.add_assoc]
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i; rw [slot]; exact run.permitted_after _ (perms.stackRead ⟨38 + i.val, by have := i.isLt; omega⟩)
  · intro i; rw [slot]; exact run.permitted_after _ (perms.stackWrite ⟨38 + i.val, by have := i.isLt; omega⟩)
  · intro i; rw [laneAddress, data]; exact run.permitted_after _ (perms.dataRead i)
  · rw [mode]; exact run.permitted_after _ (perms.direction inverse)
  · intro i; rw [laneAddress, data]; exact run.permitted_after _ (perms.dataWrite i)

private def encryptForwardEvents (s : CPU) : List (List Access) :=
  let opened := encrypt4Enter s
  (observations ((callerEnter 0).map Op.core) s ++ observations (encryptForwardArguments ++ [encryptForwardCall]) opened) ++
    bitsliceEvents (encryptForwardEntry opened)

private def firstKeyEvents (s : CPU) : List (List Access) :=
  let ready := mixKeyReset.step s
  (observations [mixKeyReset] s ++ keyLoopEvents ready true 8) ++
    observations [encryptRoundStart] (runKeyLoop ready true 8)

private def encryptPrepareEvents (s : CPU) : List (List Access) :=
  encryptForwardEvents s ++ firstKeyEvents (encrypt4Forward s)

def encryptRoundsEvents (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => encryptRoundsEvents s n ++ encryptRoundEvents (runEncryptRounds s n)

private def inverseEvents (rounds : CPU) : List (List Access) :=
  observations (encryptInverseArguments ++ [encryptInverseCall]) rounds ++ bitsliceEvents (encryptInverseEntry rounds)

private def encryptBodyEvents (started : CPU) : List (List Access) :=
  encryptRoundsEvents started 10 ++ inverseEvents (runEncryptRounds started 10)

def encryptEvents (s : CPU) : List (List Access) :=
  (encryptPrepareEvents s ++ encryptBodyEvents (encrypt4AtRounds s)) ++ observations ((callerLeave 0).map Op.core) (encrypt4Inverse s)

attribute [local irreducible] executeBitslice runKeyLoop runDecoded

set_option maxRecDepth 8192 in
private theorem encrypt_forward_native (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0)
    (aligned : base.toNat % 2 = 0) (access : Encrypt4PrepareAccess s) (perms : Encrypt4Permissions base s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (encryptForwardEvents s) (encrypt4Forward s) ∧ (encryptForwardEvents s).length ≤ 20 + bitsliceInstructions.length ∧
      (encrypt4Forward s).pc = encryptPC base 0x2e ∧
      (encrypt4Forward s).reg 9#5 = s.reg 10#5 ∧ (encrypt4Forward s).reg 18#5 = encrypt4Buffer s := by
  let opened := encrypt4Enter s
  let arg := encryptForwardEntry opened
  have saved := fragment_observed encrypt_leaf_fragments_checked.1
    (pc.trans (encrypt_at base _)) code entry (caller_enter_data s 0 perms.savedWrite)
  rw [run_core] at saved
  obtain ⟨regs, cursor, _⟩ := caller_enter_execution s 0
  have atCall : opened.pc = encryptPC base 0x1c := by
    rw [show opened.pc = _ from cursor, pc, encrypt_pc_plus base 0 28]
  have kept (r : Crypto.RISCV64.Reg) :
      opened.reg r = (s.put 2#5 (savedBase s)).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show opened.regs = _ from regs]
    rfl
  have sp : opened.reg 2#5 = savedBase s := by rw [kept]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have key : opened.reg 10#5 = s.reg 10#5 := by rw [kept]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have data : opened.reg 11#5 = encrypt4Buffer s := by rw [kept]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put, encrypt4Buffer]
  have called := fragment_observed encrypt_leaf_fragments_checked.2.1
    (atCall.trans (encrypt_at base _)) (saved.keeps_code code) (saved.keeps_exec entry)
    (DataGrants.no_memory _ _ (by decide +kernel))
  rw [forward_code] at called
  have front := saved.append called
  have call := encrypt_forward_call_effect base opened atCall
  have rights := transpose_permits base front (call.sp.trans sp) (call.buffer.trans data) call.mode perms
  obtain ⟨transposed, bodySize⟩ := bitslice_native_observed base arg call.cursor rights (front.keeps_code code) (front.keeps_exec entry)
  obtain ⟨_, _, keyReg, dataReg, next, _⟩ := encrypt_bitslice_call_effect opened arg (opened.reg 11#5) (opened.reg 10#5)
    (encryptPC base 0x2e) (CtrRoutine.bitslice.address base) false call access.direction access.bitslice
    (encrypt_return_even base 0x2e aligned (by decide))
  refine ⟨front.append transposed, ?_, next, keyReg.trans key, dataReg.trans data⟩
  simp only [encryptForwardEvents, List.length_append, observations_length,
    show ((callerEnter 0).map Op.core).length = 14 by decide +kernel, show (encryptForwardArguments ++ [encryptForwardCall]).length = 6 by rfl]
  change 14 + 6 + (bitsliceEvents arg).length ≤ _
  omega

set_option maxRecDepth 8192 in
private theorem first_key_native (base : BitVec 64) (s packed : CPU) (pc : packed.pc = encryptPC base 0x2e)
    (key : packed.reg 9#5 = s.reg 10#5) (data : packed.reg 18#5 = encrypt4Buffer s)
    (apart : MixKeySeparation (mixKeyReset.step packed) true)
    (read : ∀ i : Fin 8, (Access.read (mixLaneAddress (encrypt4Buffer s) i) .double).permitted packed.mem = true)
    (write : ∀ i : Fin 8, (Access.write (mixLaneAddress (encrypt4Buffer s) i) .double).permitted packed.mem = true)
    (schedule : ∀ i : Fin 8, (Access.read (mixLaneAddress (s.reg 10#5) i) .double).permitted packed.mem = true)
    (code : CtrCodeLoaded base packed.mem) (entry : CodeExecutable base packed) :
    CtrNativeRun base packed (firstKeyEvents packed) (encryptRoundStart.step (runKeyLoop (mixKeyReset.step packed) true 8)) ∧
      (firstKeyEvents packed).length = 74 := by
  let ready := mixKeyReset.step packed
  have started := fragment_observed encrypt_leaf_fragments_checked.2.2.1
    (pc.trans (encrypt_at base _)) code entry (DataGrants.no_memory _ _ (by decide +kernel))
  rw [reset_code] at started
  have setup := mix_key_reset_effect packed
  have atKey : ready.pc = keyLoopPC base true := by
    rw [show ready = _ from setup, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, pc, encrypt_pc_plus base 0x2e 2]
    exact encrypt_at base 0x30
  have reset : ready.reg 5#5 = 0#64 := by rw [show ready = _ from setup]; simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have keyReg : ready.reg 9#5 = s.reg 10#5 := by
    rw [show ready = _ from setup]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using key
  have dataReg : ready.reg 18#5 = encrypt4Buffer s := by
    rw [show ready = _ from setup]
    simpa (config := {decide := true}) only [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false] using data
  have rights : KeyLoopPermissions ready true := by
    constructor <;> intro i
    · change (Access.read (mixLaneAddress (ready.reg 18#5) i) .double).permitted ready.mem = true
      rw [dataReg]; exact started.permitted_after _ (read i)
    · change (Access.read (mixLaneAddress (ready.reg 9#5) i) .double).permitted ready.mem = true
      rw [keyReg]; exact started.permitted_after _ (schedule i)
    · change (Access.write (mixLaneAddress (ready.reg 18#5) i) .double).permitted ready.mem = true
      rw [dataReg]; exact started.permitted_after _ (write i)
  obtain ⟨ran, bodySize⟩ := key_loop_observed base ready true atKey reset apart rights
    (started.keeps_code code) (started.keeps_exec entry) 8 (by decide)
  have through := started.append ran
  have atStart : (runKeyLoop ready true 8).pc = encryptPC base 0x52 := by
    have effect := key_loop_effect ready true 8 (by decide) reset apart
    have keyPC : ready.pc = encryptPC base 0x30 := atKey.trans (encrypt_at base 0x30).symm
    rw [effect.pc, keyPC, if_neg (by decide : ¬ 8 < 8), encrypt_pc_plus base 0x30 34]
  have last := fragment_observed encrypt_leaf_fragments_checked.2.2.2.1
    (atStart.trans (encrypt_at base _)) (through.keeps_code code) (through.keeps_exec entry)
    (DataGrants.no_memory _ _ (by decide +kernel))
  rw [rounds_code] at last
  refine ⟨through.append last, ?_⟩
  simp only [firstKeyEvents, List.length_append, observations_length, List.length_singleton]
  change 1 + (keyLoopEvents ready true 8).length + 1 = _
  rw [bodySize]

set_option maxRecDepth 8192 in
private theorem encrypt_prepare_native (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0)
    (aligned : base.toNat % 2 = 0) (access : Encrypt4PrepareAccess s) (perms : Encrypt4Permissions base s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (encryptPrepareEvents s) (encrypt4AtRounds s) ∧
      (encryptPrepareEvents s).length ≤ 94 + bitsliceInstructions.length := by
  obtain ⟨front, headSize, cursor, key, data⟩ := encrypt_forward_native base s pc aligned access perms code entry
  have keyRead (i : Fin 8) : (Access.read (mixLaneAddress (s.reg 10#5) i) .double).permitted s.mem = true := by
    simpa only [show BitVec.ofNat 64 (64 * (0 : Fin 11).val) = 0#64 from rfl, BitVec.add_zero] using perms.keyRead 0 i
  obtain ⟨back, tailSize⟩ := first_key_native base s (encrypt4Forward s) cursor key data access.firstKey
    (fun i => front.permitted_after _ (perms.dataRead i)) (fun i => front.permitted_after _ (perms.dataWrite i))
    (fun i => front.permitted_after _ (keyRead i)) (front.keeps_code code) (front.keeps_exec entry)
  exact ⟨front.append back, by simp only [encryptPrepareEvents, List.length_append, tailSize]; omega⟩

attribute [local irreducible] executeEncryptRound

set_option maxRecDepth 8192 in
private theorem encrypt_rounds_native (base : BitVec 64) (s : CPU) (first : encryptRoundRegister s = 1#64)
    (pc : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (access : ∀ r : Fin 10, EncryptRoundAccess (runEncryptRounds s r.val) r) (apart : EncryptScheduleOutside s)
    (stackRead : ∀ i : Fin 40, (Access.read (s.reg 2#5 - 320#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (stackWrite : ∀ i : Fin 40, (Access.write (s.reg 2#5 - 320#64 + BitVec.ofNat 64 (8 * i.val)) .double).permitted s.mem = true)
    (dataRead : ∀ i : Fin 8, (Access.read (mixLaneAddress (encryptDataRegister s) i) .double).permitted s.mem = true)
    (dataWrite : ∀ i : Fin 8, (Access.write (mixLaneAddress (encryptDataRegister s) i) .double).permitted s.mem = true)
    (keyRead : ∀ (r : Fin 10) (i : Fin 8), (Access.read (mixLaneAddress (encryptRoundKey s r) i) .double).permitted s.mem = true)
    (selectorRead : ∀ mode, (Access.read (bitsliceDirectionAddress base mode) .double).permitted s.mem = true)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) (count : Nat) (bound : count ≤ 10) :
    CtrNativeRun base s (encryptRoundsEvents s count) (runEncryptRounds s count) ∧
      (encryptRoundsEvents s count).length ≤ roundBudget * count := by
  induction count with
  | zero => exact ⟨.nil s, Nat.le_refl 0⟩
  | succ n ih =>
    let prior := runEncryptRounds s n
    let round : Fin 10 := ⟨n, by omega⟩
    obtain ⟨front, headSize⟩ := ih (by omega)
    obtain ⟨_, key, data, index, stack, cursor, _⟩ :=
      encrypt_rounds_effect base s first pc aligned access apart n (by omega)
    have next : prior.pc = encryptPC base 0x54 := by rw [show prior.pc = _ from cursor, if_pos (by omega : n < 10)]
    have schedule : encryptRoundKey prior round = encryptRoundKey s round := by unfold encryptRoundKey; rw [show prior.reg 9#5 = _ from key]; rfl
    have permissions : EncryptRoundPermissions prior round := by
      constructor <;> intro i
      · rw [show prior.reg 2#5 = _ from stack]; exact front.permitted_after _ (stackRead i)
      · rw [show prior.reg 2#5 = _ from stack]; exact front.permitted_after _ (stackWrite i)
      · rw [show encryptDataRegister prior = _ from data]; exact front.permitted_after _ (dataRead i)
      · rw [show encryptDataRegister prior = _ from data]; exact front.permitted_after _ (dataWrite i)
      · rw [schedule]; exact front.permitted_after _ (keyRead round i)
    obtain ⟨ran, tailSize⟩ := encrypt_round_observed base prior round next aligned index (access round) permissions
      (fun mode => front.permitted_after _ (selectorRead mode))
      (front.keeps_code code) (front.keeps_exec entry)
    refine ⟨front.append ran, ?_⟩
    have tailBound : (encryptRoundEvents prior).length ≤ roundBudget := tailSize
    rw [encryptRoundsEvents, List.length_append, Nat.mul_succ]
    change (encryptRoundsEvents s n).length + (encryptRoundEvents prior).length ≤ _
    omega

attribute [local irreducible] runEncryptRounds encrypt4AtRounds

set_option maxRecDepth 8192 in
private theorem inverse_native (base : BitVec 64) (s rounds : CPU) (aligned : base.toNat % 2 = 0)
    (pc : rounds.pc = encryptPC base 0x82) (stack : rounds.reg 2#5 = savedBase s)
    (data : encryptDataRegister rounds = encrypt4Buffer s) (inverse : BitsliceLeafSeparation (encryptInverseEntry rounds))
    (code : CtrCodeLoaded base rounds.mem) (entry : CodeExecutable base rounds)
    {head : List (List Access)} (front : CtrNativeRun base s head rounds) (perms : Encrypt4Permissions base s) :
    CtrNativeRun base rounds (inverseEvents rounds) (executeBitslice (encryptInverseEntry rounds)) ∧
      (executeBitslice (encryptInverseEntry rounds)).pc = encryptPC base 0x90 ∧
      (inverseEvents rounds).length ≤ 4 + bitsliceInstructions.length := by
  let ready := encryptInverseEntry rounds
  have called := fragment_observed encrypt_leaf_fragments_checked.2.2.2.2.1
    (pc.trans (encrypt_at base _)) code entry
    (DataGrants.no_memory _ _ (by decide +kernel))
  rw [inverse_code] at called
  have call := encrypt_inverse_call_effect base rounds pc
  have rights := transpose_permits base (front.append called)
    (call.sp.trans stack) (call.buffer.trans data) call.mode perms
  obtain ⟨transposed, bodySize⟩ := bitslice_native_observed base ready call.cursor rights (called.keeps_code code) (called.keeps_exec entry)
  have ret := (bitslice_leaf_effect ready inverse).2.1
  have even := encrypt_return_even base 0x90 aligned (by decide)
  have afterInverse : (executeBitslice ready).pc = encryptPC base 0x90 := by
    rw [ret, call.returnAddress]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ even
  refine ⟨called.append transposed, afterInverse, ?_⟩
  simp only [inverseEvents, List.length_append, observations_length, show (encryptInverseArguments ++ [encryptInverseCall]).length = 4 by rfl]
  change 4 + (bitsliceEvents ready).length ≤ _
  omega

set_option maxRecDepth 8192 in
private theorem encrypt_body_native (base : BitVec 64) (s started : CPU)
    (aligned : base.toNat % 2 = 0) (first : encryptRoundRegister started = 1#64)
    (pc : started.pc = encryptPC base 0x54) (schedule : encryptScheduleRegister started = s.reg 10#5)
    (buffer : encryptDataRegister started = encrypt4Buffer s) (sp : started.reg 2#5 = savedBase s)
    (access : ∀ r : Fin 10, EncryptRoundAccess (runEncryptRounds started r.val) r)
    (apart : ∀ (r : Fin 11) (i j : Fin 8),
      OutsideEncrypt4Work s (mixLaneAddress (s.reg 10#5 + BitVec.ofNat 64 (64 * r.val)) i + BitVec.ofNat 64 j.val))
    (inverse : BitsliceLeafSeparation (encryptInverseEntry (runEncryptRounds started 10)))
    (code : CtrCodeLoaded base started.mem) (entry : CodeExecutable base started)
    {head : List (List Access)} (front : CtrNativeRun base s head started) (perms : Encrypt4Permissions base s) :
    CtrNativeRun base started (encryptBodyEvents started) (executeBitslice (encryptInverseEntry (runEncryptRounds started 10))) ∧
      (executeBitslice (encryptInverseEntry (runEncryptRounds started 10))).pc = encryptPC base 0x90 ∧
      (encryptBodyEvents started).length ≤ 10 * roundBudget + 4 + bitsliceInstructions.length := by
  let rounds := runEncryptRounds started 10
  have frame : EncryptScheduleOutside started := by
    intro r i j
    unfold scheduleAddress
    rw [schedule]
    refine ⟨?_, ?_⟩
    · rw [buffer]; exact (apart r i j).buffer
    · rw [sp]; exact (apart r i j).stack
  have readKey (r : Fin 10) (i : Fin 8) : (Access.read (mixLaneAddress (encryptRoundKey started r) i) .double).permitted started.mem = true := by
    unfold encryptRoundKey
    rw [show started.reg 9#5 = s.reg 10#5 from schedule]
    exact front.permitted_after _ (perms.keyRead ⟨r.val + 1, by have := r.isLt; omega⟩ i)
  obtain ⟨ran, roundSize⟩ := encrypt_rounds_native base started first pc aligned access frame
    (fun i => by rw [sp]; exact front.permitted_after _ (perms.stackRead i))
    (fun i => by rw [sp]; exact front.permitted_after _ (perms.stackWrite i))
    (fun i => by rw [buffer]; exact front.permitted_after _ (perms.dataRead i))
    (fun i => by rw [buffer]; exact front.permitted_after _ (perms.dataWrite i))
    readKey (fun mode => front.permitted_after _ (perms.direction mode)) code entry 10 (by decide)
  obtain ⟨_, _, data, _, stack, cursor, _⟩ := encrypt_rounds_effect base started first pc aligned access frame 10 (by decide)
  have atInverse : rounds.pc = encryptPC base 0x82 := cursor

  obtain ⟨back, finished, tailSize⟩ := inverse_native base s rounds aligned atInverse (stack.trans sp) (data.trans buffer)
    inverse (ran.keeps_code code) (ran.keeps_exec entry) (front.append ran) perms
  exact ⟨ran.append back, finished, by simp only [encryptBodyEvents, List.length_append]; change _ + (inverseEvents rounds).length ≤ _; omega⟩

set_option maxRecDepth 8192 in
theorem encrypt4_observed (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0)
    (aligned : base.toNat % 2 = 0) (access : Encrypt4Access s) (perms : Encrypt4Permissions base s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    CtrNativeRun base s (encryptEvents s) (executeEncrypt4 s) ∧ (encryptEvents s).length ≤ encrypt4Budget := by
  obtain ⟨front, headSize⟩ := encrypt_prepare_native base s pc aligned access.prepare perms code entry
  obtain ⟨_, _, schedule, data, stack, first, cursor, _⟩ := encrypt4_prepare_effect base s pc aligned access.prepare
  obtain ⟨body, inversePC, bodySize⟩ := encrypt_body_native base s (encrypt4AtRounds s) aligned
    first cursor schedule data stack access.round (fun r i j => (access.prepare.scheduleOutside r i j).1)
    access.inverse (front.keeps_code code) (front.keeps_exec entry) front perms
  have done : CtrNativeRun base s (encryptPrepareEvents s ++ encryptBodyEvents (encrypt4AtRounds s)) (encrypt4Inverse s) := by
    simpa only [encrypt4Inverse, encrypt4Rounds] using front.append body
  have atReturn : (encrypt4Inverse s).pc = encryptPC base 0x90 := by
    simpa only [encrypt4Inverse, encrypt4Rounds] using inversePC
  have afterSP : (encrypt4Inverse s).reg 2#5 = savedBase s := (encrypt4_body_effect base s pc aligned access).2.1
  have canRead (slot : FrameSlot) (hit : slot ∈ frameSlots) :
      (Access.read ((encrypt4Inverse s).reg 2#5 + savedOffset 0 slot) .double).permitted (encrypt4Inverse s).mem = true := by
    rw [afterSP]
    exact done.permitted_after _ (perms.savedRead slot hit)
  have finished := fragment_observed encrypt_leaf_fragments_checked.2.2.2.2.2
    (atReturn.trans (encrypt_at base _)) (done.keeps_code code) (done.keeps_exec entry) (caller_leave_data _ 0 canRead)
  rw [run_core] at finished
  refine ⟨done.append finished, ?_⟩
  simp only [encryptEvents, encrypt4Budget, List.length_append, observations_length,
    show ((callerLeave 0).map Op.core).length = 15 by decide +kernel]
  omega

theorem encrypt4_native (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0)
    (aligned : base.toNat % 2 = 0) (access : Encrypt4Access s) (perms : Encrypt4Permissions base s)
    (code : CtrCodeLoaded base s.mem) (entry : CodeExecutable base s) :
    ∃ events, CtrNativeRun base s events (executeEncrypt4 s) ∧ events.length ≤ encrypt4Budget :=
  ⟨_, encrypt4_observed base s pc aligned access perms code entry⟩

def encryptPublicRegisters : List Reg := [0#5, 2#5, 10#5, 11#5]

private theorem transpose_call_public {s t outS outT : CPU} {dataS dataT keyS keyT link entry direction : BitVec 64} {inverse : Bool}
    (a : EncryptTransposeCall s outS dataS keyS link entry direction inverse)
    (b : EncryptTransposeCall t outT dataT keyT link entry direction inverse)
    (sp : s.reg 2#5 = t.reg 2#5) (data : dataS = dataT) :
    PublicFlow bitslicePublicRegs outS outT := by
  refine ⟨a.cursor.trans b.cursor.symm, ?_⟩
  intro r member
  simp only [bitslicePublicRegs, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · rw [a.returnAddress, b.returnAddress]
  · rw [a.sp, b.sp, sp]
  · rw [a.buffer, b.buffer, data]
  · rw [a.mode, b.mode]

set_option maxRecDepth 8192 in
private theorem encrypt_forward_public (base : BitVec 64) {s t : CPU} (same : PublicFlow encryptPublicRegisters s t)
    (pc : s.pc = encryptPC base 0) (aligned : base.toNat % 2 = 0)
    (a : Encrypt4PrepareAccess s) (b : Encrypt4PrepareAccess t) :
    encryptForwardEvents s = encryptForwardEvents t ∧
      PublicFlow [0#5, 2#5, 9#5, 18#5] (encrypt4Forward s) (encrypt4Forward t) := by
  let enteredS := encrypt4Enter s
  let enteredT := encrypt4Enter t
  have pcT := same.pc.symm.trans pc
  have saved := public_fragment (ops := (callerEnter 0).map Op.core) (selected := encryptPublicRegisters) (by decide +kernel) same
  have frame := saved.2
  rw [run_core, run_core] at frame
  have opened : PublicFlow encryptPublicRegisters enteredS enteredT := frame
  obtain ⟨_, posS, _⟩ := caller_enter_execution s 0
  obtain ⟨_, posT, _⟩ := caller_enter_execution t 0
  have atS : enteredS.pc = encryptPC base 0x1c := by rw [show enteredS.pc = _ from posS, pc, encrypt_pc_plus base 0 28]
  have atT : enteredT.pc = encryptPC base 0x1c := by rw [show enteredT.pc = _ from posT, pcT, encrypt_pc_plus base 0 28]
  have args := public_fragment (ops := encryptForwardArguments ++ [encryptForwardCall]) (selected := []) (by decide +kernel) opened
  have callS := encrypt_forward_call_effect base enteredS atS
  have callT := encrypt_forward_call_effect base enteredT atT
  have packed := bitslice_public_trace (transpose_call_public callS callT
    (opened.regs 2#5 (by simp [encryptPublicRegisters])) (opened.regs 11#5 (by simp [encryptPublicRegisters])))
    (by
      dsimp only
      rw [bitslice_entered_direction _ a.bitslice, bitslice_entered_direction _ b.bitslice, a.direction, b.direction])
  have even := encrypt_return_even base 0x2e aligned (by decide)
  obtain ⟨_, spS, keyS, dataS, cursorS, _⟩ := encrypt_bitslice_call_effect enteredS _ _ _ _ _ false callS a.direction a.bitslice even
  obtain ⟨_, spT, keyT, dataT, cursorT, _⟩ := encrypt_bitslice_call_effect enteredT _ _ _ _ _ false callT b.direction b.bitslice even
  refine ⟨congrArg₂ List.append (congrArg₂ List.append saved.1 args.1) packed, cursorS.trans cursorT.symm, ?_⟩
  intro r member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
  · exact spS.trans ((opened.regs 2#5 (by simp [encryptPublicRegisters])).trans spT.symm)
  · exact keyS.trans ((opened.regs 10#5 (by simp [encryptPublicRegisters])).trans keyT.symm)
  · exact dataS.trans ((opened.regs 11#5 (by simp [encryptPublicRegisters])).trans dataT.symm)

private theorem first_key_public {s t : CPU} (same : PublicFlow [0#5, 2#5, 9#5, 18#5] s t) :
    firstKeyEvents s = firstKeyEvents t ∧
      PublicFlow encryptRoundPublicRegisters (encryptRoundStart.step (runKeyLoop (mixKeyReset.step s) true 8))
        (encryptRoundStart.step (runKeyLoop (mixKeyReset.step t) true 8)) := by
  have reset := public_fragment (ops := [mixKeyReset]) (selected := keyLoopPublicRegisters true) (by decide +kernel) same
  have afterReset := reset.2
  rw [reset_code, reset_code] at afterReset
  have first := key_loop_public_trace true 8 afterReset
  have done := public_fragment (ops := [encryptRoundStart]) (selected := encryptRoundPublicRegisters) (by decide +kernel) first.2
  exact ⟨congrArg₂ List.append (congrArg₂ List.append reset.1 first.1) done.1, by simpa only [rounds_code] using done.2⟩

set_option maxRecDepth 8192 in
private theorem encrypt_rounds_public (base : BitVec 64) {s t : CPU} (same : PublicFlow encryptRoundPublicRegisters s t)
    (first : encryptRoundRegister s = 1#64) (pc : s.pc = encryptPC base 0x54) (aligned : base.toNat % 2 = 0)
    (a : ∀ r : Fin 10, EncryptRoundAccess (runEncryptRounds s r.val) r) (b : ∀ r : Fin 10, EncryptRoundAccess (runEncryptRounds t r.val) r)
    (apart : EncryptScheduleOutside s) (n : Nat) (bound : n ≤ 10) :
    encryptRoundsEvents s n = encryptRoundsEvents t n ∧
      PublicFlow encryptRoundPublicRegisters (runEncryptRounds s n) (runEncryptRounds t n) := by
  induction n with
  | zero => exact ⟨rfl, by simpa only [runEncryptRounds] using same⟩
  | succ n ih =>
    let round : Fin 10 := ⟨n, by omega⟩
    have flow := ih (by omega)
    obtain ⟨_, _, _, idx, _, cursor, _⟩ := encrypt_rounds_effect base s first pc aligned a apart n (by omega)
    have position : (runEncryptRounds s n).pc = encryptPC base 0x54 := by rw [cursor, if_pos (by omega : n < 10)]
    have phase := encrypt_round_public_trace base round flow.2 position aligned idx (a round) (b round)
    exact ⟨congrArg₂ List.append flow.1 phase.1, by simpa only [runEncryptRounds] using phase.2⟩

private theorem encrypt_inverse_public (base : BitVec 64) {s t : CPU} (same : PublicFlow encryptRoundPublicRegisters s t)
    (pc : s.pc = encryptPC base 0x82)
    (apartS : BitsliceLeafSeparation (encryptInverseEntry s)) (apartT : BitsliceLeafSeparation (encryptInverseEntry t))
    (modeS : let ready := encryptInverseEntry s; ready.mem.read64 (ready.reg 11#5) = 1#64)
    (modeT : let ready := encryptInverseEntry t; ready.mem.read64 (ready.reg 11#5) = 1#64) :
    inverseEvents s = inverseEvents t := by
  have init := public_fragment (ops := encryptInverseArguments ++ [encryptInverseCall]) (selected := []) (by decide +kernel) same
  have argsS := encrypt_inverse_call_effect base s pc
  have argsT := encrypt_inverse_call_effect base t (same.pc.symm.trans pc)
  have trace := bitslice_public_trace (transpose_call_public argsS argsT
    (same.regs 2#5 (by simp [encryptRoundPublicRegisters])) (same.regs 18#5 (by simp [encryptRoundPublicRegisters])))
    (by
      dsimp only
      rw [bitslice_entered_direction _ apartS, bitslice_entered_direction _ apartT, modeS, modeT])
  exact congrArg₂ List.append init.1 trace

set_option maxRecDepth 8192 in
private theorem encrypt_epilogue_public (base : BitVec 64) {s t : CPU} (same : PublicFlow encryptPublicRegisters s t)
    (pc : s.pc = encryptPC base 0) (aligned : base.toNat % 2 = 0) (a : Encrypt4Access s) (b : Encrypt4Access t)
    (pcS : (encrypt4Inverse s).pc = encryptPC base 0x90) (pcT : (encrypt4Inverse t).pc = encryptPC base 0x90) :
    observations ((callerLeave 0).map Op.core) (encrypt4Inverse s) =
      observations ((callerLeave 0).map Op.core) (encrypt4Inverse t) := by
  let restore := ((callerLeave 0).map Op.core).take 14
  let ret : Op := .core (Crypto.Poly1305.RISCV64.scalar .ret 2)
  have leave : (callerLeave 0).map Op.core = restore ++ [ret] := by decide +kernel
  have spS := (encrypt4_body_effect base s pc aligned a).2.1
  have spT := (encrypt4_body_effect base t (same.pc.symm.trans pc) aligned b).2.1
  have sp : (encrypt4Inverse s).reg 2#5 = (encrypt4Inverse t).reg 2#5 := by
    rw [spS, spT, savedBase, savedBase, same.regs 2#5 (by simp [encryptPublicRegisters])]
  have flow : PublicFlow [2#5] (encrypt4Inverse s) (encrypt4Inverse t) := by
    refine ⟨pcS.trans pcT.symm, ?_⟩
    intro r member
    have hr : r = 2#5 := List.mem_singleton.mp member
    subst r
    exact sp
  rw [leave]
  exact public_final_fetch (by decide +kernel) flow (fun _ => rfl)

set_option maxRecDepth 8192 in
theorem encrypt4_public_trace (base : BitVec 64) {s t : CPU} (same : PublicFlow encryptPublicRegisters s t)
    (pc : s.pc = encryptPC base 0) (aligned : base.toNat % 2 = 0) (a : Encrypt4Access s) (b : Encrypt4Access t) :
    encryptEvents s = encryptEvents t := by
  have pcT := same.pc.symm.trans pc
  have front := encrypt_forward_public base same pc aligned a.prepare b.prepare
  have first := first_key_public front.2
  have ready : PublicFlow encryptRoundPublicRegisters (encrypt4AtRounds s) (encrypt4AtRounds t) := by
    simpa only [encrypt4AtRounds, encrypt4FirstKey] using first.2
  obtain ⟨_, _, schedule, data, sp, index, start, _⟩ := encrypt4_prepare_effect base s pc aligned a.prepare
  have apart : EncryptScheduleOutside (encrypt4AtRounds s) := by
    intro r i j
    unfold scheduleAddress
    rw [schedule]
    refine ⟨?_, ?_⟩
    · rw [data]; exact (a.prepare.scheduleOutside r i j).1.buffer
    · rw [sp]; exact (a.prepare.scheduleOutside r i j).1.stack
  have rounds := encrypt_rounds_public base ready index start aligned a.round b.round apart 10 (by decide)
  have endRounds : (runEncryptRounds (encrypt4AtRounds s) 10).pc = encryptPC base 0x82 :=
    (encrypt_rounds_effect base _ index start aligned a.round apart 10 (by decide)).2.2.2.2.2.1
  have inverse := encrypt_inverse_public base rounds.2 endRounds a.inverse b.inverse a.inverseDirection b.inverseDirection
  have after {u : CPU} (position : (runEncryptRounds (encrypt4AtRounds u) 10).pc = encryptPC base 0x82)
      (access : Encrypt4Access u) : (encrypt4Inverse u).pc = encryptPC base 0x90 := by
    unfold encrypt4Inverse encrypt4Rounds
    rw [(bitslice_leaf_effect (encryptInverseEntry (runEncryptRounds (encrypt4AtRounds u) 10)) access.inverse).2.1,
      (encrypt_inverse_call_effect base _ position).returnAddress]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ (encrypt_return_even base 0x90 aligned (by decide))
  have finish := encrypt_epilogue_public base same pc aligned a b (after endRounds a)
    (after (rounds.2.pc.symm.trans endRounds) b)
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append front.1 first.1) (congrArg₂ List.append rounds.1 inverse)) finish

end Crypto.AES128CTR.RISCV64
