import Proofs.AES128CTR.X86EncryptLeaf
import Proofs.AES128CTR.X86EncryptRoundReplay
import Proofs.AES128CTR.X86FirstKeyReplay

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots returnCode)
open Crypto.Poly1305.X86_64 (callerEnter callerStack caller_enter_execution entered_caller_state
  execute_append DataPermitted pushData popData push_observations return_observations dataEvents dataEvents_append
  data_grants_of_events readWord writeWord)

set_option maxRecDepth 8192 in
theorem encrypt4_fragments_checked :
    checkFragment .encrypt 0 (callerEnter 8#64 4) = true ∧
    checkFragment .encrypt 0xe (forwardBitsliceArgs ++ [forwardBitsliceCall]) = true ∧
    checkFragment .encrypt 0x23 [mixResetIndex] = true ∧
    checkFragment .encrypt 0x35 [startRound] = true ∧
    checkFragment .encrypt 0x72 (inverseBitsliceArgs ++ [inverseBitsliceCall]) = true ∧
    checkFragment .encrypt 0x81 (returnCode 8#64 4) = true := by
  decide +kernel

structure Encrypt4Permissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  stackRead : ∀ n, n + 8 ≤ 424 →
    DataPermitted a ⟨false, encrypt4WorkTop s - 360#64 + BitVec.ofNat 64 n, 8⟩
  stackWrite : ∀ n, n + 8 ≤ 416 →
    DataPermitted a ⟨true, encrypt4WorkTop s - 360#64 + BitVec.ofNat 64 n, 8⟩
  dataRead : ∀ n, n + 8 ≤ 64 → DataPermitted a ⟨false, encrypt4Buffer s + BitVec.ofNat 64 n, 8⟩
  dataWrite : ∀ n, n + 8 ≤ 64 → DataPermitted a ⟨true, encrypt4Buffer s + BitVec.ofNat 64 n, 8⟩
  keyRead : ∀ n, n + 8 ≤ 704 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 n, 8⟩
  transpose : TransposePermissions base a
  bitReadOnly : ∀ ph : Fin 3, ∀ p, Crypto.X86_64.DataByte
    ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩ p → ¬a.writable p
  byteReadOnly : ∀ i : Fin 12, ∀ p, Crypto.X86_64.DataByte
    ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩ p → ¬a.writable p
  mix : MixLiteralPermissions base a
  direction : ∀ inverse, DataPermitted a ⟨false, bitsliceDirectionAddress base inverse, 8⟩

private theorem enter_data (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none)
    (perms : Encrypt4Permissions base a s) : DataGrants a (callerEnter 8#64 4) s := by
  apply DataGrants.of_scalar (by decide +kernel)
  apply data_grants_of_events
  · rw [callerEnter, dataEvents_append, push_observations _ _ live]
    rfl
  · intro obs found
    change obs ∈ pushData saveSlots (s.regs.get .rsp) at found
    have addresses : pushData saveSlots (s.regs.get .rsp) =
        ([408, 400, 392, 384, 376, 368] : List (Fin 416)).map
          (fun i => writeWord (encrypt4WorkTop s - 360#64 + BitVec.ofNat 64 i.val)) := by
      simp [pushData, saveSlots, encrypt4WorkTop, callerStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rw [addresses] at found
    obtain ⟨i, member, rfl⟩ := List.mem_map.mp found
    apply perms.stackWrite
    simp at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem leave_data (base : Val) (a : Authority) (s ready : Cpu) (live : ready.ms = none)
    (sp : ready.regs.get .rsp = encrypt4WorkTop s) (perms : Encrypt4Permissions base a s) :
    DataGrants a (returnCode 8#64 4) ready := by
  apply DataGrants.of_scalar (by decide +kernel)
  apply data_grants_of_events (return_observations _ _ _ live)
  intro obs found
  have addresses : popData returnSlots (ready.regs.get .rsp + 8#64) =
      ([368, 376, 384, 392, 400, 408, 416] : List (Fin 424)).map
        (fun i => readWord (encrypt4WorkTop s - 360#64 + BitVec.ofNat 64 i.val)) := by
    simp [sp, popData, returnSlots, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [addresses] at found
  obtain ⟨i, member, rfl⟩ := List.mem_map.mp found
  apply perms.stackRead
  simp at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem transpose_call_slot (s prior : Cpu) (sp : prior.regs.get .rsp = encrypt4WorkTop s) :
    encryptCallStack prior = encrypt4WorkTop s - 360#64 + BitVec.ofNat 64 352 := by
  simp [encryptCallStack, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem transpose_permissions (base : Val) (a : Authority) (s prior ready : Cpu)
    (sp : prior.regs.get .rsp = encrypt4WorkTop s)
    (stack : ready.regs.get .rsp = encryptCallStack prior)
    (ptr : ready.regs.get .rdi = encrypt4Buffer s) (inverse : Bool)
    (mode : ready.regs.get .rsi = bitsliceDirectionAddress base inverse) (perms : Encrypt4Permissions base a s) :
    BitslicePermissions base a ready := by
  have floor : leafStack ready = encrypt4WorkTop s - 360#64 + BitVec.ofNat 64 320 := by
    simp [leafStack, stack, encryptCallStack, sp, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  refine ⟨perms.transpose, perms.bitReadOnly, perms.byteReadOnly, ?_, ?_, ?_, by rw [mode]; exact perms.direction inverse, ?_⟩
  · intro i
    rw [floor, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact perms.stackWrite _ (by have := i.isLt; omega)
  · intro i
    rw [floor, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact perms.stackRead _ (by have := i.isLt; omega)
  · intro i
    rw [ptr, laneAddress]
    exact perms.dataRead _ (by have := i.isLt; omega)
  · intro i
    rw [ptr, laneAddress]
    exact perms.dataWrite _ (by have := i.isLt; omega)

def encryptForwardEvents (s : Cpu) : List Crypto.X86_64.Event :=
  (observations (callerEnter 8#64 4) s ++ observations (forwardBitsliceArgs ++ [forwardBitsliceCall]) (encrypt4Enter s)) ++
    bitsliceEvents (encryptForwardEntry (encrypt4Enter s))

def encryptPrepareEvents (s : Cpu) : List Crypto.X86_64.Event :=
  ((encryptForwardEvents s ++ observations [mixResetIndex] (encrypt4Forward s)) ++ firstKeyEvents (encrypt4FirstKey s) 8) ++
    observations [startRound] (runFirstKey (encrypt4FirstKey s) 8)

def encryptRoundsEvents (s : Cpu) : Nat → List Crypto.X86_64.Event
  | 0 => []
  | n + 1 => encryptRoundsEvents s n ++ encryptRoundEvents (runEncryptRounds s n)

def encryptInverseEvents (s : Cpu) : List Crypto.X86_64.Event :=
  observations (inverseBitsliceArgs ++ [inverseBitsliceCall]) s ++ bitsliceEvents (encryptInverseEntry s)

def encrypt4Events (s : Cpu) : List Crypto.X86_64.Event :=
  (encryptPrepareEvents s ++ (encryptRoundsEvents (encrypt4AtRounds s) 10 ++ encryptInverseEvents (encrypt4Rounds s))) ++
    observations (returnCode 8#64 4) (encrypt4Inverse s)

attribute [local irreducible] executeBitslice executeEncryptRound runFirstKey

set_option maxRecDepth 8192 in
private theorem encrypt_forward_native (base : Val) (a : Authority) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = encryptPC base 0) (access : Encrypt4PrepareAccess base s)
    (perms : Encrypt4Permissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (encryptForwardEvents s) (encrypt4Forward s) ∧ (encryptForwardEvents s).length ≤ 379 ∧
      (encrypt4Forward s).rip = encryptPC base 0x23 ∧ (encrypt4Forward s).ms = none ∧
      (encrypt4Forward s).regs.get .rsp = encrypt4WorkTop s ∧
      (encrypt4Forward s).regs.get .rbx = s.regs.get .rdi ∧
      (encrypt4Forward s).regs.get .rbp = encrypt4Buffer s := by
  let opened := encrypt4Enter s
  let ready := encryptForwardEntry opened
  have openEq : opened = _ := caller_enter_execution s 8#64 4 live
  obtain ⟨status, cursor, regs, _⟩ := entered_caller_state s 8#64 4
  have active : opened.ms = none := (congrArg Cpu.ms openEq).trans (status.trans live)
  have next : opened.rip = encryptPC base 0xe := by
    rw [openEq, cursor, pc, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have openedReg (r : GPR) (kept : r ≠ .rsp) : opened.regs.get r = s.regs.get r := by
    rw [openEq, regs]
    exact Regs.get_set_ne _ _ _ _ kept.symm
  have sp : opened.regs.get .rsp = encrypt4WorkTop s := by
    rw [openEq, regs, Regs.get_set_same]
    rfl
  have before := fragment_observed encrypt4_fragments_checked.1 (pc.trans (encrypt_at base _))
    code entry (enter_data base a s live perms) (show (execute (callerEnter 8#64 4) s).ms = none from active)
  obtain ⟨call, schedule, data, arg, mode⟩ := encrypt_forward_call_effect base opened next active access.transpose
  obtain ⟨_, _, _, _, registers, _, running, _⟩ := forward_bitslice_arguments opened active
  have grants : DataGrants a (forwardBitsliceArgs ++ [forwardBitsliceCall]) opened :=
    direct_call_data _ _ _ _ running (by decide +kernel) (by decide +kernel)
      (registers .rsp (by decide) (by decide) (by decide) (by decide))
      (by change DataPermitted a ⟨true, encryptCallStack opened, 8⟩
          rw [transpose_call_slot s opened sp]
          exact perms.stackWrite 352 (by decide))
  have callCode : execute (forwardBitsliceArgs ++ [forwardBitsliceCall]) opened = ready := by
    rw [execute_append]
    rfl
  have called := fragment_observed encrypt4_fragments_checked.2.1 (next.trans (encrypt_at base _))
    (before.keeps_code entry code) entry grants (by rw [callCode]; exact call.live)
  rw [callCode] at called
  have front := before.append called
  have ptr : ready.regs.get .rdi = encrypt4Buffer s := arg.trans (openedReg _ (by decide))
  have returnTarget : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by
    rw [call.link]
    exact access.afterForward
  obtain ⟨ran, bodySize⟩ := bitslice_native_observed base a ready call.live call.pc access.bitslice.branches
    access.bitslice.literals access.bitslice.workspace returnTarget
    (transpose_permissions base a s opened ready sp call.stack ptr false mode perms) (front.keeps_code entry code) entry
  obtain ⟨_, ip, stack, _, _, _, _, alive, kept, _⟩ := bitslice_leaf_effect ready base call.live call.pc
    access.bitslice.branches access.bitslice.literals access.bitslice.workspace returnTarget
  change (bitsliceEvents (encryptForwardEntry (encrypt4Enter s))).length ≤ 367 at bodySize
  refine ⟨front.append ran, by
    simp only [encryptForwardEvents, List.length_append, observations_length,
      show (callerEnter 8#64 4).length = 7 from rfl, show (forwardBitsliceArgs ++ [forwardBitsliceCall]).length = 5 from rfl]
    omega,
    ip.trans call.link, alive, ?_,
    (kept .rbx (Or.inl rfl)).trans (schedule.trans (openedReg _ (by decide))),
    (kept .rbp (Or.inr rfl)).trans (data.trans (openedReg _ (by decide)))⟩
  rw [show (encrypt4Forward s).regs.get .rsp = _ from stack, call.stack, encryptCallStack, BitVec.sub_add_cancel, sp]

set_option maxRecDepth 8192 in
private theorem encrypt_prepare_native (base : Val) (a : Authority) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = encryptPC base 0) (access : Encrypt4PrepareAccess base s)
    (perms : Encrypt4Permissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (encryptPrepareEvents s) (encrypt4AtRounds s) ∧ (encryptPrepareEvents s).length ≤ 421 := by
  let packed := encrypt4Forward s
  let initial := encrypt4FirstKey s
  let ready := runFirstKey initial 8
  obtain ⟨before, headSize, cursor, running, _, key, ptr⟩ :=
    encrypt_forward_native base a s live pc access perms code entry
  obtain ⟨regs, _, resetLive, next⟩ := mix_reset_effect packed running
  have initialPC : initial.rip = encryptPC base 0x25 := by
    change (step mixResetIndex packed).rip = _
    rw [next, cursor, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have initialCount : initial.regs.get .rcx = 0#64 := by
    change (step mixResetIndex packed).regs.get .rcx = _
    rw [regs, Regs.get_set_same]
  have initialReg (r : GPR) (kept : r ≠ .rcx) : initial.regs.get r = packed.regs.get r := by
    change (step mixResetIndex packed).regs.get r = _
    rw [regs, Regs.get_set_ne _ _ _ _ kept.symm]
  have resetData : DataGrants a [mixResetIndex] packed := ⟨⟨[], rfl, by simp⟩, True.intro⟩
  have prepared := fragment_observed encrypt4_fragments_checked.2.2.1
    (cursor.trans (encrypt_at base _)) (before.keeps_code entry code) entry resetData
    (show (execute [mixResetIndex] packed).ms = none from resetLive)
  have front := before.append prepared
  have firstPerms : FirstKeyPermissions a initial := by
    constructor
    · intro i
      rw [laneAddress, initialReg .rbx (by decide), key]
      exact perms.keyRead _ (by have := i.isLt; omega)
    · intro i
      rw [laneAddress, initialReg .rbp (by decide), ptr]
      exact perms.dataRead _ (by have := i.isLt; omega)
    · intro i
      rw [laneAddress, initialReg .rbp (by decide), ptr]
      exact perms.dataWrite _ (by have := i.isLt; omega)
  obtain ⟨keyed, bodySize⟩ := first_key_loop_observed base a initial 8 (by decide) resetLive initialPC initialCount
    access.initialLoop access.firstKey firstPerms (front.keeps_code entry code) entry
  have past := front.append keyed
  have shape := first_key_progress base initial 8 (by decide) resetLive initialPC initialCount access.initialLoop access.firstKey
  have startData : DataGrants a [startRound] ready := ⟨⟨[], rfl, by simp⟩, True.intro⟩
  have started := fragment_observed encrypt4_fragments_checked.2.2.2.1
    (shape.pc.trans (encrypt_at base 0x35)) (past.keeps_code entry code) entry startData (first_round_index ready shape.live).2.1
  change (firstKeyEvents (encrypt4FirstKey s) 8).length = 40 at bodySize
  exact ⟨past.append started, by
    simp only [encryptPrepareEvents, List.length_append, observations_length, List.length_singleton, bodySize]
    omega⟩

set_option maxRecDepth 8192 in
private theorem encrypt_rounds_native (base : Val) (a : Authority) (s : Cpu)
    (first : s.regs.get .r12 = 1#64) (pc : s.rip = encryptPC base 0x3b) (live : s.ms = none)
    (targets : EncryptRoundTargets base) (access : ∀ r : Fin 10, EncryptRoundAccess base (runEncryptRounds s r.val))
    (apart : EncryptScheduleOutside s)
    (rights : ∀ r : Fin 10, EncryptRoundPermissions base a (runEncryptRounds s r.val))
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) (count : Nat) (bound : count ≤ 10) :
    CtrNativeRun base a s (encryptRoundsEvents s count) (runEncryptRounds s count) ∧
      (encryptRoundsEvents s count).length ≤ count * encryptRoundBudget := by
  induction count with
  | zero => exact ⟨.nil s, by simp [encryptRoundsEvents]⟩
  | succ n ih =>
    let round : Fin 10 := ⟨n, by omega⟩
    let prior := runEncryptRounds s n
    obtain ⟨began, prefixSize⟩ := ih (by omega)
    obtain ⟨_, _, _, index, active, cursor, _⟩ :=
      encrypt_rounds_effect base s first pc live targets access apart n (by omega)
    have onRound : prior.rip = encryptPC base 0x3b := by
      rw [cursor, if_pos (show n < 10 by omega)]
    obtain ⟨ran, suffixSize⟩ := encrypt_round_observed base a prior round active onRound index targets (access round)
      (rights round) (began.keeps_code entry code) entry
    change (encryptRoundEvents (runEncryptRounds s n)).length ≤ encryptRoundBudget at suffixSize
    exact ⟨began.append ran, by rw [encryptRoundsEvents, List.length_append, Nat.succ_mul]; omega⟩

set_option maxRecDepth 8192 in
private theorem encrypt_inverse_native (base : Val) (a : Authority) (s prior : Cpu)
    (live : prior.ms = none) (pc : prior.rip = encryptPC base 0x72)
    (sp : prior.regs.get .rsp = encrypt4WorkTop s) (data : prior.regs.get .rbp = encrypt4Buffer s)
    (access : EncryptBitsliceAccess base (encryptInverseEntry prior) true)
    (transpose : canonical (encryptBitslicePC base) = true) (next : canonical (encryptPC base 0x81) = true)
    (perms : Encrypt4Permissions base a s) (code : CtrCodeLoaded base prior) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a prior (encryptInverseEvents prior) (executeBitslice (encryptInverseEntry prior)) ∧
      (encryptInverseEvents prior).length ≤ 370 ∧
      (executeBitslice (encryptInverseEntry prior)).rip = encryptPC base 0x81 ∧
      (executeBitslice (encryptInverseEntry prior)).ms = none ∧
      (executeBitslice (encryptInverseEntry prior)).regs.get .rsp = encrypt4WorkTop s := by
  let ready := encryptInverseEntry prior
  obtain ⟨call, ptr, mode⟩ := encrypt_inverse_call_effect base prior pc live transpose
  obtain ⟨_, _, stack, _, running, _⟩ := inverse_bitslice_arguments prior live
  have grants : DataGrants a (inverseBitsliceArgs ++ [inverseBitsliceCall]) prior :=
    direct_call_data _ _ _ _ running (by decide +kernel) (by decide +kernel) stack
      (by change DataPermitted a ⟨true, encryptCallStack prior, 8⟩
          rw [transpose_call_slot s prior sp]
          exact perms.stackWrite 352 (by decide))
  have callCode : execute (inverseBitsliceArgs ++ [inverseBitsliceCall]) prior = ready := by
    rw [execute_append]
    rfl
  have called := fragment_observed encrypt4_fragments_checked.2.2.2.2.1
    (pc.trans (encrypt_at base _)) code entry grants (by rw [callCode]; exact call.live)
  rw [callCode] at called
  have returnTarget : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by rw [call.link]; exact next
  obtain ⟨ran, bodySize⟩ := bitslice_native_observed base a ready call.live call.pc access.branches access.literals access.workspace
    returnTarget (transpose_permissions base a s prior ready sp call.stack (ptr.trans data) true mode perms)
    (called.keeps_code entry code) entry
  obtain ⟨_, ip, afterSP, _, _, _, _, active, _⟩ :=
    bitslice_leaf_effect ready base call.live call.pc access.branches access.literals access.workspace returnTarget
  change (bitsliceEvents (encryptInverseEntry prior)).length ≤ 367 at bodySize
  refine ⟨called.append ran, by
    simp only [encryptInverseEvents, List.length_append, observations_length, show (inverseBitsliceArgs ++ [inverseBitsliceCall]).length = 3 from rfl]
    omega, ip.trans call.link, active, ?_⟩
  rw [afterSP, call.stack, encryptCallStack, BitVec.sub_add_cancel, sp]

attribute [local irreducible] runEncryptRounds encrypt4AtRounds

def encrypt4Budget : Nat := 799 + 10 * encryptRoundBudget

set_option maxRecDepth 8192 in
private theorem encrypt4_body_native (base : Val) (a : Authority) (s started : Cpu)
    (key : started.regs.get .rbx = s.regs.get .rdi) (ptr : started.regs.get .rbp = encrypt4Buffer s)
    (sp : started.regs.get .rsp = encrypt4WorkTop s) (first : started.regs.get .r12 = 1#64)
    (cursor : started.rip = encryptPC base 0x3b) (active : started.ms = none)
    (targets : EncryptRoundTargets base) (roundAccess : ∀ r : Fin 10, EncryptRoundAccess base (runEncryptRounds started r.val))
    (apart : ∀ (r : Fin 11) (i j : Fin 8),
      OutsideEncrypt4Work s (laneAddress (s.regs.get .rdi + BitVec.ofNat 64 (64 * r.val)) i + BitVec.ofNat 64 j.val))
    (inverse : EncryptBitsliceAccess base (encryptInverseEntry (runEncryptRounds started 10)) true)
    (transpose : canonical (encryptBitslicePC base) = true) (afterInverse : canonical (encryptPC base 0x81) = true)
    (perms : Encrypt4Permissions base a s) (code : CtrCodeLoaded base started) (entry : CtrCodeAuthority base a) :
    let closing := executeBitslice (encryptInverseEntry (runEncryptRounds started 10))
    let events := encryptRoundsEvents started 10 ++ encryptInverseEvents (runEncryptRounds started 10)
    CtrNativeRun base a started events closing ∧ events.length ≤ 370 + 10 * encryptRoundBudget ∧
      closing.rip = encryptPC base 0x81 ∧ closing.ms = none ∧ closing.regs.get .rsp = encrypt4WorkTop s := by
  have outside : EncryptScheduleOutside started := by
    intro r i j
    have limits := apart r i j
    unfold encryptScheduleAddress
    rw [show started.regs.get .rbx = _ from key]
    refine ⟨?_, ?_⟩
    · rw [show started.regs.get .rbp = _ from ptr]
      exact limits.buffer
    · rw [show started.regs.get .rsp = _ from sp]
      exact limits.stack
  have roundPerms (r : Fin 10) : EncryptRoundPermissions base a (runEncryptRounds started r.val) := by
    let prior := runEncryptRounds started r.val
    obtain ⟨_, saved, stack, idx, _, _, _⟩ :=
      encrypt_rounds_effect base started first cursor active targets roundAccess outside r.val (by omega)
    have priorKey : prior.regs.get .rbx = s.regs.get .rdi :=
      (saved .rbx (Or.inl rfl)).trans key
    have priorData : prior.regs.get .rbp = encrypt4Buffer s :=
      (saved .rbp (Or.inr (Or.inl rfl))).trans ptr
    have priorSP : prior.regs.get .rsp = encrypt4WorkTop s := stack.trans sp
    refine ⟨?_, ?_, ?_, ?_, ?_, perms.mix, perms.direction⟩
    · intro n size
      rw [priorSP]
      exact perms.stackRead n (by omega)
    · intro n size
      rw [priorSP]
      exact perms.stackWrite n (by omega)
    · intro n size
      rw [priorData]
      exact perms.dataRead n size
    · intro n size
      rw [priorData]
      exact perms.dataWrite n size
    · intro i
      rw [laneAddress, encryptMixKey, priorKey, show prior.regs.get .r12 = _ from idx, encrypt_key_index r,
        BitVec.add_assoc, ← BitVec.ofNat_add]
      exact perms.keyRead _ (by have := i.isLt; have := (Fin.ofNat 11 (r.val + 1)).isLt; omega)
  obtain ⟨computed, bodySize⟩ := encrypt_rounds_native base a started first cursor active targets roundAccess
    outside roundPerms code entry 10 (by decide)
  obtain ⟨_, kept, roundsSP, _, roundsLive, roundsPC, _⟩ :=
    encrypt_rounds_effect base started first cursor active targets roundAccess outside 10 (by decide)
  have atInverse : (runEncryptRounds started 10).rip = encryptPC base 0x72 := roundsPC
  have stack : (runEncryptRounds started 10).regs.get .rsp = encrypt4WorkTop s := roundsSP.trans sp
  have data : (runEncryptRounds started 10).regs.get .rbp = encrypt4Buffer s :=
    (kept .rbp (Or.inr (Or.inl rfl))).trans ptr
  have loaded := computed.keeps_code entry code
  dsimp only
  generalize runEncryptRounds started 10 = rounds at computed atInverse stack data roundsLive loaded inverse ⊢
  obtain ⟨transposed, inverseSize, closePC, closeLive, closeSP⟩ :=
    encrypt_inverse_native base a s rounds roundsLive atInverse stack data inverse transpose afterInverse perms loaded entry
  exact ⟨computed.append transposed, by rw [List.length_append]; omega, closePC, closeLive, closeSP⟩

private theorem encrypt4_return_native (base : Val) (a : Authority) (s closing : Cpu)
    (pc : closing.rip = encryptPC base 0x81) (live : closing.ms = none) (sp : closing.regs.get .rsp = encrypt4WorkTop s)
    (finalLive : (execute (returnCode 8#64 4) closing).ms = none)
    (perms : Encrypt4Permissions base a s) (code : CtrCodeLoaded base closing) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a closing (observations (returnCode 8#64 4) closing) (execute (returnCode 8#64 4) closing) :=
  fragment_observed encrypt4_fragments_checked.2.2.2.2.2 (pc.trans (encrypt_at base _)) code entry
    (leave_data base a s closing live sp perms) finalLive

set_option maxRecDepth 8192 in
theorem encrypt4_observed (base : Val) (a : Authority) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = encryptPC base 0) (access : Encrypt4Access base s)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (perms : Encrypt4Permissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (encrypt4Events s) (executeEncrypt4 s) ∧ (encrypt4Events s).length ≤ encrypt4Budget := by
  let started := encrypt4AtRounds s
  let closing := encrypt4Inverse s
  obtain ⟨began, headSize⟩ := encrypt_prepare_native base a s live pc access.prepare perms code entry
  obtain ⟨_, _, key, ptr, sp, first, cursor, active, _⟩ := encrypt4_prepare_effect base s live pc access.prepare
  obtain ⟨ran, bodySize, atReturn, returnLive, returnSP⟩ :=
    encrypt4_body_native base a s started key ptr sp first cursor active access.targets access.round
      (fun r i j => (access.prepare.scheduleOutside r i j).1) access.inverse access.prepare.transpose access.afterInverse
      perms (began.keeps_code entry code) entry
  have through : CtrNativeRun base a s
      (encryptPrepareEvents s ++ (encryptRoundsEvents started 10 ++ encryptInverseEvents (encrypt4Rounds s))) closing := by
    simpa only [closing, encrypt4Inverse, encrypt4Rounds, started] using began.append ran
  have finalLive : (execute (returnCode 8#64 4) closing).ms = none := (encrypt4_leaf_effect base s live pc access ret).2.2.2.1
  have ended := encrypt4_return_native base a s closing atReturn returnLive returnSP finalLive
    perms (through.keeps_code entry code) entry
  refine ⟨by simpa only [encrypt4Events, executeEncrypt4, started, closing] using through.append ended, ?_⟩
  change (encryptRoundsEvents (encrypt4AtRounds s) 10 ++ encryptInverseEvents (encrypt4Rounds s)).length ≤ _ at bodySize
  simp only [encrypt4Events, encrypt4Budget, List.length_append, observations_length,
    show (returnCode 8#64 4).length = 8 from rfl] at ⊢
  rw [List.length_append] at bodySize
  omega

theorem encrypt4_native (base : Val) (a : Authority) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = encryptPC base 0) (access : Encrypt4Access base s)
    (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (perms : Encrypt4Permissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (executeEncrypt4 s) ∧ events.length ≤ encrypt4Budget :=
  ⟨_, encrypt4_observed base a s live pc access ret perms code entry⟩

end Crypto.AES128CTR.X86_64
