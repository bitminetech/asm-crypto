import Proofs.AES128CTR.RISCV64EncryptTranspose
import Proofs.Poly1305.RISCV64CallerFrame

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave caller_enter_execution caller_enter_saved savedBase reservedStack)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords writeWords_outside)
open Crypto.ARM64.Imported (region_store_delta)

def encrypt4Enter (s : CPU) : CPU := Crypto.Poly1305.RISCV64.execute (callerEnter 0) s
def encrypt4Forward (s : CPU) : CPU := executeBitslice (encryptForwardEntry (encrypt4Enter s))
def encrypt4FirstKey (s : CPU) : CPU := mixKeyReset.step (encrypt4Forward s)
def encrypt4AtRounds (s : CPU) : CPU := encryptRoundStart.step (runKeyLoop (encrypt4FirstKey s) true 8)

def encrypt4Buffer (s : CPU) : BitVec 64 := s.reg 11#5
def encrypt4Keys (s : CPU) (i : Fin 11) : Planes 64 :=
  readPlanesAt s (s.reg 10#5 + BitVec.ofNat 64 (64 * i.val))

def encryptSavedMemory (s : CPU) : Crypto.RISCV64.Memory :=
  writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

structure OutsideEncrypt4Work (s : CPU) (p : BitVec 64) : Prop where
  buffer : 64 ≤ (p - encrypt4Buffer s).toNat
  stack : 320 ≤ (p - (savedBase s - 320#64)).toNat

structure Encrypt4PrepareAccess (s : CPU) : Prop where
  bitslice : BitsliceLeafSeparation (encryptForwardEntry (encrypt4Enter s))
  direction : let ready := encryptForwardEntry (encrypt4Enter s)
    ready.mem.read64 (ready.reg 11#5) = 0#64
  firstKey : MixKeySeparation (encrypt4FirstKey s) true
  bufferOutsideSaves : ∀ i j : Fin 8,
    104 ≤ (mixLaneAddress (encrypt4Buffer s) i + BitVec.ofNat 64 j.val - savedBase s).toNat
  scheduleOutside : ∀ (r : Fin 11) (i j : Fin 8),
    let p := mixLaneAddress (s.reg 10#5 + BitVec.ofNat 64 (64 * r.val)) i + BitVec.ofNat 64 j.val
    OutsideEncrypt4Work s p ∧ 104 ≤ (p - savedBase s).toNat

set_option maxRecDepth 8192 in
theorem encrypt4_frame_code_bound :
    (encrypt4Instructions.take 14).mapM decodeChunk = some ((callerEnter 0).map Op.core) ∧
    (encrypt4Instructions.drop 50).mapM decodeChunk = some ((callerLeave 0).map Op.core) := by
  decide +kernel

theorem encrypt_saved_outside (s : CPU) (p : BitVec 64) (away : 104 ≤ (p - savedBase s).toNat) :
    (encryptSavedMemory s).cells p = s.mem.cells p := writeWords_outside _ _ _ _ _ away

theorem nested_transpose_distance (sp p : BitVec 64) (apart : 320 ≤ (p - (sp - 320#64)).toNat) :
    16 ≤ (p - (sp - 16#64)).toNat := by
  have location : sp - 16#64 = (sp - 320#64) + BitVec.ofNat 64 304 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [location]
  exact region_store_delta _ _ _ _ _ (by decide) apart

attribute [local irreducible] executeBitslice encryptForwardEntry runKeyLoop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem encrypt4_prepare_effect (base : BitVec 64) (s : CPU) (pc : s.pc = encryptPC base 0)
    (aligned : base.toNat % 2 = 0) (access : Encrypt4PrepareAccess s) :
    let out := encrypt4AtRounds s
    readPlanesAt out (encrypt4Buffer s) = xorPlanes (bitslice (readPlanesAt s (encrypt4Buffer s))) (encrypt4Keys s 0) ∧
    readSchedule out = encrypt4Keys s ∧
    encryptScheduleRegister out = s.reg 10#5 ∧ encryptDataRegister out = encrypt4Buffer s ∧
    out.reg 2#5 = savedBase s ∧ encryptRoundRegister out = 1#64 ∧ out.pc = encryptPC base 0x54 ∧
    (∀ p, OutsideEncrypt4Work s p → out.mem.cells p = (encryptSavedMemory s).cells p) := by
  let opened := encrypt4Enter s
  let entry := encryptForwardEntry opened
  let packed := encrypt4Forward s
  let initial := encrypt4FirstKey s
  let finished := runKeyLoop initial true 8
  let ready := encrypt4AtRounds s
  obtain ⟨enterRegs, enterPC, enterMem⟩ := caller_enter_execution s 0
  have prologue (r : Reg) : opened.reg r = (s.put 2#5 (savedBase s)).reg r := by
    unfold Crypto.RISCV64.CPU.reg
    rw [show opened.regs = _ from enterRegs]
    rfl
  have key : opened.reg 10#5 = s.reg 10#5 := by
    rw [prologue]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have data : opened.reg 11#5 = encrypt4Buffer s := by
    rw [prologue, encrypt4Buffer]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have stack : opened.reg 2#5 = savedBase s := by
    rw [prologue]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have atCall : opened.pc = encryptPC base 0x1c := by
    rw [show opened.pc = _ from enterPC, pc]
    exact encrypt_pc_plus base 0 28
  have atLeaf := encrypt_forward_call_effect base opened atCall
  have ret := encrypt_return_even base 0x2e aligned (by decide)
  obtain ⟨value, forwardSP, forwardKey, forwardData, forwardPC, forwardFrame⟩ :=
    encrypt_bitslice_call_effect opened entry (opened.reg 11#5) (opened.reg 10#5)
      (encryptPC base 0x2e) (base + BitVec.ofNat 64 bitsliceOffset) false atLeaf access.direction access.bitslice ret
  have reset : initial = (packed.advance 2).put 5#5 0#64 := mix_key_reset_effect packed
  have resetRegister (r : Reg) (keep : r ≠ 5#5) : initial.reg r = packed.reg r := by
    rw [reset, Crypto.RISCV64.reg_put, if_neg keep, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  have inputKey : initial.reg 9#5 = s.reg 10#5 :=
    (resetRegister _ (by decide)).trans (forwardKey.trans key)
  have inputData : initial.reg 18#5 = encrypt4Buffer s :=
    (resetRegister _ (by decide)).trans (forwardData.trans data)
  have inputStack : initial.reg 2#5 = savedBase s :=
    (resetRegister _ (by decide)).trans (forwardSP.trans stack)
  have initialIndex : initial.reg 5#5 = 0#64 := by
    rw [reset]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  have running := key_loop_effect initial true 8 (by decide) initialIndex access.firstKey
  have firstPC : finished.pc = encryptPC base 0x52 := by
    rw [show finished.pc = initial.pc + 34#64 from running.pc, reset]
    change packed.pc + 2#64 + 34#64 = _
    rw [show packed.pc = _ from forwardPC, BitVec.add_assoc]
    exact encrypt_pc_plus base 0x2e 36
  have beginRounds : ready = (finished.advance 2).put 19#5 1#64 := encrypt_round_start_effect finished
  have startMem : ready.mem = finished.mem := by rw [beginRounds]; rfl
  have roundArgs (r : Reg) (other : r ≠ 19#5) (keep : mixKeyRegisters r) :
      ready.reg r = initial.reg r := by
    rw [beginRounds, Crypto.RISCV64.reg_put, if_neg other, Crypto.RISCV64.reg_advance]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · exact running.regs r keep
  have roundData : encryptDataRegister ready = encrypt4Buffer s :=
    (roundArgs _ (by decide) (by unfold mixKeyRegisters; decide)).trans inputData
  have roundKey : encryptScheduleRegister ready = s.reg 10#5 :=
    (roundArgs _ (by decide) (by unfold mixKeyRegisters; decide)).trans inputKey
  have frame (p : BitVec 64) (away : OutsideEncrypt4Work s p) :
      ready.mem.cells p = (encryptSavedMemory s).cells p := by
    have dataAway : 64 ≤ (p - initial.reg 18#5).toNat := by rw [inputData]; exact away.buffer
    have stackAway : 16 ≤ (p - leafStack opened).toNat := by
      rw [leafStack, stack]
      exact nested_transpose_distance _ _ away.stack
    rw [startMem]
    change finished.mem.cells p = _
    exact (running.outside p dataAway).trans
      ((forwardFrame p (by rw [data]; exact away.buffer) stackAway).trans
        (congrArg (fun m : Crypto.RISCV64.Memory => m.cells p) enterMem))
  have schedule : readSchedule ready = encrypt4Keys s := by
    funext r i
    unfold readSchedule scheduleAddress encrypt4Keys readPlanesAt
    rw [roundKey]
    apply read64_eq_of_cells
    intro j
    obtain ⟨away, saved⟩ := access.scheduleOutside r i j
    exact (frame _ away).trans (encrypt_saved_outside s _ saved)
  refine ⟨?_, schedule, roundKey, roundData, ?_, ?_, ?_, frame⟩
  · have savedInput : readPlanesAt opened (encrypt4Buffer s) = readPlanesAt s (encrypt4Buffer s) := by
      funext i
      unfold readPlanesAt
      rw [show opened.mem = encryptSavedMemory s from enterMem]
      apply read64_eq_of_cells
      intro j
      exact encrypt_saved_outside s _ (access.bufferOutsideSaves i j)
    have transposed : readPlanesAt packed (encrypt4Buffer s) = bitslice (readPlanesAt s (encrypt4Buffer s)) := by
      have result : readPlanesAt packed (opened.reg 11#5) = bitslice (readPlanesAt opened (opened.reg 11#5)) := value
      rw [data, savedInput] at result
      exact result
    have dataInput : mixPlanes initial 18#5 = bitslice (readPlanesAt s (encrypt4Buffer s)) := by
      unfold mixPlanes
      rw [inputData, show initial.mem = packed.mem by rw [reset]; rfl]
      exact transposed
    have keyInput : mixPlanes initial 9#5 = encrypt4Keys s 0 := by
      funext i
      unfold mixPlanes encrypt4Keys readPlanesAt
      rw [inputKey, show BitVec.ofNat 64 (64 * (0 : Fin 11).val) = 0#64 from rfl, BitVec.add_zero]
      apply read64_eq_of_cells
      intro j
      obtain ⟨away, saved⟩ := access.scheduleOutside 0 i j
      rw [show initial.mem = packed.mem by rw [reset]; rfl]
      have stable := forwardFrame (mixLaneAddress (s.reg 10#5) i + BitVec.ofNat 64 j.val)
      rw [data] at stable
      exact (stable (by simpa using away.buffer)
        (by rw [leafStack, stack]; exact nested_transpose_distance _ _ (by simpa using away.stack))).trans
          ((congrArg (fun m : Crypto.RISCV64.Memory => m.cells _) enterMem).trans
            (encrypt_saved_outside s _ (by simpa using saved)))
    have arg : finished.reg 18#5 = encrypt4Buffer s :=
      (running.regs _ (by unfold mixKeyRegisters; decide)).trans inputData
    have result : readPlanesAt ready (encrypt4Buffer s) = mixPlanes finished 18#5 := by
      unfold readPlanesAt mixPlanes
      rw [startMem, arg]
    rw [result]
    funext i
    rw [show mixPlanes finished 18#5 i = _ from running.data i, if_pos i.isLt]
    change xorPlanes (mixPlanes initial 18#5) (mixPlanes initial 9#5) i = _
    rw [dataInput, keyInput]
  · exact (roundArgs _ (by decide) (by unfold mixKeyRegisters; decide)).trans inputStack
  · change ready.reg 19#5 = _
    rw [beginRounds]
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put]
  · change ready.pc = _
    rw [show ready.pc = finished.pc + 2#64 from congrArg CPU.pc beginRounds, firstPC]
    exact encrypt_pc_plus base 0x52 2

end Crypto.AES128CTR.RISCV64
