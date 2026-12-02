import Proofs.AES128CTR.X86EncryptTranspose
import Proofs.AES128CTR.X86EncryptRounds
import Proofs.AES128CTR.X86EncryptFirstKey
import Proofs.Poly1305.X86CallerFrame

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter callerStack caller_enter_execution entered_caller_state)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory savedBase frame_saved_memory frame_saved_outside)

def encrypt4Enter (s : Cpu) : Cpu := execute (callerEnter 8#64 4) s
def encrypt4Forward (s : Cpu) : Cpu := executeBitslice (encryptForwardEntry (encrypt4Enter s))
def encrypt4FirstKey (s : Cpu) : Cpu := step mixResetIndex (encrypt4Forward s)
def encrypt4AtRounds (s : Cpu) : Cpu := step startRound (runFirstKey (encrypt4FirstKey s) 8)

def encrypt4Buffer (s : Cpu) : Val := s.regs.get .rsi
def encrypt4Keys (s : Cpu) (i : Fin 11) : Planes 64 :=
  encryptReadPlanes s (s.regs.get .rdi + BitVec.ofNat 64 (64 * i.val))

def encrypt4WorkTop (s : Cpu) : Val := callerStack s 8#64

structure OutsideEncrypt4Work (s : Cpu) (p : Val) : Prop where
  buffer : 64 ≤ (p - encrypt4Buffer s).toNat
  stack : 360 ≤ (p - (encrypt4WorkTop s - 360#64)).toNat

structure Encrypt4PrepareAccess (base : Val) (s : Cpu) : Prop where
  bitslice : EncryptBitsliceAccess base (encryptForwardEntry (encrypt4Enter s))
  firstKey : FirstKeySeparation (encrypt4FirstKey s)
  transpose : canonical (encryptBitslicePC base) = true
  afterForward : canonical (encryptPC base 0x1e) = true
  initialLoop : canonical (encryptPC base 0x20) = true
  bufferOutsidePushes : ∀ (i j : Fin 8),
    48 ≤ (laneAddress (encrypt4Buffer s) i + BitVec.ofNat 64 j.val - savedBase s).toNat
  bufferOutsideForwardLink : ∀ (i j : Fin 8),
    8 ≤ (laneAddress (encrypt4Buffer s) i + BitVec.ofNat 64 j.val - encryptCallStack (encrypt4Enter s)).toNat
  scheduleOutside : ∀ (r : Fin 11) (i j : Fin 8),
    let p := laneAddress (s.regs.get .rdi + BitVec.ofNat 64 (64 * r.val)) i + BitVec.ofNat 64 j.val
    OutsideEncrypt4Work s p ∧ 48 ≤ (p - savedBase s).toNat

set_option maxRecDepth 8192 in
theorem encrypt4_frame_code_bound :
    (encrypt4Instructions.take 7).mapM decodeChunk = some (callerEnter 8#64 4) ∧
    (encrypt4Instructions.drop 35).mapM decodeChunk = some (returnCode 8#64 4) := by
  decide +kernel

theorem encrypt4_pushes_outside (s : Cpu) (p : Val) (away : 48 ≤ (p - savedBase s).toNat) :
    (pushedMemory s 6).read p = s.mem.read p := by
  rw [← frame_saved_memory .entry s]
  exact frame_saved_outside .entry s p away

theorem nested_transpose_distance (sp p : Val) (apart : 360 ≤ (p - (sp - 360#64)).toNat) :
    40 ≤ (p - (sp - 40#64)).toNat := by
  have top : sp - 40#64 = (sp - 360#64) + BitVec.ofNat 64 320 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rw [top]
  exact Crypto.ARM64.Imported.region_store_delta _ _ _ _ _ (by decide) apart

attribute [local irreducible] execute executeBitslice encryptForwardEntry runFirstKey bitslice

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
theorem encrypt4_prepare_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = encryptPC base 0)
    (access : Encrypt4PrepareAccess base s) :
    let out := encrypt4AtRounds s
    encryptReadPlanes out (encrypt4Buffer s) = xorPlanes (bitslice (encryptReadPlanes s (encrypt4Buffer s))) (encrypt4Keys s 0) ∧
    encryptSchedule out = encrypt4Keys s ∧
    out.regs.get .rbx = s.regs.get .rdi ∧ out.regs.get .rbp = encrypt4Buffer s ∧
    out.regs.get .rsp = encrypt4WorkTop s ∧ out.regs.get .r12 = 1#64 ∧
    out.rip = encryptPC base 0x36 ∧ out.ms = none ∧
    (∀ p, OutsideEncrypt4Work s p → out.mem.read p = (pushedMemory s 6).read p) := by
  let opened := encrypt4Enter s
  let entry := encryptForwardEntry opened
  let packed := encrypt4Forward s
  let initial := encrypt4FirstKey s
  let finished := runFirstKey initial 8
  let ready := encrypt4AtRounds s
  have prologue : opened = _ := caller_enter_execution s 8#64 4 live
  obtain ⟨state, cursor, regs, memory⟩ := entered_caller_state s 8#64 4
  have entered : opened.ms = none := (congrArg Cpu.ms prologue).trans (state.trans live)
  have atForward : opened.rip = encryptPC base 0xe := by
    rw [prologue, cursor, pc, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have entryMem : opened.mem = pushedMemory s 6 := (congrArg Cpu.mem prologue).trans memory
  have entryReg (r : GPR) (away : r ≠ .rsp) : opened.regs.get r = s.regs.get r := by
    rw [prologue, regs]
    exact Regs.get_set_ne _ _ _ _ away.symm
  have entrySP : opened.regs.get .rsp = encrypt4WorkTop s := by rw [prologue, regs, Regs.get_set_same]; rfl
  obtain ⟨call, baseKey, baseData, arg, mode⟩ := encrypt_forward_call_effect base opened atForward entered access.transpose
  have ptr : entry.regs.get .rdi = encrypt4Buffer s := arg.trans (entryReg _ (by decide))
  have zero : entry.regs.get .rsi = (if false then 1#64 else 0#64) := mode
  obtain ⟨transposed, afterForward, forwardSP, active, surviving, transposeFrame⟩ :=
    encrypt_bitslice_call base opened entry (encrypt4Buffer s) (encryptPC base 0x1e) false call ptr zero access.bitslice
      access.afterForward access.bufferOutsideForwardLink
  have preservedKey : packed.regs.get .rbx = s.regs.get .rdi :=
    (surviving .rbx (Or.inl rfl)).trans (baseKey.trans (entryReg _ (by decide)))
  have preservedBuffer : packed.regs.get .rbp = encrypt4Buffer s :=
    (surviving .rbp (Or.inr rfl)).trans (baseData.trans (entryReg _ (by decide)))
  obtain ⟨resetRegs, resetMem, resetLive, resetPC⟩ := mix_reset_effect packed active
  have toLoop : initial.rip = encryptPC base 0x20 := by
    change (step mixResetIndex packed).rip = _
    rw [resetPC, show packed.rip = _ from afterForward, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have loopReg (r : GPR) (stay : r ≠ .rcx) : initial.regs.get r = packed.regs.get r := by
    change (step mixResetIndex packed).regs.get r = _
    rw [resetRegs]
    exact Regs.get_set_ne _ _ _ _ stay.symm
  have data : initial.regs.get .rbp = encrypt4Buffer s := (loopReg _ (by decide)).trans preservedBuffer
  have key : initial.regs.get .rbx = s.regs.get .rdi := (loopReg _ (by decide)).trans preservedKey
  have count : initial.regs.get .rcx = 0#64 := by change (step mixResetIndex packed).regs.get .rcx = _; rw [resetRegs, Regs.get_set_same]
  have initialMem : initial.mem = packed.mem := resetMem
  have first := first_key_progress base initial 8 (by decide) resetLive toLoop count access.initialLoop access.firstKey
  obtain ⟨startRegs, startLive, startMem, startPC⟩ := first_round_index finished first.live
  have afterReg (r : GPR) (a : r ≠ .rax) (b : r ≠ .rcx) (c : r ≠ .r12) :
      ready.regs.get r = initial.regs.get r := by
    change (step startRound finished).regs.get r = _
    rw [startRegs, Regs.get_set_ne _ _ _ _ c.symm]
    exact first.regs r a b
  have afterKey := (afterReg .rbx (by decide) (by decide) (by decide)).trans key
  have afterData := (afterReg .rbp (by decide) (by decide) (by decide)).trans data
  have frame (p : Val) (outside : OutsideEncrypt4Work s p) : ready.mem.read p = (pushedMemory s 6).read p := by
    have after : EncryptTransposeFootprint opened (encrypt4Buffer s) p :=
      ⟨outside.buffer, by rw [entrySP]; exact nested_transpose_distance _ _ outside.stack⟩
    rw [show ready.mem = finished.mem from startMem]
    exact (first.frame p (by rw [data]; exact outside.buffer)).trans
      ((congrArg (fun m : Mem => m.read p) initialMem).trans
        ((transposeFrame p after).trans (congrArg (fun m : Mem => m.read p) entryMem)))
  have schedule : encryptSchedule ready = encrypt4Keys s := by
    funext r i
    unfold encryptSchedule encryptScheduleAddress encrypt4Keys encryptReadPlanes
    rw [afterKey]
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    obtain ⟨away, pushed⟩ := access.scheduleOutside r i ⟨j, fits⟩
    exact (frame _ away).trans (encrypt4_pushes_outside s _ pushed)
  refine ⟨?_, schedule, afterKey, afterData, ?_, ?_, ?_, startLive, frame⟩
  · have originalData : encryptReadPlanes opened (encrypt4Buffer s) = encryptReadPlanes s (encrypt4Buffer s) := by
      funext i
      unfold encryptReadPlanes
      rw [entryMem]
      apply Mem.readN_congr _ _ _ 8
      intro j fits
      exact encrypt4_pushes_outside s _ (access.bufferOutsidePushes i ⟨j, fits⟩)
    have initialData : readMixPlanes initial .rbp = bitslice (encryptReadPlanes s (encrypt4Buffer s)) := by
      unfold readMixPlanes
      rw [data, initialMem]
      change encryptReadPlanes packed (encrypt4Buffer s) = _
      have observed : encryptReadPlanes packed (encrypt4Buffer s) =
          bitslice (encryptReadPlanes opened (encrypt4Buffer s)) := transposed
      rw [observed, originalData]
    have firstKey : readMixPlanes initial .rbx = encrypt4Keys s 0 := by
      have read : readMixPlanes finished .rbx = encrypt4Keys s 0 := by
        unfold readMixPlanes
        rw [first.regs .rbx (by decide) (by decide), key]
        have proof := congrFun schedule 0
        unfold encryptSchedule encryptScheduleAddress at proof
        rw [afterKey] at proof
        change encryptReadPlanes ready (s.regs.get .rdi + 0#64) = _ at proof
        rw [BitVec.add_zero] at proof
        unfold encryptReadPlanes at proof
        rwa [show ready.mem = finished.mem from startMem] at proof
      exact first.schedule.symm.trans read
    have same : encryptReadPlanes ready (encrypt4Buffer s) = readMixPlanes finished .rbp := by
      unfold encryptReadPlanes readMixPlanes
      rw [show ready.mem = finished.mem from startMem, first.regs .rbp (by decide) (by decide), data]
    rw [same]
    funext i
    rw [first.data i, if_pos i.isLt, initialData, firstKey]
    exact (show _ = xorPlanes (bitslice (encryptReadPlanes s (encrypt4Buffer s))) (encrypt4Keys s 0) i from rfl)
  · exact (afterReg .rsp (by decide) (by decide) (by decide)).trans
      ((loopReg .rsp (by decide)).trans (forwardSP.trans entrySP))
  · change (step startRound finished).regs.get .r12 = _
    rw [startRegs, Regs.get_set_same]
  · change (step startRound finished).rip = _
    rw [startPC, show finished.rip = encryptPC base 0x30 from first.pc, encryptPC, encryptPC, BitVec.add_assoc]
    rfl

end Crypto.AES128CTR.X86_64
