import Proofs.Ed25519FePow.X86Boundary
import Proofs.Ed25519FePow.ExponentWords
import Proofs.Ed25519PublicKey.X86CallerPointSnapshotReference

namespace Crypto.Ed25519.FePow.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Ed25519.PublicKey.X86_64
  (ReadingCopy SnapshotSourceDisjoint fieldAt fieldAt_agrees fieldAt_fourWords powerAccumulator powerInit
    powerInit_keepsInput powerInit_memory snapshotWords_keepsRegister snapshotWords_word)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open Crypto.Poly1305.X86_64 (callerStack enteredCaller caller_enter_execution entered_caller_state move_effect move)
open EthLib.Base.ByteOrder (ofLE)

structure InputApart (s : Cpu) : Prop where
  saved : ∀ i : Fin 32, 48 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i.val - savedBase s).toNat
  locals : ∀ i : Fin 32, 32 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i.val - callerStack s 72#64).toNat

structure EntryValues (s : Cpu) : Prop where
  table : (powerEntered s).regs.get .r13 = s.regs.get .rsi
  target : (powerEntered s).regs.get .rbx = s.regs.get .rdx
  input : fieldAt (powerEntered s) ((powerEntered s).regs.get .rsp) = fieldAt s (s.regs.get .rdi)
  one : ofLE (powerAccumulator (powerEntered s)) = 1

private theorem argument_moves (s : Cpu) (live : s.ms = none) :
    let out := run [move .rbx .rdx, move .r13 .rsi] s
    out.regs = (s.regs.set .rbx (s.regs.get .rdx)).set .r13 (s.regs.get .rsi) ∧
      out.mem = s.mem ∧ out.ms = none := by
  let mid := step (move .rbx .rdx) s
  have first := move_effect s .rbx .rdx live
  have working : mid.ms = none := (congrArg Cpu.ms first).trans live
  have second := move_effect mid .r13 .rsi working
  change (step (move .r13 .rsi) mid).regs = _ ∧ (step (move .r13 .rsi) mid).mem = _ ∧
    (step (move .r13 .rsi) mid).ms = _
  rw [second, show mid = _ from first, Regs.get_set_ne _ _ _ _ (by decide)]
  exact ⟨rfl, rfl, live⟩

private theorem snapshot_value (s : Cpu) (live : (powerSnapshotStart s).ms = none)
    (apart : SnapshotSourceDisjoint (powerSnapshotStart s) .rdi 0 4) :
    fieldAt (powerSnapshot s) ((powerSnapshotStart s).regs.get .rsp) =
      fieldAt (powerSnapshotStart s) ((powerSnapshotStart s).regs.get .rdi) := by
  let before := powerSnapshotStart s
  let p := before.regs.get .rsp
  let a := before.regs.get .rdi
  have word (i : Fin 4) : (powerSnapshot s).mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) =
      before.mem.readSize .q (a + BitVec.ofNat 64 (8 * i.val)) := by
    have read := snapshotWords_word before .rdi 0 4 live (by decide) apart (by decide) i
    change (powerSnapshot s).mem.readSize .q (p + 0#64 + BitVec.ofNat 64 (8 * i.val)) = _ at read
    rwa [BitVec.add_zero] at read
  have low : (powerSnapshot s).mem.readSize .q p = before.mem.readSize .q a := by
    have read := word ⟨0, by decide⟩
    change (powerSnapshot s).mem.readSize .q (p + 0#64) = before.mem.readSize .q (a + 0#64) at read
    simpa only [BitVec.add_zero] using read
  exact fieldAt_fourWords _ _ _ _ low (word 1) (word 2) (word 3)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem setup_from_caller (s : Cpu) (live : s.ms = none) (apart : InputApart s) : EntryValues s := by
  have shape : powerSaved s = enteredCaller s 72#64 4 := caller_enter_execution s 72#64 4 live
  have status := entered_caller_state s 72#64 4
  have savedLive : (powerSaved s).ms = none := by rw [shape]; exact status.1.trans live
  have savedReg (r : GPR) (held : r ≠ .rsp) : (powerSaved s).regs.get r = s.regs.get r := by
    rw [shape, status.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm held)]
  have savedSP : (powerSaved s).regs.get .rsp = callerStack s 72#64 := by
    rw [shape, status.2.2.1, Regs.get_set_same]
  have moves : let out := powerSnapshotStart s
      out.regs = ((powerSaved s).regs.set .rbx ((powerSaved s).regs.get .rdx)).set
        .r13 ((powerSaved s).regs.get .rsi) ∧ out.mem = (powerSaved s).mem ∧ out.ms = none :=
    argument_moves _ savedLive
  have ptrSP : (powerSnapshotStart s).regs.get .rsp = callerStack s 72#64 := by
    rw [moves.1, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide), savedSP]
  have ptrInput : (powerSnapshotStart s).regs.get .rdi = s.regs.get .rdi := by
    rw [moves.1, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide), savedReg .rdi (by decide)]
  have ptrExponent : (powerSnapshotStart s).regs.get .r13 = s.regs.get .rsi := by
    rw [moves.1, Regs.get_set_same, savedReg .rsi (by decide)]
  have ptrResult : (powerSnapshotStart s).regs.get .rbx = s.regs.get .rdx := by
    rw [moves.1, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, savedReg .rdx (by decide)]
  have original : fieldAt (powerSnapshotStart s) (s.regs.get .rdi) = fieldAt s (s.regs.get .rdi) := by
    have mem : (powerSnapshotStart s).mem = (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem := by
      rw [moves.2.1, shape, status.2.2.2, frame_saved_memory]
    apply fieldAt_agrees
    intro i
    apply congrArg (fun b : BitVec 8 => some (none, b))
    rw [mem]
    exact frame_saved_outside .entry s _ (apart.saved i)
  have copyAccess : SnapshotSourceDisjoint (powerSnapshotStart s) .rdi 0 4 := by
    intro i j
    rw [ptrInput, ptrSP, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    exact le_trans (by have := i.isLt; omega) (apart.locals ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩)
  have copyRegs (r : GPR) (held : r ≠ .rax) :=
    snapshotWords_keepsRegister (powerSnapshotStart s) .rdi 0 moves.2.2 r held 4
  have copyLive : (powerSnapshot s).ms = none := (copyRegs .rsp (by decide)).2
  have rest := powerInit_memory (powerSnapshot s) copyLive
  have value := snapshot_value s moves.2.2 copyAccess
  refine ⟨?_, ?_, ?_, setup_initial s copyLive⟩
  · rw [setup_code, rest.2 .r13 (by decide)]
    exact (copyRegs .r13 (by decide)).1.trans ptrExponent
  · rw [setup_code, rest.2 .rbx (by decide)]
    exact (copyRegs .rbx (by decide)).1.trans ptrResult
  · rw [setup_code, rest.2 .rsp (by decide), powerInit_keepsInput _ copyLive,
      show (powerSnapshot s).regs.get .rsp = _ from (copyRegs .rsp (by decide)).1, value, ptrInput]
    exact original

theorem exponent_read (s : Cpu) (p : Val) (i : Fin 4) :
    s.mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) = exponentWord (ofLE (fieldAt s p)) i.val := by
  unfold fieldAt
  rw [exponent_word_eq]
  obtain ⟨i, bound⟩ := i
  interval_cases i <;> simp [exponentLimb, Crypto.X25519.Add.X86_64.memoryWords]

theorem returned_reference (base : Val) (authority : Authority) (s : Cpu)
    (fits : ofLE (fieldAt s (s.regs.get .rsi)) < 2 ^ 255)
    (rounds : RoundInputs base authority (powerEntered s) (fieldAt s (s.regs.get .rdi))
      (ofLE (fieldAt s (s.regs.get .rsi))))
    (copy : ReadingCopy (powerFinished base s) 32 4)
    (destination : (powerFinished base s).regs.get .rbx = s.regs.get .rdx)
    (resultLive : (powerFinished base s).ms = none)
    (copyLive : (powerCopied (powerFinished base s)).ms = none)
    (target : let st := powerStatus (powerFinished base s)
      canonical (st.mem.readSize .q (st.regs.get .rsp + 72#64 + 48#64)) = true) :
    RepresentsPower (fieldAt s (s.regs.get .rdi)) (fieldAt s (s.regs.get .rsi))
      (fieldAt (powerReturned (powerFinished base s)) (s.regs.get .rdx)) ∧
      (powerReturned (powerFinished base s)).regs.get .rax = 0#64 := by
  have math := full_result base authority (powerEntered s) _ _ fits rounds
  have result := return_value (powerFinished base s) resultLive copy copyLive target
  refine ⟨?_, result.2⟩
  rw [← destination, result.1]
  exact math

end Crypto.Ed25519.FePow.X86_64
