import Proofs.AES128CTR.ARM64SubWord

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.Poly1305.ARM64 (run_append)

def expansionCursor (r : Nat) : Bool := decide (20 ≤ r ∧ r ≤ 22)

private theorem saved_cursor (r : BitVec 5) (cursor : expansionCursor r.toNat = true) : nativeSaved r.toNat = true := by
  have bound : 20 ≤ r.toNat ∧ r.toNat ≤ 22 := of_decide_eq_true cursor
  exact decide_eq_true (show 18 ≤ r.toNat ∧ r.toNat ≤ 30 by omega)

private theorem call_expansion_frame (s : Arm64.State) (disp : BitVec 64) :
    RegisterFrame expansionCursor s (runDecoded [.bl disp] s) := by
  rw [call_step]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r saved
  have bound : 20 ≤ r.toNat ∧ r.toNat ≤ 22 := of_decide_eq_true saved
  have different : r ≠ 30#5 := by
    intro h
    subst r
    exact (by decide : ¬(20 ≤ (30#5).toNat ∧ (30#5).toNat ≤ 22)) bound
  have general : r ≠ 31#5 := by
    intro h
    subst r
    exact (by decide : ¬(20 ≤ (31#5).toNat ∧ (31#5).toNat ≤ 22)) bound
  simp (config := {decide := true}) [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.lr, different, general]

private theorem bitslice_entry_frame (s : Arm64.State) (mode : BitVec 16) (disp : BitVec 64) :
    RegisterFrame expansionCursor s (subWordBitsliceEntry s mode disp) := by
  unfold subWordBitsliceEntry
  rw [run_append]
  exact (decoded_register_frame _ _ _ rfl).trans (call_expansion_frame _ _)

private theorem sbox_entry_frame (s : Arm64.State) :
    RegisterFrame expansionCursor s (subWordSboxEntry s) := by
  change RegisterFrame expansionCursor s (runDecoded [.bl 0x580#64] (runDecoded [subWordSboxArgument] s))
  exact (decoded_register_frame _ _ _ (by decide +kernel)).trans (call_expansion_frame _ _)

private theorem narrow_frame {s out : Arm64.State} (h : RegisterFrame nativeSaved s out) :
    RegisterFrame expansionCursor s out :=
  ⟨fun r safe => h.regs r (saved_cursor r safe), h.vectors, h.fpsr, h.threadPointer⟩

theorem subword_cursor_frame (s : Arm64.State) (access : SubWordAccess s) :
    RegisterFrame expansionCursor s (executeSubWord s) := by
  let forward := subWordForward s
  let middle := subWordMiddle s
  have first : RegisterFrame expansionCursor s forward :=
    (bitslice_entry_frame s 0 0x248#64).trans (narrow_frame (bitslice_register_frame _))
  have second : RegisterFrame expansionCursor forward middle :=
    (sbox_entry_frame forward).trans (narrow_frame (sbox_register_frame _ access.middle))
  have third : RegisterFrame expansionCursor middle (executeSubWord s) :=
    (bitslice_entry_frame middle 1 0x234#64).trans (narrow_frame (bitslice_register_frame _))
  exact first.trans (second.trans third)

structure OutsideExpandSubWord (s : Arm64.State) (p : BitVec 64) : Prop where
  window : 64 ≤ (p - subWordBuffer s).toNat
  scratch : outsideSboxScratch (sboxStack s) p
  saved : 32 ≤ (p - sboxSavedBase (sboxStack s)).toNat

attribute [local irreducible] executeBitslice executeSbox

private theorem subword_bitslice_cells (s : Arm64.State) (mode : BitVec 16) (disp : BitVec 64)
    (access : SubWordBitsliceAccess s mode disp) (p : BitVec 64) (outside : 64 ≤ (p - subWordBuffer s).toNat) :
    (subWordBitslice s mode disp).mem.cells p = s.mem.cells p := by
  let entry := subWordBitsliceEntry s mode disp
  let setup := runDecoded (subWordArguments mode) s
  obtain ⟨buffer, _, mem, _, _, _, _⟩ := subword_arguments_effect s mode
  have enter : entry = (setup.writeReg64 .lr (setup.pc + 4#64)).setPC (setup.pc + disp) := by
    unfold entry subWordBitsliceEntry
    rw [run_append, call_step]
  have input : bitsliceBuffer entry = subWordBuffer s := by rw [enter]; exact buffer
  have old : entry.mem = s.mem := by rw [enter]; exact mem
  have writable (i : Fin 8) : entry.mem.canWrite (bitsliceBuffer entry + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    rw [old, input]; exact access.writes i
  have written := (bitslice_effect entry access.reads.toBitsliceReads writable).1
  change (executeBitslice entry).mem.cells p = _
  rw [written, input]
  exact (writeWords_outside _ _ _ _ _ outside).trans (congrArg (fun m : Arm64.Memory => m.cells p) old)

private theorem subword_sbox_cells (s : Arm64.State) (access : SboxAccess (subWordSboxEntry s))
    (p : BitVec 64) (outside : OutsideExpandSubWord s p) :
    (subWordSubstitute s).mem.cells p = s.mem.cells p := by
  let entry := subWordSboxEntry s
  obtain ⟨buffer, mem, sp, _, _, _⟩ := subword_sbox_entry_effect s
  have keep := (sbox_execution_effect entry access).2.2.2.2.2.1
  change (executeSbox entry).mem.cells p = _
  have scratch : outsideSboxScratch (sboxStack entry) p := by unfold sboxStack; rw [sp]; exact outside.scratch
  have save : 32 ≤ (p - sboxSavedBase (sboxStack entry)).toNat := by unfold sboxStack; rw [sp]; exact outside.saved
  have data : 64 ≤ (p - sboxBuffer entry).toNat := by rw [buffer]; exact outside.window
  exact (keep p scratch save data).trans (congrArg (fun m : Arm64.Memory => m.cells p) mem)

theorem subword_cells (s : Arm64.State) (access : SubWordAccess s)
    (p : BitVec 64) (outside : OutsideExpandSubWord s p) :
    (executeSubWord s).mem.cells p = s.mem.cells p := by
  let forward := subWordForward s
  let middle := subWordMiddle s
  have first := subword_bitslice_cells s 0 0x248#64 access.forward p outside.window
  have forwardSP : forward.sp = s.sp := by
    let entry := subWordBitsliceEntry s 0 0x248#64
    have same : entry.sp = s.sp := (subword_arguments_effect s 0).2.2.2.1
    have buffer : bitsliceBuffer entry = subWordBuffer s := (subword_arguments_effect s 0).1
    have mem : entry.mem = s.mem := (subword_arguments_effect s 0).2.2.1
    have writable (i : Fin 8) : entry.mem.canWrite (bitsliceBuffer entry + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
      rw [mem, buffer]; exact access.forward.writes i
    exact (bitslice_effect entry access.forward.reads.toBitsliceReads writable).2.2.1.trans same
  have middleSP : middle.sp = s.sp := ((sbox_execution_effect _ access.middle).2.1.trans
    (subword_sbox_entry_effect forward).2.2.1).trans forwardSP
  have forwardOutside : OutsideExpandSubWord forward p := by
    refine ⟨?_, ?_, ?_⟩
    · unfold subWordBuffer; rw [forwardSP]; exact outside.window
    · unfold sboxStack; rw [forwardSP]; exact outside.scratch
    · unfold sboxStack; rw [forwardSP]; exact outside.saved
  have middleOutside : 64 ≤ (p - subWordBuffer middle).toNat := by
    unfold subWordBuffer; rw [middleSP]; exact outside.window
  exact (subword_bitslice_cells middle 1 0x234#64 access.inverse p middleOutside).trans
    ((subword_sbox_cells forward access.middle p forwardOutside).trans first)

end Crypto.AES128CTR.ARM64
