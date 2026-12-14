import Proofs.HKDFSHA256.ARM64ExpandPrepare
import Proofs.HKDFSHA256.ARM64ExpandPrevious

namespace Crypto.HKDFSHA256.ARM64

open Crypto.ARM64.Imported Crypto.Reference Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (Addr LinkedExecution routineAddress runRange rangeEvents)
open EthLib.Cryptography.Hash

open Crypto.HMACSHA256.ARM64 (GrantsPreserved localBodies)

set_option maxRecDepth 8192
set_option maxHeartbeats 5400000

def iterationHeader (b : ExpandBuffers) : Region := regionSlice b.scratch 16 16

def iterationCounter (b : ExpandBuffers) (info : ByteList) : Region :=
  regionSlice b.scratch (128 + info.bytes.size) 1

def iterationPrevious (b : ExpandBuffers) (iteration : Nat) : Region :=
  regionSlice b.scratch 96 (if iteration = 0 then 0 else 32)

def iterationSetup (b : ExpandBuffers) (info : ByteList) (iteration : Nat) (p : Addr) : Prop :=
  (iterationHeader b).Contains p ∨ (iterationCounter b info).Contains p ∨ (iterationPrevious b iteration).Contains p

theorem ExpandLocalMemory.setup_subset {base s b prk info length code} (c : ExpandLocalMemory base s b prk info length code)
    (room : ExpandRoom b info length) (iteration : Nat) (p : Addr)
    (written : iterationSetup b info iteration p) :
    (expandScratchWritten b info).Contains p := by
  have cap : 129 + info.bytes.size ≤ b.scratch.bytes := room.scratch
  rcases written with h | h | h
  · exact regionSlice_subset _ 16 16 8 (121 + info.bytes.size) c.valid.scratch (by omega) (by omega) (by omega) p h
  · exact regionSlice_subset _ (128 + info.bytes.size) 1 8 (121 + info.bytes.size) c.valid.scratch
      (by omega) (by omega) (by omega) p h
  · have count : (if iteration = 0 then 0 else 32) ≤ 32 := by split <;> decide
    exact regionSlice_subset _ 96 _ 8 (121 + info.bytes.size) c.valid.scratch
      (by omega) (by omega) (by omega) p h

theorem ExpandCall.setup_subset {base s b prk info length} (c : ExpandCall base s b prk info length)
    (room : ExpandRoom b info length) (iteration : Nat) (p : Addr)
    (written : iterationSetup b info iteration p) :
    (expandScratchWritten b info).Contains p :=
  c.localMemory.setup_subset room iteration p written

inductive AddressObservations (header out : Arm64.State) (iteration : Nat)
    (obs : List InstructionObservation) : Prop where
  | first (zero : iteration = 0)
      (effect : out = padKeyPointer (firstPadArguments header))
      (events : obs = rangeEvents expand 0x110 2 header ++
        rangeEvents expand 0x13c 1 (firstPadArguments header))
  | later (nonzero : iteration ≠ 0) (saved : Arm64.State)
      (front : runRange expand 0x128 2 header = some (graftPreviousPair header 160#64 96#64))
      (back : runRange expand 0x130 2 (graftPreviousPair header 160#64 96#64) = some saved)
      (savedEffect : saved = graftPreviousPair (graftPreviousPair header 160#64 96#64) 176#64 112#64)
      (effect : out = padKeyPointer (laterPadArguments saved))
      (events : obs = ((rangeEvents expand 0x128 2 header ++
        rangeEvents expand 0x130 2 (graftPreviousPair header 160#64 96#64)) ++
        rangeEvents expand 0x138 1 saved) ++ rangeEvents expand 0x13c 1 (laterPadArguments saved))

theorem ExpandLocalMemory.setup_addresses {base s b prk info length head header code iteration}
    (c : ExpandLocalMemory base s b prk info length code) (room : ExpandRoom b info length)
    (grants : GrantsPreserved s.mem header.mem)
    (loaded : (expandProgram base).CodeLoaded header.mem)
    (pc : header.pc = routineAddress base expand + (if iteration = 0 then 0x110#64 else 0x128#64))
    (sp : header.sp = localStack s) (live : header.status = .Running) (regs : LoopRegisters head header)
    (scratch : header.readReg64 .x21 = b.scratch.base) :
    ∃ out obs, ProfileExpandLocal base header obs out ∧ obs.length ≤ 6 ∧
      out.pc = routineAddress base expand + 0x140#64 ∧ out.sp = localStack s ∧
      out.status = .Running ∧ LoopRegisters head out ∧
      out.readReg64 .x8 = iterationPad b iteration ∧
      out.readReg64 .x12 = localStack s + 96#64 ∧
      (∀ i : Fin (Hkdf.block prk.bytes info.bytes iteration).size,
        out.mem.read8 (b.scratch.base + 96#64 + BitVec.ofNat 64 i.val) =
          header.mem.read8 (localStack s + 160#64 + BitVec.ofNat 64 i.val)) ∧
      MemoryFrame (iterationPrevious b iteration).Contains header.mem out.mem ∧
      AddressObservations header out iteration obs := by
  have moved (st : Arm64.State) (position : st.pc = routineAddress base expand + 0x13c#64)
      (alive : st.status = .Running) (current : (expandProgram base).CodeLoaded st.mem) :=
    profile_expand_range position (by decide) current
      (by decide +kernel) (expand_pad_key_pointer st) alive
  have finalPC (st : Arm64.State) (position : st.pc = routineAddress base expand + 0x13c#64) :
      (padKeyPointer st).pc = routineAddress base expand + 0x140#64 := by
    change st.pc + 4#64 = _
    rw [position, BitVec.add_assoc]
    rfl
  by_cases first : iteration = 0
  · subst iteration
    let mid := firstPadArguments header
    have start : header.pc = routineAddress base expand + 0x110#64 := by simpa using pc
    have part := profile_expand_range start (by decide) loaded
      (by decide +kernel) (expand_first_pad_arguments header) live
    have place : mid.pc = routineAddress base expand + 0x13c#64 := by
      change header.pc + 44#64 = _
      rw [start, BitVec.add_assoc]
      rfl
    have done := moved mid place live (part.1.keeps_code loaded)
    have keep : LoopRegisters header mid :=
      LoopRegisters.write_volatile _ 8#5 _ (by decide)
    have keep2 : LoopRegisters mid (padKeyPointer mid) :=
      LoopRegisters.write_volatile _ 12#5 _ (by decide)
    refine ⟨padKeyPointer mid, _, part.1.append done.1, ?_, finalPC mid place, sp, live,
      regs.trans (keep.trans keep2), ?_, ?_, ?_, fun _ _ => rfl, .first rfl rfl rfl⟩
    · rw [List.length_append, part.2, done.2]
      decide
    · simpa [padKeyPointer, mid, firstPadArguments, iterationPad, Arm64.Reg.x8, Arm64.Reg.x12, scratch]
    · change header.sp + 96#64 = _
      rw [sp]
    · intro i
      have h := i.isLt
      change i.val < (Hkdf.block prk.bytes info.bytes 0).size at h
      simp [Hkdf.block] at h
  · have start : header.pc = routineAddress base expand + 0x128#64 := by simpa only [if_neg first] using pc
    obtain ⟨saved, copyObs, copy, count, place, savedSp, savedLive, preserved, bytes, frame, front, back, copyShape, savedEffect⟩ :=
      c.copy_previous room grants loaded start sp live scratch
    let mid := laterPadArguments saved
    have part := profile_expand_range place (by decide) (copy.keeps_code loaded)
      (by decide +kernel) (expand_later_pad_arguments saved) (savedLive.trans live)
    have atKey : mid.pc = routineAddress base expand + 0x13c#64 := by
      change saved.pc + 4#64 = _
      rw [place, BitVec.add_assoc]
      rfl
    have done := moved mid atKey (savedLive.trans live) (part.1.keeps_code (copy.keeps_code loaded))
    have keep : LoopRegisters header saved := by
      apply LoopRegisters.of_gpr
      intro i lo hi
      apply preserved i <;> (intro e; rw [e] at lo; contradiction)
    have keep2 : LoopRegisters saved mid := LoopRegisters.write_volatile _ 8#5 _ (by decide)
    have keep3 : LoopRegisters mid (padKeyPointer mid) := LoopRegisters.write_volatile _ 12#5 _ (by decide)
    have scratch' : saved.readReg64 .x21 = b.scratch.base := (keep ⟨2, by decide⟩).trans scratch
    refine ⟨padKeyPointer mid, _, (copy.append part.1).append done.1, ?_, finalPC mid atKey,
      savedSp.trans sp, savedLive.trans live, regs.trans ((keep.trans keep2).trans keep3), ?_, ?_, ?_, ?_,
      .later first saved front back savedEffect rfl (by rw [copyShape])⟩
    · rw [List.length_append, List.length_append, count, part.2, done.2]
    · simp [padKeyPointer, mid, laterPadArguments, iterationPad, Arm64.Reg.x8, Arm64.Reg.x12, first, scratch']
    · change saved.sp + 96#64 = _
      rw [savedSp, sp]
    · intro i
      have h := i.isLt
      simp only [previous_size, if_neg first] at h
      exact bytes ⟨i.val, h⟩
    · simpa only [iterationPrevious, if_neg first] using frame

theorem ExpandCall.setup_addresses {base s b prk info length head header events iteration}
    (c : ExpandCall base s b prk info length) (room : ExpandRoom b info length)
    (prior : LinkedExecution base s events header)
    (pc : header.pc = routineAddress base expand + (if iteration = 0 then 0x110#64 else 0x128#64))
    (sp : header.sp = localStack s) (live : header.status = .Running) (regs : LoopRegisters head header)
    (scratch : header.readReg64 .x21 = b.scratch.base) :
    ∃ out obs, LinkedExecution base header obs out ∧ obs.length ≤ 6 ∧
      out.pc = routineAddress base expand + 0x140#64 ∧ out.sp = localStack s ∧
      out.status = .Running ∧ LoopRegisters head out ∧
      out.readReg64 .x8 = iterationPad b iteration ∧
      out.readReg64 .x12 = localStack s + 96#64 ∧
      (∀ i : Fin (Hkdf.block prk.bytes info.bytes iteration).size,
        out.mem.read8 (b.scratch.base + 96#64 + BitVec.ofNat 64 i.val) =
          header.mem.read8 (localStack s + 160#64 + BitVec.ofNat 64 i.val)) ∧
      MemoryFrame (iterationPrevious b iteration).Contains header.mem out.mem ∧
      AddressObservations header out iteration obs := by
  obtain ⟨out, obs, ran, result⟩ :=
    c.localMemory.setup_addresses room prior.grants (prior.keeps_code _ c.executable) pc sp live regs scratch
  exact ⟨out, obs, ran.to_linked (by simp [localBodies]), result⟩

end Crypto.HKDFSHA256.ARM64
