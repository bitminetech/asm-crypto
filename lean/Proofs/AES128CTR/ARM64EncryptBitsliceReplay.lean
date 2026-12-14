import Proofs.AES128CTR.ARM64EncryptBitslice
import Proofs.AES128CTR.ARM64BitsliceTrace
import Proofs.AES128CTR.ARM64PublicFragment

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length)
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine run_append)
open Crypto.ChaCha20.ARM64 (execute)

inductive EncryptTransposeSite
  | forward
  | inverse

def EncryptTransposeSite.mode : EncryptTransposeSite → BitVec 16
  | .forward => 0#16
  | .inverse => 1#16

def EncryptTransposeSite.displacement : EncryptTransposeSite → BitVec 64
  | .forward => 0x84#64
  | .inverse => 0x2c#64

def EncryptTransposeSite.offset : EncryptTransposeSite → Nat
  | .forward => 0x24
  | .inverse => 0x7c

theorem encrypt_transpose_bound (site : EncryptTransposeSite) :
    checkStraightLine (routineImage encrypt4Instructions) site.offset (bitsliceCallSetup site.mode) = true ∧
    CtrRoutine.encrypt.decode (site.offset + 8) = some (.bl site.displacement) ∧
    BitVec.ofNat 64 CtrRoutine.encrypt.offset + (BitVec.ofNat 64 (site.offset + 8) + site.displacement) =
      BitVec.ofNat 64 CtrRoutine.bitslice.offset := by cases site <;> decide +kernel

private theorem transpose_call_decoded (s : Arm64.State) (site : EncryptTransposeSite) :
    encryptBitsliceEntry s site.mode site.displacement =
      execute (.bl site.displacement) (runDecoded (bitsliceCallSetup site.mode) s) := by
  unfold encryptBitsliceEntry
  rw [run_append]
  rfl

attribute [local irreducible] runDecoded executeBitslice encryptBitsliceEntry

private def enterTransposeEvents (s : Arm64.State) (site : EncryptTransposeSite) : List InstructionObservation :=
  decodedEvents (bitsliceCallSetup site.mode) s ++
    [instructionObservation (.bl site.displacement) (runDecoded (bitsliceCallSetup site.mode) s)]

def encryptTransposeEvents (s : Arm64.State) (site : EncryptTransposeSite) : List InstructionObservation :=
  enterTransposeEvents s site ++ bitsliceEvents (encryptBitsliceEntry s site.mode site.displacement)

theorem encrypt_transpose_event_count (s : Arm64.State) (site : EncryptTransposeSite) :
    (encryptTransposeEvents s site).length = 163 := by
  simp only [encryptTransposeEvents, enterTransposeEvents, List.length_append, List.length_singleton, decodedEvents_length,
    bitslice_event_count]
  rfl

private theorem encrypt_bitslice_start (base : BitVec 64) (s : Arm64.State) (site : EncryptTransposeSite)
    (pc : s.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 site.offset)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem) :
    let entry := encryptBitsliceEntry s site.mode site.displacement
    CtrNativeRun base s (enterTransposeEvents s site) entry ∧ entry.pc = CtrRoutine.bitslice.address base := by
  let setup := runDecoded (bitsliceCallSetup site.mode) s
  let entry := encryptBitsliceEntry s site.mode site.displacement
  obtain ⟨_, _, _, _, _, _, status, cursor⟩ := bitslice_prepare s site.mode
  have active : setup.status = .Running := status.trans live
  have front := native_observed_fragment (routine := .encrypt) (encrypt_transpose_bound site).1 pc loaded active
  have atCall : setup.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 (site.offset + 8) := by
    rw [cursor, pc, BitVec.add_assoc, BitVec.ofNat_add]
  have fit : ∀ p : EncryptTransposeSite, p.offset + 8 < 2 ^ 64 := by intro p; cases p <;> decide
  obtain ⟨call, calledPC, _, _⟩ :=
    native_call (caller := .encrypt) (callee := .bitslice) (site := site.offset + 8) (d := site.displacement)
      atCall (fit site) (front.keeps_code loaded) active (encrypt_transpose_bound site).2.1 (encrypt_transpose_bound site).2.2
  rw [← transpose_call_decoded s site] at call calledPC
  exact ⟨front.append call, calledPC⟩

private theorem transpose_entry_writes (s : Arm64.State) (site : EncryptTransposeSite)
    (writes : ∀ i : Fin 8, s.mem.canWrite (blocksRegister s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    let entry := encryptBitsliceEntry s site.mode site.displacement
    ∀ i : Fin 8, entry.mem.canWrite (bitsliceBuffer entry + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  obtain ⟨buffer, _, _, _, mem, _, _, _, _⟩ := encrypt_bitslice_entry s site.mode site.displacement
  dsimp only
  intro i
  rw [buffer, mem]
  exact writes i

theorem encrypt_bitslice_observed (base : BitVec 64) (s : Arm64.State) (site : EncryptTransposeSite)
    (pc : s.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 site.offset)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    (reads : FixedBitsliceReads (encryptBitsliceEntry s site.mode site.displacement) (site.mode.zeroExtend 64))
    (writes : ∀ i : Fin 8, s.mem.canWrite (blocksRegister s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    CtrNativeRun base s (encryptTransposeEvents s site) (encryptBitslice s site.mode site.displacement) := by
  obtain ⟨start, calledPC⟩ := encrypt_bitslice_start base s site pc live loaded
  have transform := bitslice_native_observed base _ reads.toBitsliceReads (transpose_entry_writes s site writes)
    calledPC start.done_running (start.keeps_code loaded)
  exact start.append transform

theorem encrypt_bitslice_replay (base : BitVec 64) (s : Arm64.State) (site : EncryptTransposeSite)
    (pc : s.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 site.offset)
    (live : s.status = .Running) (loaded : CtrCodeLoaded base s.mem)
    (reads : FixedBitsliceReads (encryptBitsliceEntry s site.mode site.displacement) (site.mode.zeroExtend 64))
    (writes : ∀ i : Fin 8, s.mem.canWrite (blocksRegister s + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    ∃ events : List InstructionObservation, CtrNativeRun base s events (encryptBitslice s site.mode site.displacement) :=
  ⟨encryptTransposeEvents s site, encrypt_bitslice_observed base s site pc live loaded reads writes⟩

set_option maxRecDepth 8192 in
theorem encrypt_transpose_public_trace {base : BitVec 64} {s t : Arm64.State} (site : EncryptTransposeSite)
    (same : PublicRegisters [20#5] s t) (pc : s.pc = CtrRoutine.encrypt.address base + BitVec.ofNat 64 site.offset)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : CtrCodeLoaded base s.mem) (codeT : CtrCodeLoaded base t.mem)
    (readsS : FixedBitsliceReads (encryptBitsliceEntry s site.mode site.displacement) (site.mode.zeroExtend 64))
    (readsT : FixedBitsliceReads (encryptBitsliceEntry t site.mode site.displacement) (site.mode.zeroExtend 64))
    (writesS : ∀ i : Fin 8, s.mem.canWrite (blocksRegister s + BitVec.ofNat 64 (8 * i.val)) 8 = true)
    (writesT : ∀ i : Fin 8, t.mem.canWrite (blocksRegister t + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    encryptTransposeEvents s site = encryptTransposeEvents t site := by
  obtain ⟨callS, atS⟩ := encrypt_bitslice_start base s site pc liveS codeS
  obtain ⟨callT, atT⟩ := encrypt_bitslice_start base t site (same.pc.symm.trans pc) liveT codeT
  have arguments : decodedEvents (bitsliceCallSetup site.mode) s = decodedEvents (bitsliceCallSetup site.mode) t := by
    change ([⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩, ⟨s.pc + 4#64, s.pc + 4#64 + 4#64, s.sp, s.sp, []⟩] :
      List InstructionObservation) = [⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩, ⟨t.pc + 4#64, t.pc + 4#64 + 4#64, t.sp, t.sp, []⟩]
    rw [same.pc, same.stack]
  obtain ⟨_, _, _, _, _, setupS, _, cursorS⟩ := bitslice_prepare s site.mode
  obtain ⟨_, _, _, _, _, setupT, _, cursorT⟩ := bitslice_prepare t site.mode
  have branch := call_observation_public site.displacement
    (cursorS.trans ((congrArg (· + 8#64) same.pc).trans cursorT.symm)) (setupS.trans (same.stack.trans setupT.symm))
  obtain ⟨argS, modeS, _, _, _, spS, _, lrS, _⟩ := encrypt_bitslice_entry s site.mode site.displacement
  obtain ⟨argT, modeT, _, _, _, spT, _, lrT, _⟩ := encrypt_bitslice_entry t site.mode site.displacement
  have ready : PublicRegisters [0#5, 1#5, 30#5] (encryptBitsliceEntry s site.mode site.displacement)
      (encryptBitsliceEntry t site.mode site.displacement) := by
    refine ⟨atS.trans atT.symm, spS.trans (same.stack.trans spT.symm), ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact argS.trans ((same.values 20#5 (by decide)).trans argT.symm)
    · exact modeS.trans ((congrArg (fun p => p + 4#64 + encryptDirectionDisplacement site.mode) same.pc).trans modeT.symm)
    · exact lrS.trans ((congrArg (· + 12#64) same.pc).trans lrT.symm)
  have body := bitslice_public_trace ready atS readsS.toBitsliceReads readsT.toBitsliceReads (readsS.value.trans readsT.value.symm) (transpose_entry_writes s site writesS)
    (transpose_entry_writes t site writesT) callS.done_running callT.done_running (callS.keeps_code codeS) (callT.keeps_code codeT)
  exact congrArg₂ List.append (congrArg₂ List.append arguments (congrArg (fun event => [event]) branch)) body

end Crypto.AES128CTR.ARM64
