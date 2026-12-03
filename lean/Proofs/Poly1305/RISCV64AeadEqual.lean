import Proofs.Poly1305.RISCV64AeadSailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Models.RISCV64SailDecodePolyChaCha
import Proofs.RISCV64.Generated.SailPoly1305InitDecode
import Proofs.RISCV64.Generated.SailPoly1305BlocksDecode
import Proofs.RISCV64.Generated.SailPoly1305EmitDecode
import Proofs.RISCV64.Generated.SailPoly1305EncryptDecode
import Proofs.RISCV64.Generated.SailPoly1305DecryptDecode
import Proofs.RISCV64.Generated.SailChaCha20BlockDecode
import Proofs.RISCV64.Generated.SailChaCha20XorDecode
import Proofs.Poly1305.RISCV64AeadTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (SailTransfer)
open Crypto.RISCV64 (CPU Access memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative)

private def AeadScopeTrace {base : Word} {mode : AeadMode} (call : AeadInvocation base mode)
    (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e, CallAccess (aeadScope base mode call.cpu call.text call.aad call.capacity) (memoryEvent a)

def aeadSpecification (mode : AeadMode) : BorrowedNative where
  State := CPU
  Event := List Access
  Call := fun base => AeadInvocation base mode
  Environment := AeadInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => aeadScope base mode call.cpu call.text call.aad call.capacity
  accesses := List.map memoryEvent
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := AeadResult
  stepBound := aeadStepBound
  scheduled := fun {base} call env events out =>
    AeadSchedule mode base env.schedule 0 call.cpu events out ∧ AeadScopeTrace call events
  costed := fun {base} call env _ events out cost =>
    AeadSchedule mode base env.schedule 0 call.cpu events out ∧ AeadScopeTrace call events ∧ cost = events.length
  samePublic := SameAeadPublic

theorem aead_equal (mode : AeadMode) : Stateless.Equal (aeadSpecification mode).requirements := by
  refine (aeadSpecification mode).equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, run, result, trace, allowed⟩ := aead_scheduled call env
    exact ⟨out, events, ⟨run, allowed⟩, trace.cost, result, fun e he access ha => by
      obtain ⟨op, member, rfl⟩ := List.mem_map.mp ha
      exact allowed e he op member⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, actualA, _, traceA, allowedA⟩ := aead_scheduled a envA
    obtain ⟨outB, obsB, actualB, _, traceB, allowedB⟩ := aead_scheduled b envB
    rw [← traceA.public same traceB] at actualB allowedB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, allowedA, rfl⟩, ⟨actualB, allowedB, rfl⟩⟩
  · intro base call env _ events out cost h
    exact ⟨h.1, h.2.1⟩


set_option maxRecDepth 16384
set_option maxHeartbeats 10000000

private theorem blockCertificate (m : Machine) (idx : Nat) (profile : DecodeProfile m)
    (hi : idx < Crypto.ChaCha20.RISCV64.blockInstructions.length) :
    ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk
      Crypto.ChaCha20.RISCV64.blockInstructions m idx := by
  apply chacha20blockDecodeAtStarts m profile idx
  rw [← Option.some.inj chacha20blockDecodeStartsComplete]
  exact List.mem_range.mpr hi

private theorem xorCertificate (m : Machine) (idx : Nat) (profile : DecodeProfile m)
    (hi : idx < Crypto.ChaCha20.RISCV64.xorInstructions.length) :
    ChunkImageDecodeAt chachaInstruction Crypto.ChaCha20.RISCV64.decodeChunk
      Crypto.ChaCha20.RISCV64.xorInstructions m idx := by
  apply chacha20xorDecodeAtStarts m profile idx
  rw [← Option.some.inj chacha20xorDecodeStartsComplete]
  exact List.mem_range.mpr hi

private theorem combinedCertificate (m : Machine) (idx : Nat) (profile : DecodeProfile m)
    (hi : idx < (routineInstructions .chaCha20).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (routineInstructions .chaCha20) m idx := by
  let bl := Crypto.ChaCha20.RISCV64.blockInstructions
  let xr := Crypto.ChaCha20.RISCV64.xorInstructions
  change idx < (bl ++ xr).length at hi
  change ChunkImageDecodeAt polyInstruction decodeChunk (bl ++ xr) m idx
  have atIndex : (bl ++ xr)[idx]! = (bl ++ xr)[idx] := getElem!_pos (bl ++ xr) idx hi
  by_cases hb : idx < bl.length
  · have cert := ChunkImageDecodeAt.poly_of_chacha hb polyChaChaBlockLegacyAgreement
      (blockCertificate m idx profile hb)
    unfold ChunkImageDecodeAt at cert ⊢
    rw [atIndex, List.getElem_append_left hb, ← getElem!_pos bl idx hb]
    exact cert
  · have inside : idx - bl.length < xr.length := by simp only [List.length_append] at hi; omega
    have cert := ChunkImageDecodeAt.poly_of_chacha inside polyChaChaXorLegacyAgreement
      (xorCertificate m (idx - bl.length) profile inside)
    unfold ChunkImageDecodeAt at cert ⊢
    rw [atIndex, List.getElem_append_right (Nat.le_of_not_gt hb), ← getElem!_pos xr _ inside]
    exact cert

private theorem aeadCertificate (mode : AeadMode) (m : Machine) (r : CallRoutine)
    (member : r ∈ aeadRoutines mode) (idx : Nat) (profile : DecodeProfile m)
    (hi : idx < (routineInstructions r).length) :
    ChunkImageDecodeAt polyInstruction decodeChunk (routineInstructions r) m idx := by
  cases r
  · apply poly1305initDecodeAtStarts m profile idx
    rw [← Option.some.inj poly1305initDecodeStartsComplete]
    exact List.mem_range.mpr hi
  · apply poly1305blocksDecodeAtStarts m profile idx
    rw [← Option.some.inj poly1305blocksDecodeStartsComplete]
    exact List.mem_range.mpr hi
  · apply poly1305emitDecodeAtStarts m profile idx
    rw [← Option.some.inj poly1305emitDecodeStartsComplete]
    exact List.mem_range.mpr hi
  · cases mode <;> simp [aeadRoutines, aeadRoutine] at member
  · apply poly1305encryptDecodeAtStarts m profile idx
    rw [← Option.some.inj poly1305encryptDecodeStartsComplete]
    exact List.mem_range.mpr hi
  · apply poly1305decryptDecodeAtStarts m profile idx
    rw [← Option.some.inj poly1305decryptDecodeStartsComplete]
    exact List.mem_range.mpr hi
  · exact combinedCertificate m idx profile hi
  · exact ChunkImageDecodeAt.poly_of_chacha hi polyChaChaXorLegacyAgreement (xorCertificate m idx profile hi)

/-- The board layout required for each physical memory resume of the linked invocation. -/
structure AeadSailEnvironment {base : Word} {mode : AeadMode} (call : AeadInvocation base mode) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ∀ r ∈ aeadRoutines mode,
    ChunkCodePlacement (routineInstructions r) (routineAddress base r) call.cpu.mem
  blockPlacement : ChunkCodePlacement Crypto.ChaCha20.RISCV64.blockInstructions
    (routineAddress base .chaCha20) call.cpu.mem
  codeExecutable : ∀ tick cpu r, r ∈ aeadRoutines mode →
    cpu.mem.canExec (routineAddress base r) (Crypto.Keccak256.byteLength (routineInstructions r) + 2) = true →
    (legacy.schedule.advance tick cpu).canExec (routineAddress base r)
      (Crypto.Keccak256.byteLength (routineInstructions r) + 2) = true
  blockExecutable : ∀ tick cpu, cpu.mem.canExec (routineAddress base .chaCha20)
      (Crypto.Keccak256.byteLength Crypto.ChaCha20.RISCV64.blockInstructions + 2) = true →
    (legacy.schedule.advance tick cpu).canExec (routineAddress base .chaCha20)
      (Crypto.Keccak256.byteLength Crypto.ChaCha20.RISCV64.blockInstructions + 2) = true
  ram : ∀ p, (aeadScope base mode call.cpu call.text call.aad call.capacity).protected p → RAMWindow p 1


def aeadSailTransfer (mode : AeadMode) : SailTransfer (aeadSpecification mode) where
  Environment := AeadSailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have legal : ∀ r ∈ aeadRoutines mode, ((routineInstructions r).all
        fun bytes => (decodeChunk bytes).any validPoly) = true := by
      intro r member
      cases r <;> cases mode <;> simp [aeadRoutines, aeadRoutine] at member <;> decide +kernel
    have blockLegal : (Crypto.ChaCha20.RISCV64.blockInstructions.all
        fun bytes => (Crypto.ChaCha20.RISCV64.decodeChunk bytes).any validChaCha) = true := by
      decide +kernel
    have xorLegal : ((Crypto.ChaCha20.RISCV64.blockInstructions ++ Crypto.ChaCha20.RISCV64.xorInstructions).all
        fun bytes => (Crypto.ChaCha20.RISCV64.decodeChunk bytes).any validChaCha) = true := by
      decide +kernel
    have routines (r : CallRoutine) (member : r ∈ aeadRoutines mode) :
        ScheduledCode env.legacy.schedule (routineInstructions r) (routineAddress base r) call.cpu := by
      refine ⟨call.code r member, env.placement r member, ?_, fun tick cpu => env.codeExecutable tick cpu r member⟩
      intro j hj
      exact .inl (.inr ⟨r, member, Crypto.ARM64.Imported.caller_region_contains_offset _
        (call.codeExtent r member) j hj⟩)
    have blockImage := routines .chaCha20 (by simp [aeadRoutines])
    have block : ScheduledCode env.legacy.schedule Crypto.ChaCha20.RISCV64.blockInstructions
        (routineAddress base .chaCha20) call.cpu := by
      refine ⟨block_prefix _ _ blockImage.image, env.blockPlacement, ?_, env.blockExecutable⟩
      intro j hj
      exact blockImage.held j (hj.trans_le (by decide +kernel))
    have cipher : ScheduledCode env.legacy.schedule Crypto.ChaCha20.RISCV64.xorInstructions
        (Crypto.ChaCha20.atByte (routineAddress base .chaCha20) Crypto.ChaCha20.RISCV64.xorOffset) call.cpu := by
      change ScheduledCode env.legacy.schedule (routineInstructions .chaCha20Xor)
        (routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset) call.cpu
      rw [← chacha_addresses]
      exact routines .chaCha20Xor (by simp [aeadRoutines])
    have facts := (path.1.placement routines block cipher (by
      intro e he a ha kind
      exact data_window_of_scope (path.2 e he a ha) env.ram kind)).1
    exact path.1.to_sail facts (fun _ _ _ => polyInstruction_of_chachaInstruction)
      legal (aeadCertificate mode) blockLegal xorLegal blockCertificate xorCertificate env.board env.initial

namespace chacha20_aead_encrypt

def requirements : Stateless.Requirements := (aeadSailTransfer .seal).specification.requirements

theorem equal : Stateless.Equal requirements :=
  (aeadSailTransfer .seal).equal (aead_equal .seal) (fun _ => ()) (fun timed => ⟨timed.1, timed.2.1⟩)

#print axioms equal

end chacha20_aead_encrypt

namespace chacha20_aead_decrypt

def requirements : Stateless.Requirements := (aeadSailTransfer .openPacket).specification.requirements

theorem equal : Stateless.Equal requirements :=
  (aeadSailTransfer .openPacket).equal (aead_equal .openPacket) (fun _ => ()) (fun timed => ⟨timed.1, timed.2.1⟩)

#print axioms equal

end chacha20_aead_decrypt
end Crypto.Poly1305.RISCV64
