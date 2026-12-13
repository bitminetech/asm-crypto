import Proofs.Poly1305.RISCV64AeadAmbient

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Width Instruction memoryEvent)
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct cells_write8_outside write32_cells_outside write64_cells_outside)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)
open Crypto.ChaCha20.RISCV64 (BlockReplay LinkedExecution)

open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ChaCha20 (readBytes)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64 (Reg BorrowAgreement)
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Crypto.Poly1305.ARM64 (aeadResultExtent)

structure DecryptInvocation (base : Word) where
  cpu : CPU
  pc : cpu.pc = routineAddress base (aeadRoutine .openPacket)
  code : ∀ r ∈ aeadRoutines .openPacket, loaded (routineInstructions r) (routineAddress base r) cpu
  codeGrants : ∀ r ∈ aeadRoutines .openPacket, CodeGrants (routineInstructions r) (routineAddress base r) cpu
  codeExtent : ∀ r ∈ aeadRoutines .openPacket, (linkedRegion base r).Valid
  stackAlign : (cpu.reg 2#5).toNat % 16 = 0
  returnAlign : (cpu.reg 1#5).toNat % 2 = 0
  keyAlign : (cpu.reg 10#5).toNat % 8 = 0
  nonceAlign : (cpu.reg 11#5).toNat % 8 = 0
  textAlign : (cpu.reg 12#5).toNat % 8 = 0
  aadAlign : (cpu.reg 13#5).toNat % 8 = 0
  outputAlign : (cpu.reg 14#5).toNat % 8 = 0
  key : Key
  nonce : Nonce
  text : ByteList
  aad : ByteList
  capacity : Nat
  capacityHeader : 8 ≤ capacity
  capacityFits : capacity < 2 ^ 64
  textLayout : text.WellFormed
  aadLayout : aad.WellFormed
  textEncoding : EncodedByteList cpu.mem (aeadText cpu text).base text
  aadEncoding : EncodedByteList cpu.mem (aeadAad cpu aad).base aad
  keyEncoding : readBytes cpu.mem (aeadKey cpu).base 32 = key
  nonceEncoding : readBytes cpu.mem (aeadNonce cpu).base 12 = nonce
  capacityEncoding : cpu.mem.read64 (aeadOutput cpu capacity).base = BitVec.ofNat 64 capacity
  counter : text.bytes.size - 16 ≤ (2 ^ 32 - 1) * 64
  extent : ∀ r ∈ aeadInputs cpu text aad, r.Valid
  stackExtent : (aeadStack cpu).Valid
  outputExtent : (aeadOutput cpu capacity).Valid
  stackInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadStack cpu).Disjoint r
  outputInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadOutput cpu capacity).Disjoint r
  stackOutput : (aeadStack cpu).Disjoint (aeadOutput cpu capacity)
  stackCode : ∀ r ∈ aeadRoutines .openPacket, (aeadStack cpu).Disjoint (linkedRegion base r)
  outputCode : ∀ r ∈ aeadRoutines .openPacket, (aeadOutput cpu capacity).Disjoint (linkedRegion base r)
  inputRead : ∀ r ∈ aeadReads cpu text aad, ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  capacityRead : ∀ p, (⟨(aeadOutput cpu capacity).base, 8⟩ : Region).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (aeadOutput cpu capacity).Contains p → cpu.mem.canWrite p 1 = true
  stackRead : ∀ p, (aeadStack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (aeadStack cpu).Contains p → cpu.mem.canWrite p 1 = true


def DecryptInvocation.scope {base} (call : DecryptInvocation base) : BorrowScope :=
  aeadScope base .openPacket call.cpu call.text call.aad call.capacity

noncomputable def DecryptInvocation.proofView {base} (call : DecryptInvocation base) : AeadInvocation base .openPacket where
  cpu := scopeView call.scope call.cpu
  code r member := by simpa [loaded, Crypto.Keccak256.CodeLoaded, scopeView, CPU.write] using call.code r member
  codeGrants r member := ⟨(call.codeGrants r member).align, blocksView_exec _ _ _ _
    (fun i hi => .inl (.inr ⟨r, member, caller_region_contains_offset _ (call.codeExtent r member) i hi⟩))
    (call.codeGrants r member).executable⟩
  keyAlign := by have h := call.keyAlign; change (call.cpu.reg 10#5).toNat % 4 = 0; omega
  nonceAlign := by have h := call.nonceAlign; change (call.cpu.reg 11#5).toNat % 4 = 0; omega
  textEncoding := view_encoded call.textEncoding
  aadEncoding := view_encoded call.aadEncoding
  keyEncoding := by simpa [scopeView, CPU.write, readBytes] using call.keyEncoding
  nonceEncoding := by simpa [scopeView, CPU.write, readBytes] using call.nonceEncoding
  capacityEncoding := by simpa [scopeView, CPU.write] using call.capacityEncoding
  inputRead r h p hp := blocksView_read _ _ _ (.inl (.inl ⟨r, h, hp⟩)) (call.inputRead r h p hp)
  capacityRead p hp := blocksView_read _ _ _ (.inr (.inr
    ⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.add_le_add_left call.capacityHeader _)⟩)) (call.capacityRead p hp)
  outputWrite p hp := blocksView_write _ _ _ (.inr hp) (call.outputWrite p hp)
  ciphertextRead impossible := by contradiction
  stackRead p hp := blocksView_read _ _ _ (.inr (.inl hp)) (call.stackRead p hp)
  stackWrite p hp := blocksView_write _ _ _ (.inl hp) (call.stackWrite p hp)
  permissions := blocksView_rv
  __ := call

def DecryptInvocation.Environment {base} (call : DecryptInvocation base) :=
  call.proofView.Environment

def SameDecryptPublic {base} (a b : DecryptInvocation base) :=
  SameAeadPublic a.proofView b.proofView

structure DecryptResult {base} (call : DecryptInvocation base) (out : CPU) : Prop where
  returns : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = call.cpu.reg (frameSlot i.val).register
  globalPointer : out.reg 3#5 = call.cpu.reg 3#5
  threadPointer : out.reg 4#5 = call.cpu.reg 4#5
  status : (aeadReference call.proofView).status = some (out.reg 10#5).toNat
  output : ∀ value, (aeadReference call.proofView).output = some value →
    value.WellFormed ∧ EncodedByteList out.mem (aeadOutput call.cpu call.capacity).base value
  frame : ∀ p, call.scope.protected p →
    ¬(aeadStack call.cpu).Contains p →
    aeadResultExtent (aeadReference call.proofView) ≤ (p - (aeadOutput call.cpu call.capacity).base).toNat →
    out.mem.cells p = call.cpu.mem.cells p

theorem decrypt_scheduled {base} (call : DecryptInvocation base) (env : call.Environment) :
    ∃ out events, AeadSchedule .openPacket base env.schedule 0 call.cpu events out ∧ DecryptResult call out ∧
      AeadTrace call.proofView events ∧ ∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a) := by
  obtain ⟨viewOut, events, viewRun, result, trace⟩ := aead_serial call.proofView
  have access : ∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a) :=
    viewRun.borrowed_accesses call.proofView.permissions
  obtain ⟨serial, run, masked, kept⟩ := viewRun.lift_ambient call.cpu rfl
  rw [masked] at result
  have image (r : CallRoutine) (member : r ∈ aeadRoutines .openPacket) (j : Nat)
      (hi : j < Crypto.Keccak256.byteLength (routineInstructions r)) :
      call.scope.protected (routineAddress base r + BitVec.ofNat 64 j) :=
    .inl (.inr ⟨r, member, caller_region_contains_offset _ (call.codeExtent r member) j hi⟩)
  have block (j : Nat) (hi : j < Crypto.ChaCha20.RISCV64.blockSize) :
      call.scope.protected (routineAddress base .chaCha20 + BitVec.ofNat 64 j) := by
    apply image .chaCha20 (by simp [aeadRoutines]) j
    exact hi.trans_le (by decide +kernel)
  have xor (j : Nat) (hi : j < Crypto.ChaCha20.RISCV64.xorSize) :
      call.scope.protected ((routineAddress base .chaCha20 + BitVec.ofNat 64 Crypto.ChaCha20.RISCV64.xorOffset) +
        BitVec.ofNat 64 j) := by
    rw [← chacha_addresses]
    apply image .chaCha20Xor (by simp [aeadRoutines]) j
    exact hi.trans_le (by decide +kernel)
  obtain ⟨out, scheduled, same⟩ := run.scheduled env.schedule image block xor 0 call.cpu (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (access e he a ha))
  have reg (r : Reg) : out.reg r = (scopeView call.scope serial).reg r := by simp [CPU.reg, scopeView, CPU.write, same.registers]
  refine ⟨out, events, scheduled, ⟨same.pc.symm.trans result.returns, (reg _).trans result.stack,
    fun i => (reg _).trans (result.saved i), (reg _).trans result.globalPointer,
    (reg _).trans result.threadPointer, result.status.trans (congrArg (some ∘ BitVec.toNat) (reg _).symm),
    ?_, ?_⟩, trace, access⟩
  · intro value good
    obtain ⟨layout, encoded⟩ := result.output value good
    have extent := AeadMode.reference_capacity .openPacket call.key call.nonce call.text call.aad call.capacity good
    refine ⟨layout, encoded.preserved layout extent.le call.outputExtent (fun p h => ?_)⟩
    exact (same.memory p (.inr (.inr h))).symm.trans (exactCell (scope := call.scope) (.inr h)).symm
  · intro p owned outside unused
    rw [← same.memory p owned]
    by_cases exclusive : call.scope.exclusive p
    · exact (exactCell exclusive).symm.trans ((result.frame p owned outside unused).trans (exactCell exclusive))
    · exact kept p exclusive

open Crypto.HMACSHA256 (BorrowedNative)

private def DecryptScopeTrace {base} (call : DecryptInvocation base) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a)

noncomputable def decryptSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := DecryptInvocation
  Environment := DecryptInvocation.Environment
  Profile := fun _ => Unit
  scope := DecryptInvocation.scope
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := DecryptResult
  stepBound call := aeadStepBound call.proofView
  scheduled := fun {base} call env events out =>
    AeadSchedule .openPacket base env.schedule 0 call.cpu events out ∧ DecryptScopeTrace call events
  costed := fun {base} call env _ events out cost =>
    AeadSchedule .openPacket base env.schedule 0 call.cpu events out ∧ DecryptScopeTrace call events ∧ cost = events.length
  samePublic := SameDecryptPublic

theorem decrypt_symbolic_equal : Stateless.Equal decryptSpecification.requirements := by
  refine decryptSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, run, result, trace, allowed⟩ := decrypt_scheduled call env
    exact ⟨out, events, ⟨run, allowed⟩, trace.cost, result, fun e he access ha => by
      obtain ⟨op, member, rfl⟩ := List.mem_map.mp ha
      exact allowed e he op member⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, runA, _, traceA, allowedA⟩ := decrypt_scheduled a envA
    obtain ⟨outB, obsB, runB, _, traceB, allowedB⟩ := decrypt_scheduled b envB
    rw [← traceA.public same traceB] at runB allowedB
    exact ⟨outA, outB, obsA, obsA.length, ⟨runA, allowedA, rfl⟩, ⟨runB, allowedB, rfl⟩⟩
  · intro base call env _ events out cost h
    exact ⟨h.1, h.2.1⟩

end Crypto.Poly1305.RISCV64
