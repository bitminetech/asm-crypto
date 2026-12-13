import Proofs.Poly1305.X86AeadEqual

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess Environment byteView)
open Crypto.HMACSHA256 (BorrowedNative EncodedByteList)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority PermittedAccesses)
open Crypto.Reference (ByteList)
open Crypto.ChaCha20 (readBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce)

structure EncryptInvocation (base : Word) where
  cpu : Cpu
  pc : cpu.rip = routineAddress base (aeadRoutine .seal)
  live : cpu.ms = none
  authority : Authority
  code : ∀ r ∈ aeadRoutines .seal, loaded (routineInstructions r) (routineAddress base r) cpu
  codeGrants : ∀ r ∈ aeadRoutines .seal, ∀ i < Crypto.Keccak256.byteLength (routineInstructions r),
    canonical (routineAddress base r + BitVec.ofNat 64 i) = true ∧ authority.executable (routineAddress base r + BitVec.ofNat 64 i)
  codeExtent : ∀ r ∈ aeadRoutines .seal, (linkedRegion base r).Valid
  constants : cpu.readMem128 (aeadCipherLiteral base).base = Crypto.ChaCha20.X86_64.constantVector
  literalExtent : (aeadCipherLiteral base).Valid
  literalRead : ∀ p, (aeadCipherLiteral base).Contains p → Readable authority p
  stackAlign : (cpu.regs.get .rsp).toNat % 16 = 8
  inputsAlign : ∀ r ∈ ([.rdi, .rsi, .rdx, .rcx, .r8] : List GPR), (cpu.regs.get r).toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  key : Key
  nonce : Nonce
  text : ByteList
  aad : ByteList
  capacity : Nat
  capacityHeader : 8 ≤ capacity
  capacityFits : capacity < 2 ^ 64
  textLayout : text.WellFormed
  aadLayout : aad.WellFormed
  textEncoding : EncodedByteList (byteView cpu.mem) (aeadText cpu text).base text
  aadEncoding : EncodedByteList (byteView cpu.mem) (aeadAad cpu aad).base aad
  keyEncoding : readBytes (byteView cpu.mem) (aeadKey cpu).base 32 = key
  nonceEncoding : readBytes (byteView cpu.mem) (aeadNonce cpu).base 12 = nonce
  capacityEncoding : cpu.mem.readSize .q (aeadOutput cpu capacity).base = BitVec.ofNat 64 capacity
  counter : text.bytes.size ≤ (2 ^ 32 - 1) * 64
  extent : ∀ r ∈ aeadInputs cpu text aad, r.Valid
  stackExtent : (aeadStack cpu).Valid
  outputExtent : (aeadOutput cpu capacity).Valid
  linkExtent : (macLinkRegion cpu).Valid
  stackInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadStack cpu).Disjoint r
  outputInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadOutput cpu capacity).Disjoint r
  stackOutput : (aeadStack cpu).Disjoint (aeadOutput cpu capacity)
  stackLink : (aeadStack cpu).Disjoint (macLinkRegion cpu)
  outputLink : (aeadOutput cpu capacity).Disjoint (macLinkRegion cpu)
  stackCode : ∀ r ∈ aeadRoutines .seal, (aeadStack cpu).Disjoint (linkedRegion base r)
  outputCode : ∀ r ∈ aeadRoutines .seal, (aeadOutput cpu capacity).Disjoint (linkedRegion base r)
  inputRead : ∀ r ∈ aeadReads cpu text aad, ∀ p, r.Contains p → Readable authority p
  capacityRead : ∀ p, (⟨(aeadOutput cpu capacity).base, 8⟩ : Region).Contains p → Readable authority p
  outputWrite : ∀ p, (aeadOutput cpu capacity).Contains p → Writable authority p
  ciphertextRead : 40 + text.bytes.size ≤ capacity →
    ∀ i < text.bytes.size, Readable authority (cpu.regs.get .r8 + 24#64 + BitVec.ofNat 64 i)
  stackRead : ∀ p, (aeadStack cpu).Contains p → Readable authority p
  stackWrite : ∀ p, (aeadStack cpu).Contains p → Writable authority p
  stackLiteral : (aeadStack cpu).Disjoint (aeadCipherLiteral base)
  outputLiteral : (aeadOutput cpu capacity).Disjoint (aeadCipherLiteral base)

def EncryptInvocation.scope {base} (c : EncryptInvocation base) : BorrowScope :=
  aeadScope base .seal c.cpu c.text c.aad c.capacity

def EncryptInvocation.Environment {base} (c : EncryptInvocation base) := Crypto.X86_64.Environment c.scope

private def EncryptInvocation.borrowed {base} (c : EncryptInvocation base) : Authority where
  readable p := c.authority.readable p ∧ c.scope.protected p
  writable p := c.authority.writable p ∧ c.scope.exclusive p
  executable p := c.authority.executable p ∧ (c.scope.shared p ∧ ¬ c.scope.exclusive p)

private theorem EncryptInvocation.codeOwned {base} (c : EncryptInvocation base) (r : CallRoutine)
    (member : r ∈ aeadRoutines .seal) (p : Val) (inside : (linkedRegion base r).Contains p) :
    c.scope.shared p ∧ ¬ c.scope.exclusive p :=
  ⟨.inr (.inr ⟨r, member, inside⟩), fun h => h.elim
    (fun stack => c.stackCode r member p ⟨stack, inside⟩)
    (fun output => c.outputCode r member p ⟨output, inside⟩)⟩

private def EncryptInvocation.proofView {base} (c : EncryptInvocation base) : AeadInvocation base .seal where
  authority := c.borrowed
  codeGrants r member := ⟨fun i hi =>
    let original := c.codeGrants r member i hi
    ⟨original.1, original.2, c.codeOwned r member _
      (caller_region_contains_offset _ (c.codeExtent r member) i hi)⟩,
    fun _ h w => h.2.2 w.2⟩
  literalRead p h := ⟨(c.literalRead p h).1, (c.literalRead p h).2, .inl (.inr (.inl h))⟩
  literalReadonly p h g := g.2.elim
    (fun hs => c.stackLiteral p ⟨hs, h⟩) (fun ho => c.outputLiteral p ⟨ho, h⟩)
  inputRead r h p hp := ⟨(c.inputRead r h p hp).1, (c.inputRead r h p hp).2, .inl (.inl ⟨r, h, hp⟩)⟩
  capacityRead p hp := ⟨(c.capacityRead p hp).1, (c.capacityRead p hp).2, .inr (.inr (⟨hp.1, Nat.lt_of_lt_of_le hp.2 (Nat.add_le_add_left c.capacityHeader _)⟩))⟩
  outputWrite p hp := ⟨(c.outputWrite p hp).1, (c.outputWrite p hp).2, .inr hp⟩
  ciphertextRead _ enough i hi := by
    have h := c.ciphertextRead enough i hi
    refine ⟨h.1, h.2, .inr (.inr ?_)⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.outputExtent (24 + i) (by change 24 + i < c.capacity; omega)
  stackRead p hp := ⟨(c.stackRead p hp).1, (c.stackRead p hp).2, .inr (.inl hp)⟩
  stackWrite p hp := ⟨(c.stackWrite p hp).1, (c.stackWrite p hp).2, .inl hp⟩
  scopeRights := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl h.2.1⟩
  __ := c

private theorem EncryptInvocation.ambientGrants {base} (c : EncryptInvocation base)
    {s : Cpu} {i : Instr} {data} (h : PermittedAccesses c.borrowed s i data) :
    PermittedAccesses c.authority s i data := by
  refine ⟨fun p hp => ⟨(h.1 p hp).1, (h.1 p hp).2.1⟩, ?_⟩
  intro a ha p hp
  obtain ⟨canonical, grant⟩ := h.2 a ha p hp
  refine ⟨canonical, ?_⟩
  by_cases writing : a.write = true
  · simp only [writing, if_true] at grant ⊢
    exact grant.1
  · simp only [writing] at grant ⊢
    exact grant.1

private theorem EncryptInvocation.ambient {base} (c : EncryptInvocation base) {env : c.Environment}
    {tick s events out} (run : AeadSchedule .seal base c.borrowed env tick s events out) :
    AeadSchedule .seal base c.authority env tick s events out := by
  induction run with
  | poly trace =>
    apply AeadSchedule.poly
    induction trace with
    | nil => exact .nil _ _
    | step member live fetch form obs grant _ later =>
      exact .step member live fetch form obs (c.ambientGrants grant) later
  | block trace =>
    apply AeadSchedule.block
    induction trace with
    | nil => exact .nil _ _
    | step live fetch form obs grant _ later =>
      exact .step live fetch form obs (c.ambientGrants grant) later
  | cipher trace =>
    apply AeadSchedule.cipher
    induction trace with
    | nil => exact .nil _ _
    | step live fetch obs grant _ later => exact .step live fetch obs (c.ambientGrants grant) later
  | append _ _ a b => exact .append a b

def EncryptResult {base} (c : EncryptInvocation base) (out : Cpu) := AeadResult c.proofView out

def SameEncryptPublic {base} (a b : EncryptInvocation base) := SameAeadPublic a.proofView b.proofView

theorem encrypt_scheduled {base} (call : EncryptInvocation base) (env : call.Environment) :
    ∃ out events, AeadSchedule .seal base call.authority env 0 call.cpu events out ∧
      EncryptResult call out ∧ AeadTrace call.proofView events ∧
      ∀ e ∈ events, CallAccess call.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨out, events, run, result, trace, allowed⟩ := aead_scheduled call.proofView env
  exact ⟨out, events, call.ambient run, result, trace, allowed⟩

def encryptSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := EncryptInvocation
  Environment := EncryptInvocation.Environment
  Profile := fun _ => Unit
  scope := EncryptInvocation.scope
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := EncryptResult
  stepBound c := aeadStepBound c.proofView
  scheduled := fun {base} c env events out => AeadSchedule .seal base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    AeadSchedule .seal base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := SameEncryptPublic

namespace encrypt

def requirements : Stateless.Requirements := encryptSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine encryptSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, run, result, trace, allowed⟩ := encrypt_scheduled c env
    exact ⟨out, events, run, trace.cost, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, runA, _, traceA, _⟩ := encrypt_scheduled a envA
    obtain ⟨outB, obsB, runB, _, traceB, _⟩ := encrypt_scheduled b envB
    rw [← traceA.public same traceB] at runB
    exact ⟨outA, outB, obsA, obsA.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env _ events out cost h
    exact h.1

end encrypt
end Crypto.Poly1305.X86_64

namespace Crypto.AeadEncrypt.X86_64.chacha20_aead_encrypt

def requirements : Crypto.Baseline.Stateless.Requirements := Crypto.Poly1305.X86_64.encrypt.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.Poly1305.X86_64.encrypt.equal

end Crypto.AeadEncrypt.X86_64.chacha20_aead_encrypt
