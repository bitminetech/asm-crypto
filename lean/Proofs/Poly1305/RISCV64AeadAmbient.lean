import Proofs.Poly1305.RISCV64AeadEqual
import Proofs.Poly1305.BlocksPermissionView

namespace Crypto.Poly1305.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Access Width Instruction memoryEvent)
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct cells_write8_outside write32_cells_outside write64_cells_outside)
open Crypto.HMACSHA256.RISCV64 (permitted_access_borrow)
open Crypto.ChaCha20.RISCV64 (BlockReplay LinkedExecution)

private noncomputable def scopeView (scope : BorrowScope) (s : CPU) : CPU :=
  s.write (blocksPermissionView scope s.mem)

private theorem exactCell {scope : BorrowScope} {m : Arm64.Memory} {p : Addr} (owned : scope.exclusive p) :
    (blocksPermissionView scope m).cells p = m.cells p :=
  (blocksView_grants scope m p).2.1 owned

private theorem write8_view {scope : BorrowScope} (mem : Arm64.Memory) (p : Addr) (v : BitVec 8)
    (owned : scope.exclusive p) :
    blocksPermissionView scope (mem.write8 p v) = (blocksPermissionView scope mem).write8 p v := by
  apply Arm64.Memory.ext
  funext a
  by_cases same : a = p
  · subst a
    rw [exactCell owned]
    simp [Arm64.Memory.write8, Arm64.Memory.rawPerm, exactCell owned]
  · simp [blocksPermissionView, Arm64.Memory.write8, same]

private theorem width_store {scope : BorrowScope} (w : Width) (mem : Arm64.Memory) (addr value : Addr)
    (owned : ∀ i < w.bytes, scope.exclusive (addr + BitVec.ofNat 64 i)) :
    blocksPermissionView scope (w.store mem addr value) =
      w.store (blocksPermissionView scope mem) addr value := by
  cases w <;> simp only [Width.store, Arm64.Memory.write64, Arm64.Memory.write32]
  · exact write8_view _ _ _ (by simpa using owned 0 (by decide))
  · simp only [write8_view _ _ _ (owned 0 (by decide)), write8_view _ _ _ (owned 1 (by decide)),
      write8_view _ _ _ (owned 2 (by decide)), write8_view _ _ _ (owned 3 (by decide))]
  · simp only [write8_view _ _ _ (owned 0 (by decide)), write8_view _ _ _ (owned 1 (by decide)),
      write8_view _ _ _ (owned 2 (by decide)), write8_view _ _ _ (owned 3 (by decide)),
      write8_view _ _ _ (owned 4 (by decide)), write8_view _ _ _ (owned 5 (by decide)),
      write8_view _ _ _ (owned 6 (by decide)), write8_view _ _ _ (owned 7 (by decide))]

private theorem width_load (scope : BorrowScope) (w : Width) (mem : Arm64.Memory) (addr : Addr) :
    w.load (blocksPermissionView scope mem) addr = w.load mem addr := by
  cases w <;> simp [Width.load, Arm64.Memory.read32]

private theorem noLazy_view {scope : BorrowScope} (mem : Arm64.Memory) (p : Addr) (n : Nat)
    (covered : ∀ i < n, scope.protected (p + BitVec.ofNat 64 i)) :
    (blocksPermissionView scope mem).allNoLazyFree p n = mem.allNoLazyFree p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have first : scope.protected p := by simpa using covered 0 (by omega)
    have tail : ∀ i < n, scope.protected (p + 1#64 + BitVec.ofNat 64 i) := by
      intro i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact covered (1 + i) (by omega)
    simp only [Arm64.Memory.allNoLazyFree, ((blocksView_grants scope mem p).1 first).2.2, ih _ tail]

private theorem actual_allowed {scope : BorrowScope} {mem : Arm64.Memory} (a : Access)
    (grant : a.permitted (blocksPermissionView scope mem) = true) : a.permitted mem = true := by
  have rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope (blocksPermissionView scope mem) :=
    blocksView_rv
  have owns := permitted_access_borrow rights a grant
  cases a with
  | fetch p n =>
    simp only [Access.permitted, Bool.and_eq_true, Arm64.Memory.canExec, allPerm_true_iff] at grant ⊢
    refine ⟨grant.1, ?_⟩
    intro i hi
    have held : scope.protected (p + BitVec.ofNat 64 i) := owns.1 _ ⟨i, hi, rfl⟩
    rw [← ((blocksView_grants scope mem _).1 held).2.1]
    exact grant.2 i hi
  | read p w =>
    simp only [Access.permitted, Bool.and_eq_true, Arm64.Memory.canRead, allPerm_true_iff] at grant ⊢
    refine ⟨grant.1, ?_, ?_⟩
    · intro i hi
      have held : scope.protected (p + BitVec.ofNat 64 i) := owns.1 _ ⟨i, hi, rfl⟩
      rw [← ((blocksView_grants scope mem _).1 held).1]
      exact grant.2.1 i hi
    · rw [← noLazy_view mem p w.bytes (fun i hi => owns.1 _ ⟨i, hi, rfl⟩)]
      exact grant.2.2
  | write p w =>
    simp only [Access.permitted, Bool.and_eq_true, Arm64.Memory.canWrite, allPerm_true_iff] at grant ⊢
    refine ⟨grant.1, ?_⟩
    intro i hi
    have owned : scope.exclusive (p + BitVec.ofNat 64 i) := owns.2.1 _ ⟨i, hi, rfl⟩
    have same : (blocksPermissionView scope mem).perm (p + BitVec.ofNat 64 i) =
        mem.perm (p + BitVec.ofNat 64 i) := by simp only [Arm64.Memory.perm, exactCell owned]
    have access := grant.2 i hi
    rw [same] at access
    exact access

private def FrameOutside (scope : BorrowScope) (before after : CPU) : Prop :=
  ∀ p, ¬scope.exclusive p → after.mem.cells p = before.mem.cells p

private theorem FrameOutside.refl (scope : BorrowScope) (s : CPU) : FrameOutside scope s s := fun _ _ => rfl

private theorem FrameOutside.trans {scope : BorrowScope} {a b c : CPU}
    (ab : FrameOutside scope a b) (bc : FrameOutside scope b c) : FrameOutside scope a c :=
  fun p h => (bc p h).trans (ab p h)

private theorem width_outside {scope : BorrowScope} (w : Width) (mem : Arm64.Memory) (a v p : Addr)
    (covered : ∀ i < w.bytes, scope.exclusive (a + BitVec.ofNat 64 i)) (outside : ¬scope.exclusive p) :
    (w.store mem a v).cells p = mem.cells p := by
  have apart : w.bytes ≤ (p - a).toNat := by
    by_contra! inside
    apply outside
    exact address_reconstruct a p ▸ covered (p - a).toNat inside
  cases w with
  | byte =>
    apply cells_write8_outside
    intro eq
    subst p
    simp [Width.bytes] at apart
  | word => exact write32_cells_outside _ _ _ _ apart
  | double => exact write64_cells_outside _ _ _ _ apart

private theorem instruction_view {scope : BorrowScope} (s : CPU) (i : Instruction)
    (allowed : (i.observations (scopeView scope s)).all (fun a => a.permitted (scopeView scope s).mem) = true) :
    i.step (scopeView scope s) = scopeView scope (i.step s) ∧ FrameOutside scope s (i.step s) := by
  rcases i with ⟨op, n⟩
  cases op
  case load w d src off =>
    have same := width_load scope w s.mem (s.reg src + off)
    change ((s.advance n).write (blocksPermissionView scope s.mem)).put d
      (w.load (blocksPermissionView scope s.mem) (s.reg src + off)) =
      scopeView scope ((s.advance n).put d (w.load s.mem (s.reg src + off))) ∧ _
    rw [same]
    exact ⟨rfl, fun _ _ => rfl⟩
  case store w r src off =>
    let addr := s.reg src + off
    have grant : (Access.write addr w).permitted (scopeView scope s).mem = true :=
      List.all_eq_true.mp allowed _ (by simp [Instruction.observations, Crypto.RISCV64.Op.accesses, addr, scopeView, CPU.reg, CPU.write])
    have rights : Crypto.HMACSHA256.RISCV64.ScopedPermissions scope (scopeView scope s).mem := blocksView_rv
    have covered : ∀ i < w.bytes, scope.exclusive (addr + BitVec.ofNat 64 i) :=
      fun j h => (permitted_access_borrow rights _ grant).2.1 _ ⟨j, h, rfl⟩
    change (s.advance n).write (w.store (blocksPermissionView scope s.mem) addr (s.reg r)) =
      (s.advance n).write (blocksPermissionView scope (w.store s.mem addr (s.reg r))) ∧ _
    rw [width_store _ _ _ _ covered]
    exact ⟨rfl, fun p h => width_outside _ _ _ _ p covered h⟩
  case branch test x y off =>
    have same (r) : (scopeView scope s).reg r = s.reg r := rfl
    by_cases taken : test.taken (s.reg x) (s.reg y) = true
    · simp only [Instruction.step, same, if_pos taken]
      exact ⟨rfl, fun _ _ => rfl⟩
    · simp only [Instruction.step, same, if_neg taken]
      exact ⟨rfl, fun _ _ => rfl⟩
  all_goals exact ⟨rfl, fun _ _ => rfl⟩

private theorem chacha_accesses {scope : BorrowScope} (s : CPU) (op : Crypto.ChaCha20.RISCV64.Op) :
    op.accesses (scopeView scope s) = op.accesses s :=
  op.accesses_agree ⟨rfl, rfl, (by intro p h; exact h.elim :
    Crypto.ARM64.Imported.SameCellsOn (fun _ => False) (scopeView scope s).mem s.mem)⟩

private theorem chacha_view {scope : BorrowScope} (s : CPU) (op : Crypto.ChaCha20.RISCV64.Op)
    (allowed : (op.accesses (scopeView scope s)).all (Access.permitted (scopeView scope s).mem) = true) :
    op.step (scopeView scope s) = scopeView scope (op.step s) ∧ FrameOutside scope s (op.step s) := by
  cases op with
  | addImmediateWord => exact ⟨rfl, fun _ _ => rfl⟩
  | core op =>
    cases op with
    | scalar i => exact instruction_view s i allowed
    | sub | lui | jal => exact ⟨rfl, fun _ _ => rfl⟩

private theorem poly_accesses {scope : BorrowScope} (s : CPU) (op : Op) :
    op.accesses (scopeView scope s) = op.accesses s := by
  cases op with
  | core op => exact chacha_accesses s op
  | mul | sltu => rfl

private theorem poly_view {scope : BorrowScope} (s : CPU) (op : Op)
    (allowed : (op.accesses (scopeView scope s)).all (Access.permitted (scopeView scope s).mem) = true) :
    op.step (scopeView scope s) = scopeView scope (op.step s) ∧ FrameOutside scope s (op.step s) := by
  cases op with
  | core op => exact chacha_view s op allowed
  | mul | sltu => exact ⟨rfl, fun _ _ => rfl⟩

private theorem actual_grants {scope : BorrowScope} {mem : Arm64.Memory} {events : List Access}
    (within : events.all (Access.permitted (blocksPermissionView scope mem)) = true) :
    events.all (Access.permitted mem) = true :=
  List.all_eq_true.mpr fun a ha => actual_allowed a (List.all_eq_true.mp within a ha)

private theorem poly_fetch {scope : BorrowScope} (s : CPU) (bytes : List (Array UInt8)) (base : Addr) :
    fetch bytes base (scopeView scope s) = fetch bytes base s := by
  simp only [fetch, scopeView, CPU.write, blocksView_read8]

private theorem block_fetch {scope : BorrowScope} (s : CPU) (base : Addr) :
    Crypto.ChaCha20.RISCV64.fetch base (scopeView scope s) = Crypto.ChaCha20.RISCV64.fetch base s := by
  simp only [Crypto.ChaCha20.RISCV64.fetch, scopeView, CPU.write, blocksView_read8]

private theorem xor_fetch {scope : BorrowScope} (s : CPU) (base : Addr) :
    Crypto.ChaCha20.RISCV64.fetchLinked base (scopeView scope s) = Crypto.ChaCha20.RISCV64.fetchLinked base s := by
  simp only [Crypto.ChaCha20.RISCV64.fetchLinked, scopeView, CPU.write, blocksView_read8]


private theorem lift_poly {scope : BorrowScope} {base : Addr} {routines : List CallRoutine} {s out : CPU} {events : List (List Access)}
    (run : LinkedReplay routines base s events out) (actual : CPU) (start : s = scopeView scope actual) :
    ∃ final, LinkedReplay routines base actual events final ∧ out = scopeView scope final ∧ FrameOutside scope actual final := by
  induction run generalizing actual with
  | nil => exact ⟨actual, .nil _, start, FrameOutside.refl _ _⟩
  | @step s out r op events member fetched grants tail ih =>
    subst s
    have ⟨next, frame⟩ := poly_view actual op grants
    obtain ⟨final, later, finish, kept⟩ := ih _ next
    rw [poly_accesses] at grants ⊢
    rw [poly_fetch] at fetched
    exact ⟨final, .step member fetched (actual_grants grants) later, finish, frame.trans kept⟩

private theorem lift_block {scope : BorrowScope} {base : Addr} {code : List Crypto.ChaCha20.RISCV64.Op} {s out : CPU} {events : List (List Access)}
    (run : BlockReplay base s code events out) (actual : CPU) (start : s = scopeView scope actual) :
    ∃ final, BlockReplay base actual code events final ∧ out = scopeView scope final ∧ FrameOutside scope actual final := by
  induction run generalizing actual with
  | nil => exact ⟨actual, .nil _, start, FrameOutside.refl _ _⟩
  | @step s out op code events fetched grants tail ih =>
    subst s
    have ⟨next, frame⟩ := chacha_view actual op grants
    obtain ⟨final, later, finish, kept⟩ := ih _ next
    rw [chacha_accesses] at grants ⊢
    rw [block_fetch] at fetched
    exact ⟨final, .step fetched (actual_grants grants) later, finish, frame.trans kept⟩

private theorem lift_cipher {scope : BorrowScope} {base : Addr} {code : List Crypto.ChaCha20.RISCV64.Op} {s out : CPU} {events : List (List Access)}
    (run : LinkedExecution base s code events out) (actual : CPU) (start : s = scopeView scope actual) :
    ∃ final, LinkedExecution base actual code events final ∧ out = scopeView scope final ∧ FrameOutside scope actual final := by
  induction run generalizing actual with
  | nil => exact ⟨actual, .nil _, start, FrameOutside.refl _ _⟩
  | @step s out op code events fetched grants tail ih =>
    subst s
    have ⟨next, frame⟩ := chacha_view actual op grants
    obtain ⟨final, later, finish, kept⟩ := ih _ next
    rw [chacha_accesses] at grants ⊢
    rw [xor_fetch] at fetched
    exact ⟨final, .step fetched (actual_grants grants) later, finish, frame.trans kept⟩

theorem AeadReplay.lift_ambient {scope : BorrowScope} {mode base s out events}
    (run : AeadReplay mode base s events out) (actual : CPU) (start : s = scopeView scope actual) :
    ∃ final, AeadReplay mode base actual events final ∧ out = scopeView scope final ∧ FrameOutside scope actual final := by
  induction run generalizing actual with
  | poly run =>
    obtain ⟨final, path, finish, kept⟩ := lift_poly run actual start
    exact ⟨final, .poly path, finish, kept⟩
  | block run registers =>
    obtain ⟨final, path, finish, kept⟩ := lift_block run actual start
    rw [start, finish] at registers
    exact ⟨final, .block path registers, finish, kept⟩
  | cipher run registers =>
    obtain ⟨final, path, finish, kept⟩ := lift_cipher run actual start
    rw [start, finish] at registers
    exact ⟨final, .cipher path registers, finish, kept⟩
  | append _ _ front back =>
    obtain ⟨middle, a, finish, keptA⟩ := front actual start
    obtain ⟨final, b, finish, keptB⟩ := back middle finish
    exact ⟨final, .append a b, finish, keptA.trans keptB⟩

open Crypto.HMACSHA256 (EncodedByteList)
open Crypto.ChaCha20 (readBytes)
open Crypto.Reference (ByteList)
open EthLib.Cryptography.ChaCha20Poly1305 (Key Nonce)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64 (Reg BorrowAgreement)
open Crypto.HMACSHA256.RISCV64 (frameSlot within_scope)
open Crypto.Poly1305.ARM64 (aeadResultExtent)

structure EncryptInvocation (base : Word) where
  cpu : CPU
  pc : cpu.pc = routineAddress base (aeadRoutine .seal)
  code : ∀ r ∈ aeadRoutines .seal, loaded (routineInstructions r) (routineAddress base r) cpu
  codeGrants : ∀ r ∈ aeadRoutines .seal, CodeGrants (routineInstructions r) (routineAddress base r) cpu
  codeExtent : ∀ r ∈ aeadRoutines .seal, (linkedRegion base r).Valid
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
  counter : text.bytes.size ≤ (2 ^ 32 - 1) * 64
  extent : ∀ r ∈ aeadInputs cpu text aad, r.Valid
  stackExtent : (aeadStack cpu).Valid
  outputExtent : (aeadOutput cpu capacity).Valid
  stackInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadStack cpu).Disjoint r
  outputInputs : ∀ r ∈ aeadInputs cpu text aad, (aeadOutput cpu capacity).Disjoint r
  stackOutput : (aeadStack cpu).Disjoint (aeadOutput cpu capacity)
  stackCode : ∀ r ∈ aeadRoutines .seal, (aeadStack cpu).Disjoint (linkedRegion base r)
  outputCode : ∀ r ∈ aeadRoutines .seal, (aeadOutput cpu capacity).Disjoint (linkedRegion base r)
  inputRead : ∀ r ∈ aeadReads cpu text aad, ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  capacityRead : ∀ p, (⟨(aeadOutput cpu capacity).base, 8⟩ : Region).Contains p → cpu.mem.canRead p 1 = true
  outputWrite : ∀ p, (aeadOutput cpu capacity).Contains p → cpu.mem.canWrite p 1 = true
  ciphertextRead : 40 + text.bytes.size ≤ capacity →
    ∀ i < text.bytes.size, cpu.mem.canRead (cpu.reg 14#5 + 24#64 + BitVec.ofNat 64 i) 1 = true
  stackRead : ∀ p, (aeadStack cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (aeadStack cpu).Contains p → cpu.mem.canWrite p 1 = true


def EncryptInvocation.scope {base} (call : EncryptInvocation base) : BorrowScope :=
  aeadScope base .seal call.cpu call.text call.aad call.capacity

private theorem view_encoded {scope : BorrowScope} {mem : Arm64.Memory} {p text}
    (h : EncodedByteList mem p text) : EncodedByteList (blocksPermissionView scope mem) p text :=
  ⟨by simpa using h.size, by simpa using h.offset, by simpa using h.count, fun i => by simpa using h.bytes i⟩

noncomputable def EncryptInvocation.proofView {base} (call : EncryptInvocation base) : AeadInvocation base .seal where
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
  ciphertextRead _ enough i hi := by
    have owned : (aeadOutput call.cpu call.capacity).Contains (call.cpu.reg 14#5 + 24#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ call.outputExtent (24 + i) (by change 24 + i < call.capacity; omega)
    exact blocksView_read _ _ _ (.inr (.inr owned)) (call.ciphertextRead enough i hi)
  stackRead p hp := blocksView_read _ _ _ (.inr (.inl hp)) (call.stackRead p hp)
  stackWrite p hp := blocksView_write _ _ _ (.inl hp) (call.stackWrite p hp)
  permissions := blocksView_rv
  __ := call

def EncryptInvocation.Environment {base} (call : EncryptInvocation base) :=
  call.proofView.Environment

def SameEncryptPublic {base} (a b : EncryptInvocation base) :=
  SameAeadPublic a.proofView b.proofView

structure EncryptResult {base} (call : EncryptInvocation base) (out : CPU) : Prop where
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

theorem encrypt_scheduled {base} (call : EncryptInvocation base) (env : call.Environment) :
    ∃ out events, AeadSchedule .seal base env.schedule 0 call.cpu events out ∧ EncryptResult call out ∧
      AeadTrace call.proofView events ∧ ∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a) := by
  obtain ⟨viewOut, events, viewRun, result, trace⟩ := aead_serial call.proofView
  have access : ∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a) :=
    viewRun.borrowed_accesses call.proofView.permissions
  obtain ⟨serial, run, masked, kept⟩ := viewRun.lift_ambient call.cpu rfl
  rw [masked] at result
  have image (r : CallRoutine) (member : r ∈ aeadRoutines .seal) (j : Nat)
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
    have extent := AeadMode.reference_capacity .seal call.key call.nonce call.text call.aad call.capacity good
    refine ⟨layout, encoded.preserved layout extent.le call.outputExtent (fun p h => ?_)⟩
    exact (same.memory p (.inr (.inr h))).symm.trans (exactCell (scope := call.scope) (.inr h)).symm
  · intro p owned outside unused
    rw [← same.memory p owned]
    by_cases exclusive : call.scope.exclusive p
    · exact (exactCell exclusive).symm.trans ((result.frame p owned outside unused).trans (exactCell exclusive))
    · exact kept p exclusive

open Crypto.HMACSHA256 (BorrowedNative)

private def EncryptScopeTrace {base} (call : EncryptInvocation base) (events : List (List Access)) : Prop :=
  ∀ e ∈ events, ∀ a ∈ e, CallAccess call.scope (memoryEvent a)

noncomputable def encryptSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := EncryptInvocation
  Environment := EncryptInvocation.Environment
  Profile := fun _ => Unit
  scope := EncryptInvocation.scope
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := EncryptResult
  stepBound call := aeadStepBound call.proofView
  scheduled := fun {base} call env events out =>
    AeadSchedule .seal base env.schedule 0 call.cpu events out ∧ EncryptScopeTrace call events
  costed := fun {base} call env _ events out cost =>
    AeadSchedule .seal base env.schedule 0 call.cpu events out ∧ EncryptScopeTrace call events ∧ cost = events.length
  samePublic := SameEncryptPublic

theorem encrypt_symbolic_equal : Stateless.Equal encryptSpecification.requirements := by
  refine encryptSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, run, result, trace, allowed⟩ := encrypt_scheduled call env
    exact ⟨out, events, ⟨run, allowed⟩, trace.cost, result, fun e he access ha => by
      obtain ⟨op, member, rfl⟩ := List.mem_map.mp ha
      exact allowed e he op member⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, runA, _, traceA, allowedA⟩ := encrypt_scheduled a envA
    obtain ⟨outB, obsB, runB, _, traceB, allowedB⟩ := encrypt_scheduled b envB
    rw [← traceA.public same traceB] at runB allowedB
    exact ⟨outA, outB, obsA, obsA.length, ⟨runA, allowedA, rfl⟩, ⟨runB, allowedB, rfl⟩⟩
  · intro base call env _ events out cost h
    exact ⟨h.1, h.2.1⟩

end Crypto.Poly1305.RISCV64
