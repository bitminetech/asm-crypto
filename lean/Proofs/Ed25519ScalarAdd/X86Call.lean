import Proofs.Ed25519ScalarAdd.X86Access
import Reference.ModularAdd
import Proofs.X86_64.PlatformFrame
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.ScalarAdd.X86_64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta read8_of_cell)
open Crypto.AES128CTR.X86_64 (PublicRegisters)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Event Environment ReportedAccess byteView byteView_read byteView_read64 platformState
  scalar_platform_frame)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted)
open EthLib.Base.ByteOrder (ofLE toLE)

private theorem local_frame {s : Cpu} {i : Instr} (f : LocalForm i) (live : s.ms = none) :
    platformState (step i s) = platformState s := by
  cases f with
  | scalar allowed => exact scalar_platform_frame i s allowed
  | selectRegister _ _ _ _ same =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setRip, Cpu.setReg, platformState]
  | select _ _ _ _ unlocked same =>
    subst i
    simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setRip, Cpu.setReg, platformState]

private theorem Replay.platform_frame {bytes : List (Array UInt8)} {base : Val} {a : Authority} {s out : Cpu} {ops : List Instr}
    {events : List Event} (path : Replay bytes base a s ops events out) : platformState out = platformState s := by
  induction path with
  | nil => rfl
  | step live _ f _ _ _ ih => exact ih.trans (local_frame f live)

def resultRegion (s : Cpu) : Region := ⟨s.regs.get .rcx, 32⟩
def leftRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def rightRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def modulusRegion (size : Nat) (s : Cpu) : Region := ⟨s.regs.get .rdx, size⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def codeRegion (bytes : List (Array UInt8)) (base : Val) : Region := ⟨base, byteLength bytes⟩

def scopeAt (bytes : List (Array UInt8)) (size : Nat) (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion bytes base).Contains p ∨ (linkRegion s).Contains p ∨
    (leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (modulusRegion size s).Contains p
  exclusive p := (resultRegion s).Contains p

structure Readable (r : Region) (a : Authority) : Prop where
  extent : r.Valid
  access : ∀ p, r.Contains p → canonical p = true ∧ a.readable p

structure Invocation (bytes : List (Array UInt8)) (size : Nat) (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  image : loaded bytes base cpu
  live : cpu.ms = none
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  leftAligned : (cpu.regs.get .rdi).toNat % 8 = 0
  rightAligned : (cpu.regs.get .rsi).toNat % 8 = 0
  modulusAligned : (cpu.regs.get .rdx).toNat % 8 = 0
  resultAligned : (cpu.regs.get .rcx).toNat % 8 = 0
  codeExtent : (codeRegion bytes base).Valid
  resultExtent : (resultRegion cpu).Valid
  resultLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  resultRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  resultCode : (resultRegion cpu).Disjoint (codeRegion bytes base)
  resultModulus : (resultRegion cpu).Disjoint (modulusRegion size cpu)
  resultLink : (resultRegion cpu).Disjoint (linkRegion cpu)
  modulusLength : 32 ≤ size
  left : Readable (leftRegion cpu) authority
  right : Readable (rightRegion cpu) authority
  modulus : Readable (modulusRegion size cpu) authority
  link : Readable (linkRegion cpu) authority
  outputRead : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  outputWrite : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  codeAccess : ∀ p, (codeRegion bytes base).Contains p → canonical p = true ∧ authority.executable p
  exeReadOnly : ∀ p, authority.executable p → ¬authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  permissions : ScopedAuthority (scopeAt bytes size base cpu) authority
  leftBound : (readLimbs cpu.mem (cpu.regs.get .rdi)).value < (readLimbs cpu.mem (cpu.regs.get .rdx)).value
  rightBound : (readLimbs cpu.mem (cpu.regs.get .rsi)).value < (readLimbs cpu.mem (cpu.regs.get .rdx)).value

def Invocation.Environment {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) :=
  Crypto.X86_64.Environment (scopeAt bytes size base c.cpu)

private theorem window_granted {r : Region} {a : Authority} (write : Bool)
    (valid : r.Valid) (access : ∀ p, r.Contains p → canonical p = true ∧ (if write then a.writable p else a.readable p))
    (off : Nat) (fits : off + 8 ≤ r.bytes) : DataPermitted a ⟨write, r.base + BitVec.ofNat 64 off, 8⟩ := by
  rintro _ ⟨j, inside, rfl⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact access _ (caller_region_contains_offset _ valid _ (by change j < 8 at inside; omega))

theorem Invocation.windows {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) : Windows c.authority c.cpu where
  output := fun off fit => window_granted true c.resultExtent c.outputWrite off fit
  readOutput := fun off fit => window_granted false c.resultExtent c.outputRead off fit
  left := fun off fit => window_granted false c.left.extent c.left.access off fit
  right := fun off fit => window_granted false c.right.extent c.right.access off fit
  modulus := fun off fit => window_granted false c.modulus.extent c.modulus.access off (Nat.le_trans fit c.modulusLength)
  stack := fun off fit => window_granted false c.link.extent c.link.access off fit

theorem Invocation.codeAuthority {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) :
    CodeAuthority bytes base c.authority where
  code := fun i hi => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent i hi)
  separate := c.exeReadOnly

private theorem resultByteHeld {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) (i : Fin 4) (j : Fin 8) :
    (scopeAt bytes size base c.cpu).protected (c.cpu.regs.get .rcx + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.resultExtent
  change 8 * i.val + j.val < 32
  have := i.isLt
  have := j.isLt
  omega

def encodeLimbs (w : Words) : NumberBytes := toLE 32 w.value

theorem encoded_value (w : Words) : ofLE (encodeLimbs w) = w.value := by
  rw [encodeLimbs, EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

structure Result {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) (expected : NumberBytes) (out : Cpu) : Prop where
  outputBytes : encodeLimbs (readLimbs out.mem (c.cpu.regs.get .rcx)) = expected
  returnCode : out.regs.get .rax = 0
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  regs : ∀ r ∉ .rsp :: coreClobbered, out.regs.get r = c.cpu.regs.get r
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt bytes size base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
    out.mem.read p = c.cpu.mem.read p

theorem Invocation.outside {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base)
    (r : Region) (valid : r.Valid) (sep : (resultRegion c.cpu).Disjoint r) (j : Nat) (inside : j < r.bytes) :
    32 ≤ (r.base + BitVec.ofNat 64 j - c.cpu.regs.get .rcx).toNat := by
  exact caller_outside_delta _ c.resultExtent _ (fun hit => sep _ ⟨hit, caller_region_contains_offset _ valid _ inside⟩)

theorem result_from_replay {bytes : List (Array UInt8)} {size : Nat} {base : Val} (c : Invocation bytes size base) (env : c.Environment)
    (final : Cpu) {ops : List Instr} {events : List Event} (replay : Replay bytes base c.authority c.cpu ops events final)
    (first answer : Words) (expected : NumberBytes) (reference : encodeLimbs answer = expected)
    (memory : byteView final.mem = writeLimbs (writeLimbs (byteView c.cpu.mem) (c.cpu.regs.get .rcx) first)
      (c.cpu.regs.get .rcx) answer)
    (live : final.ms = none) (status : final.regs.get .rax = 0) (ret : final.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp))
    (stack : final.regs.get .rsp = c.cpu.regs.get .rsp + 8#64)
    (regs : ∀ r ∉ .rsp :: coreClobbered, final.regs.get r = c.cpu.regs.get r) :
    ∃ out, ScheduledExecution bytes base c.authority env 0 c.cpu events out ∧ Result c expected out := by
  have image (i : Nat) (hi : i < byteLength bytes) :
      (scopeAt bytes size base c.cpu).protected (base + BitVec.ofNat 64 i) :=
    .inl (.inl (caller_region_contains_offset _ c.codeExtent i hi))
  obtain ⟨mem, scheduled, kept⟩ := replay.scheduled env c.permissions image 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at scheduled
  have word (i : Fin 4) : mem.readSize .q (c.cpu.regs.get .rcx + BitVec.ofNat 64 (8 * i.val)) = wordAt answer i.val := by
    have agree : mem.readSize .q (c.cpu.regs.get .rcx + BitVec.ofNat 64 (8 * i.val)) =
        final.mem.readSize .q (c.cpu.regs.get .rcx + BitVec.ofNat 64 (8 * i.val)) :=
      Mem.readN_congr _ _ _ 8 (fun j hj => kept _ (resultByteHeld c i ⟨j, hj⟩))
    rw [agree, byteView_read64, memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have result : readLimbs mem (c.cpu.regs.get .rcx) = answer := by
    have a := word 0
    have b := word 1
    have d := word 2
    have e := word 3
    generalize answer = output at a b d e ⊢
    cases output
    simp [readLimbs, wordAt, byteView_read64] at a b d e ⊢
    exact ⟨a, b, d, e⟩
  have platform : platformState final = platformState c.cpu := Replay.platform_frame replay
  refine ⟨_, scheduled, ⟨(congrArg encodeLimbs result).trans reference, status, ret, stack, live, regs, platform, ?_⟩⟩
  · intro p owned outside
    refine (kept p owned).trans ?_
    have h : 32 ≤ (p - c.cpu.regs.get .rcx).toNat := caller_outside_delta _ c.resultExtent p outside
    have cell : (byteView final.mem).cells p = (byteView c.cpu.mem).cells p := by
      rw [memory]
      simp only [writeLimbs]
      have bound : 8 * 4 ≤ (p - c.cpu.regs.get .rcx).toNat := h
      rw [writeWords_outside _ _ _ _ _ bound, writeWords_outside _ _ _ _ _ bound]
    simpa only [byteView_read] using read8_of_cell p cell

end Crypto.Ed25519.ScalarAdd.X86_64
