import Proofs.Ed25519ScalarReduce.X86Snapshots
import Proofs.Ed25519ScalarReduce.Modulus
import Proofs.Ed25519ScalarMul.X86Invocation
import Proofs.Ed25519ScalarAdd.X86Code

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PublicKey.X86_64 (SnapshotSourceDisjoint)
open Crypto.Ed25519.ScalarMul.X86_64 (Readable)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority savedBase)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64.FieldReplay (loaded)

inductive Text where
  | entry | multiply | addition

def Text.bytes : Text → List (Array UInt8)
  | .entry => image
  | .multiply => ScalarMulImage.X86_64.instructions
  | .addition => Crypto.Ed25519.ScalarAdd.X86_64.instructions

def Text.address (base : Val) : Text → Val
  | .entry => base
  | .multiply => base + mulDelta
  | .addition => base + addDelta

def Text.region (base : Val) (routine : Text) : Region := ⟨routine.address base, byteLength routine.bytes⟩

def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 64⟩
def outputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def scratchRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 240, 240⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def poolRegion (base : Val) : Region := ⟨base + modulusDelta, 136⟩
def snapshotRegion (s : Cpu) : Region := ⟨s.regs.get .rsp - 184, 64⟩
def saveRegion (s : Cpu) : Region := ⟨savedBase s, 48⟩

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := (∃ text : Text, (text.region base).Contains p) ∨ (poolRegion base).Contains p ∨
    (linkRegion s).Contains p ∨ ((inputRegion s).Contains p ∧ ¬ (outputRegion s).Contains p)
  exclusive p := (scratchRegion s).Contains p ∨ (outputRegion s).Contains p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  code : ∀ text : Text, loaded text.bytes (text.address base) cpu
  codeValid : ∀ text : Text, (text.region base).Valid
  codeAccess : ∀ (text : Text) (p : Val), (text.region base).Contains p → canonical p = true ∧ authority.executable p
  codeReadOnly : ∀ p, authority.executable p → ¬ authority.writable p
  pool : Readable (poolRegion base) authority
  poolWords : ∀ i : Fin 17,
    cpu.mem.readSize .q ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]!
  input : Readable (inputRegion cpu) authority
  scratch : Readable (scratchRegion cpu) authority
  link : Readable (linkRegion cpu) authority
  outputValid : (outputRegion cpu).Valid
  inputOutput : (inputRegion cpu).Disjoint (outputRegion cpu)
  scratchWrite : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  outputWrite : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  scratchInput : (scratchRegion cpu).Disjoint (inputRegion cpu)
  scratchOutput : (scratchRegion cpu).Disjoint (outputRegion cpu)
  scratchPool : (scratchRegion cpu).Disjoint (poolRegion base)
  scratchLink : (scratchRegion cpu).Disjoint (linkRegion cpu)
  outputPool : (outputRegion cpu).Disjoint (poolRegion base)
  outputLink : (outputRegion cpu).Disjoint (linkRegion cpu)
  outputCode : ∀ text : Text, (outputRegion cpu).Disjoint (text.region base)
  scratchCode : ∀ text : Text, (scratchRegion cpu).Disjoint (text.region base)
  permissions : ScopedAuthority (scopeAt base cpu) authority
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  poolAligned : (poolRegion base).base.toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true

theorem snapshot_slice (s : Cpu) : snapshotRegion s = regionSlice (scratchRegion s) 56 64 := by
  have address : s.regs.get .rsp - 184#64 = s.regs.get .rsp - 240#64 + 56#64 := by bv_omega
  exact congrArg (fun address : Val => (⟨address, 64⟩ : Region)) address

theorem save_slice (s : Cpu) : saveRegion s = regionSlice (scratchRegion s) 192 48 := by
  have address : s.regs.get .rsp - 48#64 = s.regs.get .rsp - 240#64 + 192#64 := by bv_omega
  exact congrArg (fun address : Val => (⟨address, 48⟩ : Region)) address

theorem Invocation.input_cell {base : Val} (call : Invocation base) (i j : Fin 8) :
    (inputRegion call.cpu).Contains
      (call.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.input.extent _ (by
    change 8 * i.val + j.val < 64
    have := i.isLt
    have := j.isLt
    omega)

theorem Invocation.snapshot_separated {base : Val} (call : Invocation base) :
    SnapshotSourceDisjoint (captured call.cpu) .rdi 0 8 := by
  intro i j
  let p := call.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have capturedView := captured_fields base call.cpu call.live call.entry
  rw [capturedView.input, capturedView.stack, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
  have valid : (snapshotRegion call.cpu).Valid := by
    rw [snapshot_slice]
    exact regionSlice_valid _ _ _ call.scratch.extent (by change 56 + 64 ≤ 240; decide)
  have outside : ¬ (snapshotRegion call.cpu).Contains p := by
    intro hit
    rw [snapshot_slice] at hit
    exact call.scratchInput p ⟨regionSlice_inside _ _ _ call.scratch.extent
      (by change 56 + 64 ≤ 240; decide) p hit, call.input_cell i j⟩
  have distance := caller_outside_delta _ valid p outside
  change 64 ≤ (p - (call.cpu.regs.get .rsp - 184)).toNat at distance
  change 8 * i.val ≤ (p - (call.cpu.regs.get .rsp - 184)).toNat
  have := i.isLt
  omega

theorem Invocation.input_outside_save {base : Val} (call : Invocation base) (i j : Fin 8) :
    48 ≤ ((call.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - savedBase call.cpu).toNat := by
  let p := call.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have valid : (saveRegion call.cpu).Valid := by
    rw [save_slice]
    exact regionSlice_valid _ _ _ call.scratch.extent (by change 192 + 48 ≤ 240; decide)
  have outside : ¬ (saveRegion call.cpu).Contains p := by
    intro hit
    rw [save_slice] at hit
    exact call.scratchInput p ⟨regionSlice_inside _ _ _ call.scratch.extent
      (by change 192 + 48 ≤ 240; decide) p hit, call.input_cell i j⟩
  exact caller_outside_delta _ valid p outside

theorem Invocation.snapshots_exact {base : Val} (call : Invocation base) (i : Fin 8) :
    (afterSnapshots call.cpu).mem.readSize .q
        (call.cpu.regs.get .rsp - 184 + BitVec.ofNat 64 (8 * i.val)) =
      call.cpu.mem.readSize .q (call.cpu.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) :=
  copied_original call.cpu (captured_fields base call.cpu call.live call.entry)
    call.snapshot_separated call.input_outside_save i

end Crypto.Ed25519.ScalarReduce.X86_64
