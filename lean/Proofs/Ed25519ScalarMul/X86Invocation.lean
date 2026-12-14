import Proofs.Ed25519ScalarMul.ModulusLayout
import Proofs.P256ModMul.X86Invocation
import Proofs.Ed25519ScalarMul.X86Serial
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Ed25519.ScalarMul.X86_64

variable [layout : ModulusLayout]

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

open X86 Crypto.Baseline
open Crypto.Ed25519.ScalarMulImage.X86_64 (instructions)
open Crypto.P256.ModMul (Modulus)
open Crypto.P256.ModMul.X86_64 (CallGrants InputValues initialModulus initialLeft initialRight initialInverse
  initial_values readLimbs)
open Crypto.X86_64
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside read8_of_cell
  address_reconstruct bv_add_sub_add_left)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority pushedMemory frame_saved_outside frame_saved_memory savedBase)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd (Words)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (Environment byteView byteView_read byteView_read64 byteView_write64)
open EthLib.Base.ByteOrder (ofLE toLE)

def leftRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def rightRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def scratchRegion (s : Cpu) : Region := ⟨savedBase s, 48⟩
def stackRegion (s : Cpu) : Region := ⟨savedBase s, 56⟩
def resultRegion (s : Cpu) : Region := ⟨s.regs.get .rcx, 32⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def codeRegion (base : Val) : Region := ⟨base, byteLength instructions⟩
def tableRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, layout.bytes⟩

def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (linkRegion s).Contains p ∨
    (leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (tableRegion s).Contains p
  exclusive p := (resultRegion s).Contains p ∨ (scratchRegion s).Contains p

structure Readable (r : Region) (a : Authority) : Prop where
  extent : r.Valid
  read : ∀ p, r.Contains p → canonical p = true ∧ a.readable p

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : LocalReplay.loaded instructions base cpu
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  leftAligned : (leftRegion cpu).base.toNat % 8 = 0
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  resultAligned : (resultRegion cpu).base.toNat % 8 = 0
  tableAligned : (tableRegion cpu).base.toNat % 8 = 0
  codeExtent : (codeRegion base).Valid
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p
  left : Readable (leftRegion cpu) authority
  right : Readable (rightRegion cpu) authority
  table : Readable (tableRegion cpu) authority
  stackExtent : (stackRegion cpu).Valid
  stackResult : (stackRegion cpu).Disjoint (resultRegion cpu)
  scratch : Readable (scratchRegion cpu) authority
  scratchWrite : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  scratchLeft : (scratchRegion cpu).Disjoint (leftRegion cpu)
  scratchRight : (scratchRegion cpu).Disjoint (rightRegion cpu)
  scratchTable : (scratchRegion cpu).Disjoint (tableRegion cpu)
  link : Readable (linkRegion cpu) authority
  resultLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  resultRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  resultTable : (resultRegion cpu).Disjoint (tableRegion cpu)
  resultExtent : (resultRegion cpu).Valid
  resultWrite : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (callScope base cpu) authority
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  modulus : Modulus (readLimbs cpu.mem (tableRegion cpu).base).value
    (cpu.mem.readSize .q ((tableRegion cpu).base + 32#64)).toNat
  rightBound : (readLimbs cpu.mem (rightRegion cpu).base).value < (readLimbs cpu.mem (tableRegion cpu).base).value

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

theorem Invocation.codeRights {base : Val} (c : Invocation base) : CodeAuthority instructions base c.authority :=
  ⟨fun off fits => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ fits), c.executableReadOnly⟩

theorem Invocation.codeProtected {base : Val} (c : Invocation base) (off : Nat) (fits : off < byteLength instructions) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 off) :=
  .inl (.inl (caller_region_contains_offset _ c.codeExtent off fits))

private theorem checked_window {r : Region} {a : Authority} (write : Bool)
    (valid : r.Valid) (access : ∀ p, r.Contains p → canonical p = true ∧ (if write then a.writable p else a.readable p))
    (off width : Nat) (fits : off + width ≤ r.bytes) :
    DataPermitted a ⟨write, r.base + BitVec.ofNat 64 off, width⟩ := by
  rintro _ ⟨j, inside, rfl⟩
  change j < width at inside
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact access _ (caller_region_contains_offset _ valid _ (by omega))

theorem Invocation.dataRights {base : Val} (c : Invocation base) : CallGrants c.authority (reordered c.cpu) := by
  refine ⟨checked_window false c.left.extent c.left.read, checked_window false c.right.extent c.right.read,
    fun off width fits => checked_window false c.table.extent c.table.read off width (Nat.le_trans fits layout.hasInverse),
    checked_window true c.resultExtent c.resultWrite,
    fun o => checked_window false c.scratch.extent c.scratch.read o 8,
    fun o => checked_window true c.scratch.extent c.scratchWrite o 8, ?_⟩
  have link := checked_window false c.link.extent c.link.read 0 8 (by change 8 ≤ 8; decide)
  simpa [linkRegion, reordered, Regs.get] using link

private theorem tableCovered (s : Cpu) (p : Val)
    (inside : (Crypto.P256.ModMul.X86_64.tableRegion (reordered s)).Contains p) : (tableRegion s).Contains p :=
  ⟨inside.1, Nat.lt_of_lt_of_le inside.2 (Nat.add_le_add_left layout.hasInverse _)⟩

private theorem tableValid (s : Cpu) (valid : (tableRegion s).Valid) :
    (Crypto.P256.ModMul.X86_64.tableRegion (reordered s)).Valid := by
  change (s.regs.get .rdx).toNat + 40 ≤ 2 ^ 64
  change (s.regs.get .rdx).toNat + layout.bytes ≤ 2 ^ 64 at valid
  have := layout.hasInverse
  omega

private theorem Invocation.entryValues {base : Val} (c : Invocation base) :
    initialModulus (reordered c.cpu) = (readLimbs c.cpu.mem (tableRegion c.cpu).base).value ∧
      initialLeft (reordered c.cpu) = (readLimbs c.cpu.mem (leftRegion c.cpu).base).value ∧
      initialRight (reordered c.cpu) = (readLimbs c.cpu.mem (rightRegion c.cpu).base).value ∧
      initialInverse (reordered c.cpu) = (c.cpu.mem.readSize .q ((tableRegion c.cpu).base + 32#64)).toNat :=
  initial_values (reordered c.cpu) c.left.extent c.right.extent (tableValid _ c.table.extent)
    c.scratch.extent c.scratchLeft c.scratchRight (fun p pair => c.scratchTable p ⟨pair.1, tableCovered _ _ pair.2⟩)

theorem Invocation.initial {base : Val} (c : Invocation base) :
    initialModulus (reordered c.cpu) = (readLimbs c.cpu.mem (tableRegion c.cpu).base).value ∧
      initialLeft (reordered c.cpu) = (readLimbs c.cpu.mem (leftRegion c.cpu).base).value ∧
      initialRight (reordered c.cpu) = (readLimbs c.cpu.mem (rightRegion c.cpu).base).value := by
  obtain ⟨table, left, right, _⟩ := c.entryValues
  exact ⟨table, left, right⟩

theorem Invocation.inputs {base : Val} (c : Invocation base) : InputValues (reordered c.cpu) := by
  obtain ⟨table, left, right, inv⟩ := c.entryValues
  exact ⟨c.live, by simpa only [table, inv] using c.modulus,
    by simpa only [table, right] using c.rightBound⟩

end Crypto.Ed25519.ScalarMul.X86_64
