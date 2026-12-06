import Proofs.P256ModMul.X86Access
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.ModMul.X86_64

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

open X86 Crypto.Baseline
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

def leftRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def rightRegion (s : Cpu) : Region := ⟨s.regs.get .rdx, 32⟩
def scratchRegion (s : Cpu) : Region := ⟨savedBase s, 48⟩
def stackRegion (s : Cpu) : Region := ⟨savedBase s, 56⟩
def resultRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def codeRegion (base : Val) : Region := ⟨base, byteLength instructions⟩
def tableRegion (s : Cpu) : Region := ⟨s.regs.get .rcx, 40⟩

def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (linkRegion s).Contains p ∨
    (((leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (tableRegion s).Contains p) ∧
      ¬(resultRegion s).Contains p)
  exclusive p := (resultRegion s).Contains p ∨ (scratchRegion s).Contains p

structure Readable (r : Region) (a : Authority) : Prop where
  extent : r.Valid
  read : ∀ p, r.Contains p → canonical p = true ∧ a.readable p

structure Invocation (base : Val) (requireReducedLeft : Bool := true) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : loaded base cpu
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
  resultExtent : (resultRegion cpu).Valid
  resultWrite : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (callScope base cpu) authority
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  modulus : Modulus (readLimbs cpu.mem (tableRegion cpu).base).value
    (cpu.mem.readSize .q ((tableRegion cpu).base + 32#64)).toNat
  leftBound : requireReducedLeft = true → (readLimbs cpu.mem (leftRegion cpu).base).value < (readLimbs cpu.mem (tableRegion cpu).base).value
  rightBound : (readLimbs cpu.mem (rightRegion cpu).base).value < (readLimbs cpu.mem (tableRegion cpu).base).value

def Invocation.Environment {requireReducedLeft : Bool} {base : Val} (c : Invocation base requireReducedLeft) := Crypto.X86_64.Environment (callScope base c.cpu)

theorem Invocation.codeRights {requireReducedLeft : Bool} {base : Val} (c : Invocation base requireReducedLeft) : CodeAuthority instructions base c.authority :=
  ⟨fun off fits => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ fits), c.executableReadOnly⟩

theorem Invocation.codeProtected {requireReducedLeft : Bool} {base : Val} (c : Invocation base requireReducedLeft) (off : Nat) (fits : off < byteLength instructions) :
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

theorem Invocation.dataRights {requireReducedLeft : Bool} {base : Val} (c : Invocation base requireReducedLeft) : CallGrants c.authority c.cpu := by
  refine ⟨checked_window false c.left.extent c.left.read, checked_window false c.right.extent c.right.read,
    checked_window false c.table.extent c.table.read, checked_window true c.resultExtent c.resultWrite,
    fun o => checked_window false c.scratch.extent c.scratch.read o 8,
    fun o => checked_window true c.scratch.extent c.scratchWrite o 8, ?_⟩
  have link := checked_window false c.link.extent c.link.read 0 8 (by change 8 ≤ 8; decide)
  simpa [linkRegion] using link

theorem pushed_byte (s : Cpu) (p : Val) (outside : 48 ≤ (p - savedBase s).toNat) :
    (pushedMemory s 6).read p = s.mem.read p := by
  rw [← frame_saved_memory .entry s]
  exact frame_saved_outside .entry s p outside

private theorem pushed_read {s : Cpu} {r : Region} (validR : r.Valid) (validScratch : (scratchRegion s).Valid)
    (apart : (scratchRegion s).Disjoint r) (off : Nat) (within : off + 8 ≤ r.bytes) :
    (pushedMemory s 6).readSize .q (r.base + BitVec.ofNat 64 off) = s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  apply Mem.readN_congr _ _ _ 8
  intro j fits
  let p := r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j
  have belongs : r.Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset r validR _ (by omega)
  have excluded : ¬(scratchRegion s).Contains p := fun h => apart p ⟨h, belongs⟩
  exact pushed_byte s p (caller_outside_delta _ validScratch p excluded)

private theorem pushed_limbs {s : Cpu} {r : Region} (validR : r.Valid) (validScratch : (scratchRegion s).Valid)
    (apart : (scratchRegion s).Disjoint r) (fits : 32 ≤ r.bytes) :
    readLimbs (pushedMemory s 6) r.base = readLimbs s.mem r.base := by
  have a := pushed_read validR validScratch apart 0 (by omega)
  have b := pushed_read validR validScratch apart 8 (by omega)
  have c := pushed_read validR validScratch apart 16 (by omega)
  have d := pushed_read validR validScratch apart 24 (by omega)
  have first : (pushedMemory s 6).readSize .q r.base = s.mem.readSize .q r.base := by simpa using a
  unfold readLimbs
  rw [first, b, c, d]

attribute [local irreducible] pushedMemory

theorem initial_values (s : Cpu)
    (vl : (leftRegion s).Valid) (vr : (rightRegion s).Valid) (vt : (tableRegion s).Valid)
    (vs : (scratchRegion s).Valid) (sl : (scratchRegion s).Disjoint (leftRegion s))
    (sr : (scratchRegion s).Disjoint (rightRegion s)) (st : (scratchRegion s).Disjoint (tableRegion s)) :
    initialModulus s = (readLimbs s.mem (tableRegion s).base).value ∧
      initialLeft s = (readLimbs s.mem (leftRegion s).base).value ∧
      initialRight s = (readLimbs s.mem (rightRegion s).base).value ∧
      initialInverse s = (s.mem.readSize .q ((tableRegion s).base + 32#64)).toNat := by
  have table := pushed_limbs (s := s) (r := tableRegion s) vt vs st (by change 32 ≤ 40; decide)
  have left := pushed_limbs (s := s) (r := leftRegion s) vl vs sl (by change 32 ≤ 32; decide)
  have right := pushed_limbs (s := s) (r := rightRegion s) vr vs sr (by change 32 ≤ 32; decide)
  have inverse := pushed_read (s := s) (r := tableRegion s) vt vs st 32 (by change 40 ≤ 40; decide)
  exact ⟨congrArg Words.value table, congrArg Words.value left, congrArg Words.value right, congrArg BitVec.toNat inverse⟩

private theorem Invocation.entryValues {requireReducedLeft : Bool} {base : Val} (c : Invocation base requireReducedLeft) :
    initialModulus c.cpu = (readLimbs c.cpu.mem (tableRegion c.cpu).base).value ∧
      initialLeft c.cpu = (readLimbs c.cpu.mem (leftRegion c.cpu).base).value ∧
      initialRight c.cpu = (readLimbs c.cpu.mem (rightRegion c.cpu).base).value ∧
      initialInverse c.cpu = (c.cpu.mem.readSize .q ((tableRegion c.cpu).base + 32#64)).toNat :=
  initial_values c.cpu c.left.extent c.right.extent c.table.extent c.scratch.extent c.scratchLeft c.scratchRight c.scratchTable

theorem Invocation.initial {requireReducedLeft : Bool} {base : Val} (c : Invocation base requireReducedLeft) :
    initialModulus c.cpu = (readLimbs c.cpu.mem (tableRegion c.cpu).base).value ∧
      initialLeft c.cpu = (readLimbs c.cpu.mem (leftRegion c.cpu).base).value ∧
      initialRight c.cpu = (readLimbs c.cpu.mem (rightRegion c.cpu).base).value := by
  obtain ⟨table, left, right, _⟩ := c.entryValues
  exact ⟨table, left, right⟩

theorem Invocation.inputs {requireReducedLeft : Bool} {base : Val} (c : Invocation base requireReducedLeft) : InputValues c.cpu := by
  obtain ⟨table, left, right, inv⟩ := c.entryValues
  exact ⟨c.live, by simpa only [table, inv] using c.modulus,
    by simpa only [table, right] using c.rightBound⟩

end Crypto.P256.ModMul.X86_64
