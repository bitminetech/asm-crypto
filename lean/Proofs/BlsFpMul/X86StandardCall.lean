import Proofs.BlsFpMul.X86StandardFrame
import Proofs.BlsFpMul.X86Call
import Proofs.BlsFpMul.X86StandardAccess
import Proofs.BlsFpMul.X86StandardReplay
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.BlsFpMul.X86_64.StandardCall

open Crypto.BlsFpMul.X86_64

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside read8_of_cell
  address_reconstruct bv_add_sub_add_left)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsFpNeg (Words)
open Crypto.Kzg.FrMul (pack)

open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (Environment byteView byteView_read byteView_read64 byteView_write64)
open EthLib.Base.ByteOrder (ofLE toLE)

def leftRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 48⟩
def rightRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 48⟩
def scratchRegion (s : Cpu) : Region := ⟨savedBase s, 56⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def codeRegion (base : Val) : Region := ⟨base, byteLength Standard.x86Instructions⟩
def poolRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 Standard.x86ModulusOffset, 56⟩

def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (poolRegion base).Contains p ∨ (linkRegion s).Contains p ∨
    (((leftRegion s).Contains p ∨ (rightRegion s).Contains p) ∧ ¬(resultRegion s).Contains p)
  exclusive p := (resultRegion s).Contains p ∨ (scratchRegion s).Contains p

structure Readable (r : Region) (a : Authority) : Prop where
  extent : r.Valid
  read : ∀ p, r.Contains p → canonical p = true ∧ a.readable p

def readLimbs (m : Mem) (ptr : Val) : Words :=
  ⟨m.readSize .q ptr, m.readSize .q (ptr + 8#64), m.readSize .q (ptr + 16#64),
    m.readSize .q (ptr + 24#64), m.readSize .q (ptr + 32#64), m.readSize .q (ptr + 40#64)⟩

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : loaded base cpu
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  leftAligned : (leftRegion cpu).base.toNat % 8 = 0
  rightAligned : (rightRegion cpu).base.toNat % 8 = 0
  resultAligned : (resultRegion cpu).base.toNat % 8 = 0
  poolAligned : (poolRegion base).base.toNat % 8 = 0
  codeExtent : (codeRegion base).Valid
  codeAccess : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  executableReadOnly : ∀ p, authority.executable p → ¬authority.writable p
  left : Readable (leftRegion cpu) authority
  right : Readable (rightRegion cpu) authority
  pool : Readable (poolRegion base) authority
  stackExtent : (stackRegion cpu).Valid
  stackResult : (stackRegion cpu).Disjoint (resultRegion cpu)
  scratch : Readable (scratchRegion cpu) authority
  scratchWrite : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  scratchLeft : (scratchRegion cpu).Disjoint (leftRegion cpu)
  scratchRight : (scratchRegion cpu).Disjoint (rightRegion cpu)
  scratchPool : (scratchRegion cpu).Disjoint (poolRegion base)
  link : Readable (linkRegion cpu) authority
  resultExtent : (resultRegion cpu).Valid
  resultWrite : ∀ p, (resultRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  permissions : ScopedAuthority (callScope base cpu) authority
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  modulusImage : modulusWords cpu base = Crypto.BlsFpNeg.modulusWords
  inverseImage : constantWord cpu base 48 = BitVec.ofNat 64 negInverse
  leftAlias : (resultRegion cpu).Disjoint (leftRegion cpu)
  rightAlias : (resultRegion cpu).Disjoint (rightRegion cpu)
  rightBound : (readLimbs cpu.mem (rightRegion cpu).base).value < Crypto.BlsFpNeg.modulus

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

theorem Invocation.codeRights {base : Val} (c : Invocation base) : CodeAuthority Standard.x86Instructions base c.authority :=
  ⟨fun off fits => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ fits), c.executableReadOnly⟩

theorem Invocation.codeProtected {base : Val} (c : Invocation base) (off : Nat) (fits : off < byteLength Standard.x86Instructions) :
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

theorem Invocation.dataRights {base : Val} (c : Invocation base) : CallGrants c.authority base c.cpu := by
  refine ⟨checked_window false c.left.extent c.left.read, checked_window false c.right.extent c.right.read,
    checked_window true c.resultExtent c.resultWrite, fun o => checked_window false c.scratch.extent c.scratch.read o 8,
    fun o => checked_window true c.scratch.extent c.scratchWrite o 8, ?_, ?_⟩
  · have link := checked_window false c.link.extent c.link.read 0 8 (by change 8 ≤ 8; decide)
    simpa [linkRegion] using link
  · intro off width atLeast fits
    have room : off - Standard.x86ModulusOffset + width ≤ 56 := by omega
    have grant := checked_window false c.pool.extent c.pool.read (off - Standard.x86ModulusOffset) width room
    simp only [poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le atLeast] at grant
    exact grant

private theorem saved_offset (base p : Val) (off : Nat) (fits : off + 8 ≤ 56) (past : 56 ≤ (p - base).toNat) :
    8 ≤ (p - (base + BitVec.ofNat 64 off)).toNat := by
  have reconstruct : p = base + BitVec.ofNat 64 (p - base).toNat := (address_reconstruct base p).symm
  nth_rw 1 [reconstruct]
  rw [bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have valid : (p - base).toNat < 2 ^ 64 := (p - base).isLt
  rw [Nat.mod_eq_of_lt valid, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

theorem pushed_byte (s : Cpu) (p : Val) (past : 56 ≤ (p - savedBase s).toNat) :
    (byteView (afterSave s).mem).cells p = (byteView s.mem).cells p := by
  rw [saved_memory]
  simp only [savedMemory, byteView_write64]
  have away (off : Nat) (fits : off + 8 ≤ 56) := saved_offset (savedBase s) p off fits past
  rw [write64_cells_outside _ _ _ _ (Nat.le_trans (by decide : 8 ≤ 56) past),
    write64_cells_outside _ _ _ _ (away 8 (by decide)),
    write64_cells_outside _ _ _ _ (away 16 (by decide)),
    write64_cells_outside _ _ _ _ (away 24 (by decide)),
    write64_cells_outside _ _ _ _ (away 32 (by decide)),
    write64_cells_outside _ _ _ _ (away 40 (by decide)),
    write64_cells_outside _ _ _ _ (away 48 (by decide))]

private theorem pushed_read {s : Cpu} {r : Region} (validR : r.Valid) (validScratch : (scratchRegion s).Valid)
    (apart : (scratchRegion s).Disjoint r) (off : Nat) (within : off + 8 ≤ r.bytes) :
    (afterSave s).mem.readSize .q (r.base + BitVec.ofNat 64 off) = s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
  rw [byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro j
  have hj := j.isLt
  let p := r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val
  have belongs : r.Contains p := by
    dsimp only [p]
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset r validR _ (by omega)
  have excluded : ¬(scratchRegion s).Contains p := fun h => apart p ⟨h, belongs⟩
  exact pushed_byte s p (caller_outside_delta _ validScratch p excluded)

theorem pack_words (m : Mem) (ptr : Val) : pack (wordsAt m ptr) = (readLimbs m ptr).value :=
  limbs_value (readLimbs m ptr)

private theorem pushed_words {s : Cpu} {r : Region} (validR : r.Valid) (validScratch : (scratchRegion s).Valid)
    (apart : (scratchRegion s).Disjoint r) (fits : 48 ≤ r.bytes) :
    wordsAt (afterSave s).mem r.base = wordsAt s.mem r.base := by
  unfold wordsAt
  have a := pushed_read validR validScratch apart 0 (by omega)
  have b := pushed_read validR validScratch apart 8 (by omega)
  have c := pushed_read validR validScratch apart 16 (by omega)
  have d := pushed_read validR validScratch apart 24 (by omega)
  have first : (afterSave s).mem.readSize .q r.base = s.mem.readSize .q r.base := by simpa using a
  have e := pushed_read validR validScratch apart 32 (by omega)
  have f := pushed_read validR validScratch apart 40 (by omega)
  rw [first, b, c, d, e, f]

theorem Invocation.leftWord {base : Val} (c : Invocation base) :
    wordsAt (afterSave c.cpu).mem (leftRegion c.cpu).base = wordsAt c.cpu.mem (leftRegion c.cpu).base :=
  pushed_words c.left.extent c.scratch.extent c.scratchLeft (by change 48 ≤ 48; decide)

theorem Invocation.rightWord {base : Val} (c : Invocation base) :
    wordsAt (afterSave c.cpu).mem (rightRegion c.cpu).base = wordsAt c.cpu.mem (rightRegion c.cpu).base :=
  pushed_words c.right.extent c.scratch.extent c.scratchRight (by change 48 ≤ 48; decide)

theorem Invocation.inputs {base : Val} (c : Invocation base) : Inputs c.cpu base := by
  have constant (off : Nat) (fits : off + 8 ≤ 56) :
      constantWord (afterSave c.cpu) base off = constantWord c.cpu base off := by
    have keep := pushed_read c.pool.extent c.scratch.extent c.scratchPool off fits
    unfold constantWord
    simpa only [poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add] using keep
  have equality : modulusWords (afterSave c.cpu) base = modulusWords c.cpu base := by
    have h0 := pushed_read c.pool.extent c.scratch.extent c.scratchPool 0 (by change _ ≤ 56; decide)
    have h1 := pushed_read c.pool.extent c.scratch.extent c.scratchPool 8 (by change _ ≤ 56; decide)
    have h2 := pushed_read c.pool.extent c.scratch.extent c.scratchPool 16 (by change _ ≤ 56; decide)
    have h3 := pushed_read c.pool.extent c.scratch.extent c.scratchPool 24 (by change _ ≤ 56; decide)
    have h4 := pushed_read c.pool.extent c.scratch.extent c.scratchPool 32 (by change _ ≤ 56; decide)
    have h5 := pushed_read c.pool.extent c.scratch.extent c.scratchPool 40 (by change _ ≤ 56; decide)
    simp only [modulusWords, Crypto.BlsFpNeg.Words.mk.injEq]
    exact ⟨by simpa [poolRegion, modulusAddress] using h0, h1, h2, h3, h4, h5⟩
  refine ⟨c.live, c.pc, equality.trans c.modulusImage, ?_, ?_⟩
  · exact (constant 48 (by decide)).trans c.inverseImage
  · change pack (wordsAt (afterSave c.cpu).mem (rightRegion c.cpu).base) < _
    rw [c.rightWord, pack_words]
    exact c.rightBound

end Crypto.BlsFpMul.X86_64.StandardCall
