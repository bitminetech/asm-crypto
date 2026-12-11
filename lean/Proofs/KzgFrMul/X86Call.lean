import Proofs.KzgFrMul.X86Access
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.FrMul.X86_64

set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta write64_cells_outside read8_of_cell
  address_reconstruct bv_add_sub_add_left)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64 (Environment byteView byteView_read byteView_read64 byteView_write64)
open EthLib.Base.ByteOrder (ofLE toLE)

def leftRegion (s : Cpu) : Region := ⟨s.regs.get .rdi, 32⟩
def rightRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 32⟩
def scratchRegion (s : Cpu) : Region := ⟨savedBase s, 40⟩
def linkRegion (s : Cpu) : Region := ⟨s.regs.get .rsp, 8⟩
def codeRegion (base : Val) : Region := ⟨base, byteLength x86Instructions⟩
def poolRegion (base : Val) : Region := ⟨base + BitVec.ofNat 64 x86ModulusOffset, 40⟩

def callScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (poolRegion base).Contains p ∨ (linkRegion s).Contains p ∨
    (leftRegion s).Contains p ∨ (rightRegion s).Contains p
  exclusive p := (resultRegion s).Contains p ∨ (scratchRegion s).Contains p

structure Readable (r : Region) (a : Authority) : Prop where
  extent : r.Valid
  read : ∀ p, r.Contains p → canonical p = true ∧ a.readable p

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
  resultDisjoint : ∀ p, (resultRegion cpu).Contains p → ¬(callScope base cpu).shared p
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  modulusImage : pack (correctionConstants cpu base) = Crypto.Kzg.FrSub.modulus
  inverseImage : constantWord cpu base 32 = BitVec.ofNat 64 negInverse
  rightBound : (readLimbs cpu.mem (rightRegion cpu).base).value < Crypto.Kzg.FrSub.modulus

def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (callScope base c.cpu)

theorem Invocation.codeRights {base : Val} (c : Invocation base) : CodeAuthority x86Instructions base c.authority :=
  ⟨fun off fits => c.codeAccess _ (caller_region_contains_offset _ c.codeExtent _ fits), c.executableReadOnly⟩

theorem Invocation.codeProtected {base : Val} (c : Invocation base) (off : Nat) (fits : off < byteLength x86Instructions) :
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
    have room : off - x86ModulusOffset + width ≤ 40 := by omega
    have grant := checked_window false c.pool.extent c.pool.read (off - x86ModulusOffset) width room
    simp only [poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le atLeast] at grant
    exact grant

def borrowedAuthority {base : Val} (c : Invocation base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (callScope base c.cpu).protected p,
   fun p => c.authority.writable p ∧ (callScope base c.cpu).exclusive p,
   fun p => c.authority.executable p ∧ (callScope base c.cpu).protected p⟩

theorem borrowed_scope {base : Val} (c : Invocation base) :
    ScopedAuthority (callScope base c.cpu) (borrowedAuthority c) :=
  ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => h.2⟩

theorem borrowed_code {base : Val} (c : Invocation base) :
    CodeAuthority x86Instructions base (borrowedAuthority c) :=
  ⟨fun off fit => ⟨(c.codeRights.code off fit).1, (c.codeRights.code off fit).2, c.codeProtected off fit⟩,
   fun p haveExec haveWrite => c.executableReadOnly p haveExec.1 haveWrite.1⟩

theorem borrowed_data {base : Val} (c : Invocation base) :
    CallGrants (borrowedAuthority c) base c.cpu := by
  have read (r : Region) (access : Readable r c.authority)
      (held : ∀ p, r.Contains p → (callScope base c.cpu).protected p) :
      ∀ off width, off + width ≤ r.bytes →
        DataPermitted (borrowedAuthority c) ⟨false, r.base + BitVec.ofNat 64 off, width⟩ :=
    checked_window false access.extent (fun p h => ⟨(access.read p h).1, (access.read p h).2, held p h⟩)
  have write (r : Region) (valid : r.Valid)
      (grant : ∀ p, r.Contains p → canonical p = true ∧ c.authority.writable p)
      (held : ∀ p, r.Contains p → (callScope base c.cpu).exclusive p) :
      ∀ off width, off + width ≤ r.bytes →
        DataPermitted (borrowedAuthority c) ⟨true, r.base + BitVec.ofNat 64 off, width⟩ :=
    checked_window true valid (fun p h => ⟨(grant p h).1, (grant p h).2, held p h⟩)
  refine ⟨read _ c.left (fun _ h => .inl (.inr (.inr (.inr (.inl h))))),
    read _ c.right (fun _ h => .inl (.inr (.inr (.inr (.inr h))))),
    write _ c.resultExtent c.resultWrite (fun _ h => .inl h),
    fun o => read _ c.scratch (fun _ h => .inr (.inr h)) o 8,
    fun o => write _ c.scratch.extent c.scratchWrite (fun _ h => .inr h) o 8, ?_, ?_⟩
  · simpa [linkRegion] using read _ c.link (fun _ h => .inl (.inr (.inr (.inl h)))) 0 8 (by change 0 + 8 ≤ 8; decide)
  · intro off width atLeast fits
    have room : off - x86ModulusOffset + width ≤ 40 := by omega
    have grant := read _ c.pool (fun _ h => .inl (.inr (.inl h))) (off - x86ModulusOffset) width room
    simp only [poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le atLeast] at grant
    exact grant

private theorem saved_offset (base p : Val) (off : Nat) (fits : off + 8 ≤ 40) (past : 40 ≤ (p - base).toNat) :
    8 ≤ (p - (base + BitVec.ofNat 64 off)).toNat := by
  have reconstruct : p = base + BitVec.ofNat 64 (p - base).toNat := (address_reconstruct base p).symm
  nth_rw 1 [reconstruct]
  rw [bv_add_sub_add_left, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have valid : (p - base).toNat < 2 ^ 64 := (p - base).isLt
  rw [Nat.mod_eq_of_lt valid, Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]
  omega

theorem pushed_byte (s : Cpu) (p : Val) (past : 40 ≤ (p - savedBase s).toNat) :
    (byteView (pushed s).mem).cells p = (byteView s.mem).cells p := by
  rw [pushed_memory]
  simp only [savedMemory, byteView_write64]
  have away (off : Nat) (fits : off + 8 ≤ 40) := saved_offset (savedBase s) p off fits past
  rw [write64_cells_outside _ _ _ _ (Nat.le_trans (by decide : 8 ≤ 40) past),
    write64_cells_outside _ _ _ _ (away 8 (by decide)),
    write64_cells_outside _ _ _ _ (away 16 (by decide)),
    write64_cells_outside _ _ _ _ (away 24 (by decide)),
    write64_cells_outside _ _ _ _ (away 32 (by decide))]

private theorem pushed_read {s : Cpu} {r : Region} (validR : r.Valid) (validScratch : (scratchRegion s).Valid)
    (apart : (scratchRegion s).Disjoint r) (off : Nat) (within : off + 8 ≤ r.bytes) :
    (pushed s).mem.readSize .q (r.base + BitVec.ofNat 64 off) = s.mem.readSize .q (r.base + BitVec.ofNat 64 off) := by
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

theorem pack_words (m : Mem) (ptr : Val) : pack (wordsAt m ptr) = (readLimbs m ptr).value := by
  simp only [wordsAt, pack, readLimbs, Words.value, byteView_read64]
  ring

theorem pushed_words {s : Cpu} {r : Region} (validR : r.Valid) (validScratch : (scratchRegion s).Valid)
    (apart : (scratchRegion s).Disjoint r) (fits : 32 ≤ r.bytes) :
    wordsAt (pushed s).mem r.base = wordsAt s.mem r.base := by
  unfold wordsAt
  have a := pushed_read validR validScratch apart 0 (by omega)
  have b := pushed_read validR validScratch apart 8 (by omega)
  have c := pushed_read validR validScratch apart 16 (by omega)
  have d := pushed_read validR validScratch apart 24 (by omega)
  have first : (pushed s).mem.readSize .q r.base = s.mem.readSize .q r.base := by simpa using a
  rw [first, b, c, d]

theorem Invocation.leftWord {base : Val} (c : Invocation base) :
    wordsAt (pushed c.cpu).mem (leftRegion c.cpu).base = wordsAt c.cpu.mem (leftRegion c.cpu).base :=
  pushed_words c.left.extent c.scratch.extent c.scratchLeft (by change 32 ≤ 32; decide)

theorem Invocation.rightWord {base : Val} (c : Invocation base) :
    wordsAt (pushed c.cpu).mem (rightRegion c.cpu).base = wordsAt c.cpu.mem (rightRegion c.cpu).base :=
  pushed_words c.right.extent c.scratch.extent c.scratchRight (by change 32 ≤ 32; decide)

theorem Invocation.inputs {base : Val} (c : Invocation base) : Inputs c.cpu base := by
  have constant (off : Nat) (fits : off + 8 ≤ 40) :
      constantWord (pushed c.cpu) base off = constantWord c.cpu base off := by
    have keep := pushed_read c.pool.extent c.scratch.extent c.scratchPool off fits
    unfold constantWord
    simpa only [poolRegion, BitVec.add_assoc, ← BitVec.ofNat_add] using keep
  have samePool : correctionConstants (pushed c.cpu) base = correctionConstants c.cpu base := by
    simp only [correctionConstants, constant 0 (by decide), constant 8 (by decide), constant 16 (by decide), constant 24 (by decide)]
  refine ⟨c.live, c.pc, ?_, ?_, ?_⟩
  · rw [samePool]
    exact c.modulusImage
  · exact (constant 32 (by decide)).trans c.inverseImage
  · change pack (wordsAt (pushed c.cpu).mem (rightRegion c.cpu).base) < _
    rw [c.rightWord, pack_words]
    exact c.rightBound

end Crypto.Kzg.FrMul.X86_64
