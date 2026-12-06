import Proofs.KzgCellChallenge.X86Code
import Proofs.HMACSHA256.X86FetchedCopy

namespace Crypto.Kzg.CellChallenge.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copySteps_prefix copyByte_empty
  copy_loaded copy_done loadedSteps)

inductive CopySite where
  | commitment | cell | proof

def CopySite.offset : CopySite → Nat
  | .commitment => 171
  | .cell => 236
  | .proof => 251

def CopySite.count : CopySite → Nat
  | .commitment => 48
  | .cell => 2048
  | .proof => 48

structure CopyGrants (image : Image) (base : Val) (site : CopySite) (s : Cpu) : Prop where
  code : (routine image).Loaded base s.mem.read
  pc : s.rip = base + BitVec.ofNat 64 site.offset
  canonicalPC : canonical s.rip = true
  live : s.ms = none
  direction : s.flags.df = false
  length : s.regs.get .rcx = BitVec.ofNat 64 site.count
  separated : ∀ i < site.count,
    site.count ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rdi).toNat
  codeSeparate : ∀ i < image.linked.code.size,
    site.count ≤ (base + BitVec.ofNat 64 i - s.regs.get .rdi).toNat

structure CopyResult (site : CopySite) (s out : Cpu) : Prop where
  next : out.rip = s.rip + 2#64
  live : out.ms = none
  flags : out.flags = s.flags
  source : out.regs.get .rsi = s.regs.get .rsi + BitVec.ofNat 64 site.count
  destination : out.regs.get .rdi = s.regs.get .rdi + BitVec.ofNat 64 site.count
  length : out.regs.get .rcx = 0#64
  other : ∀ r, r ≠ .rsi → r ≠ .rdi → r ≠ .rcx → out.regs.get r = s.regs.get r
  bytes : ∀ i < site.count, out.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i) =
    s.mem.read (s.regs.get .rsi + BitVec.ofNat 64 i)
  frame : ∀ p, site.count ≤ (p - s.regs.get .rdi).toNat → out.mem.read p = s.mem.read p

theorem copy_result (site : CopySite) (s : Cpu) (live : s.ms = none)
    (direction : s.flags.df = false) (length : s.regs.get .rcx = BitVec.ofNat 64 site.count)
    (separated : ∀ i < site.count,
      site.count ≤ (s.regs.get .rsi + BitVec.ofNat 64 i - s.regs.get .rdi).toNat) :
    CopyResult site s (copySteps s (site.count + 1)) := by
  have bound : site.count < 2 ^ 64 := by cases site <;> decide +kernel
  have pref := copySteps_prefix s site.count site.count live direction length bound separated (Nat.le_refl _)
  have counter : (copySteps s site.count).regs.get .rcx = 0#64 := by
    rw [pref.remaining, Nat.sub_self]
  have done := copy_done s site.count live direction length bound separated
  refine ⟨done.1, done.2.1, done.2.2.1, ?_, ?_, ?_, ?_, done.2.2.2.1, done.2.2.2.2⟩
  all_goals
    dsimp only [copySteps]
    rw [copyByte_empty _ pref.live counter]
  · exact pref.source
  · exact pref.dest
  · exact counter
  · exact pref.otherRegs

theorem copy_from_loaded_entry (image : Image) (base : Val) (site : CopySite) (s : Cpu)
    (grants : CopyGrants image base site s) :
    ∃ out, loadedSteps (routine image) base s (site.count + 1) = some out ∧
      CopyResult site s out := by
  have bound : site.count < 2 ^ 64 := by cases site <;> decide +kernel
  have validOffset : site.offset < 2 ^ 64 := by cases site <;> decide +kernel
  have fits : site.offset + 2 ≤ (routine image).image.size := by
    cases image <;> cases site <;> decide +kernel
  have decoded : Crypto.HMACSHA256.X86_64.decodeAt (routine image) site.offset = some copyByte := by
    cases image <;> cases site <;> decide +kernel
  let out := copySteps s (site.count + 1)
  have run := copy_loaded (routine image) base site.offset s site.count
    decoded validOffset fits grants.code grants.pc grants.canonicalPC grants.live
    grants.direction grants.length bound grants.separated grants.codeSeparate
  exact ⟨out, run, copy_result site s grants.live grants.direction grants.length grants.separated⟩

end Crypto.Kzg.CellChallenge.X86_64
