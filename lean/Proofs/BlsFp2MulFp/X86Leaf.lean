import Proofs.BlsFp2MulNr.X86Composition
import Proofs.BlsFp2MulFp.X86LeafWindows
import Proofs.BlsFp2MulFp.X86OuterFrame
import Proofs.BlsFp2Mul.X86ScalarRegisters
import Proofs.BlsFp2MulFp.X86ScalarResult

namespace Crypto.BlsFp2MulFp.X86_64

open Crypto.BlsFp2Mul (fieldRegion read_field_agree)

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

structure PoolReady (start curr : Cpu) : Prop where
  words : memoryWords curr (poolRegion start).base = modulusWords
  inverse : curr.mem.readSize .q ((poolRegion start).base + 48#64) =
    BitVec.ofNat 64 Crypto.BlsFpMul.negInverse

theorem PoolReady.of_path {base : Val} (c : Invocation base) {t : Cpu} {events : List Event}
    (path : Path c.cpu c.authority c.cpu events t) : PoolReady c.cpu t := by
  have outside (p : Val) (inPool : (poolRegion c.cpu).Contains p) :
      ¬ (parameters c.cpu).exclusive p := by
    rintro (result | scratch)
    · exact c.outputPool p ⟨result, inPool⟩
    · exact c.stackPool p ⟨scratch, inPool⟩
  have lowValid : (fieldRegion (poolRegion c.cpu).base).Valid := by
    have full := c.poolValid
    change (poolRegion c.cpu).base.toNat + 56 ≤ 2^64 at full
    change (poolRegion c.cpu).base.toNat + 48 ≤ 2^64
    omega
  refine ⟨?_, ?_⟩
  · rw [Crypto.BlsFp2MulNr.X86_64.words_view, ← c.modulusValue]
    apply read_field_agree _ lowValid
    intro p hp
    apply path.outer_frame c.scopeAuthority p
    apply outside p
    change (poolRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion c.cpu).base.toNat + 48 at hp
    change (poolRegion c.cpu).base.toNat ≤ p.toNat ∧ p.toNat < (poolRegion c.cpu).base.toNat + 56
    exact ⟨hp.1, by have := hp.2; omega⟩
  · rw [← c.inverseValue, byteView_read64, byteView_read64]
    apply read64_eq_of_cells _
    intro i
    apply path.outer_frame c.scopeAuthority
    apply outside
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.poolValid _ (by change 48 + i.val < 56; have := i.isLt; omega)

def leafCode := Crypto.BlsFpMul.X86_64.code

def LeafObservation (start : Cpu) (s : Cpu) (e : List Event) : Prop :=
  Crypto.BlsFpMul.X86_64.Inputs s (Image.montgomery.address start) ∧
    e = Crypto.BlsFpMul.X86_64.observe leafCode s

def dest (s : Cpu) := s.regs.get .rdi
def srcA (s : Cpu) := s.regs.get .rsi
def srcB (s : Cpu) := s.regs.get .rdx

structure LeafWindows (auth : Authority) (start entry : Cpu) : Prop where
  left : ∀ j < 48, canonical (srcA entry + BitVec.ofNat 64 j) = true ∧ auth.readable (srcA entry + BitVec.ofNat 64 j)
  right : ∀ j < 48, canonical (srcB entry + BitVec.ofNat 64 j) = true ∧ auth.readable (srcB entry + BitVec.ofNat 64 j)
  writes : ∀ j < 48, canonical (dest entry + BitVec.ofNat 64 j) = true ∧ auth.writable (dest entry + BitVec.ofNat 64 j)
  link : ∀ j < 8, canonical (entry.regs.get .rsp + BitVec.ofNat 64 j) = true ∧
    auth.readable (entry.regs.get .rsp + BitVec.ofNat 64 j)
  linkOutside : ∀ j : Fin 8, 48 ≤ (entry.regs.get .rsp + BitVec.ofNat 64 j.val - dest entry).toNat
  returnOK : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true

theorem leaf_windows {base : Val} (c : Invocation base) {curr : Cpu} (site : Site)
    (ptrs : Pointers c.cpu curr) (ready : CallReady site c.cpu curr) :
    LeafWindows c.authority c.cpu (actualEntry site c.cpu curr) := by
  have a := ready.left.trans (ptrs.left site)
  have b := ready.right.trans (ptrs.scalar)
  have d := ready.destination.trans (ptrs.destination site)
  have sp := call_link_region site ready ptrs
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j fit
    simpa only [srcA, a] using (operand_bytes c site j fit).1
  · intro j fit
    simpa only [srcB, b] using (operand_bytes c site j fit).2
  · intro j fit
    simpa only [dest, d] using result_bytes c site j fit
  · intro j fit
    simpa only [sp] using nested_read c j fit
  · intro j
    simpa only [sp, dest, d] using link_apart_destination c site j
  · rw [ready.link]
    exact c.localCanonical site

end Crypto.BlsFp2MulFp.X86_64
