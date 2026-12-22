import Proofs.BlsFp12CyclotomicPow.ARMZeroSeedMemory
import Proofs.BlsFp12CyclotomicPow.X86Seed
import Proofs.BlsFp12CyclotomicPow.X86Copy
import Proofs.BlsFp12CyclotomicPow.X86EntryReplay

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 12000000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event byteView byteView_read)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset read8_of_cell)
open Crypto.BlsFp12Conjugate (copiedRegion copied_outside)
open Crypto.BlsFp12Conjugate.X86_64 (src dst copy_word)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append loadWord)
open Crypto.BlsFp12Mul (values element fromFp12 toFp12)
open Crypto.BlsFp12CyclotomicPow.ARM64 (seeded_fp6 canonical_values)



theorem copy_run {base : Val} (c : Invocation base) (s : Cpu) (ready : Running c.cpu s) (b : Bool)
    (pc : s.rip = c.cpu.rip + BitVec.ofNat 64 (loopAt b - 2)) :
    ∃ out, Path c.cpu c.authority s (copyTrace c.cpu b) out ∧ Running c.cpu out ∧
      out.rip = c.cpu.rip + BitVec.ofNat 64 (afterCopy b) ∧ out.regs.get .r13 = s.regs.get .r13 ∧
      values (byteView out.mem) (resultRegion c.cpu).base =
        values (byteView s.mem) (copySrc c.cpu b).base := by
  obtain ⟨out,native,copied⟩ := copy_prefix c s ready b pc 72 (by decide)
  have byteCopy := copied.memory
  have byte (p : Val) (h : ¬(resultRegion c.cpu).Contains p) :
      out.mem.read p = s.mem.read p := by
    rw [← byteView_read, ← byteView_read, byteCopy]
    have valid : (copiedRegion (resultRegion c.cpu).base 72).Valid := c.resultValid
    exact read8_of_cell _ (copied_outside _ _ _ _ valid _ h)
  have context := ready.context.keep (fun p _ h => byte p h)
    (fun p h => byte p (fun hit => c.stackResult p ⟨savedArea_inside c p h, hit⟩))
  have same : values (byteView out.mem) (resultRegion c.cpu).base =
      values (byteView s.mem) (copySrc c.cpu b).base := by
    rw [byteCopy]
    unfold values
    have low := seeded_fp6 (byteView s.mem) (resultRegion c.cpu).base (copySrc c.cpu b).base 0 (by decide)
    have high := seeded_fp6 (byteView s.mem) (resultRegion c.cpu).base (copySrc c.cpu b).base 36 (by decide)
    let mem := BlsFp12Conjugate.copyWords (byteView s.mem) (resultRegion c.cpu).base (copySrc c.cpu b).base 72
    have low' : BlsFp6Neg.readFp6 mem (resultRegion c.cpu).base =
        BlsFp6Neg.readFp6 (byteView s.mem) (copySrc c.cpu b).base := by simpa [mem] using low
    have high' : BlsFp6Neg.readFp6 mem ((resultRegion c.cpu).base + 288#64) =
        BlsFp6Neg.readFp6 (byteView s.mem) ((copySrc c.cpu b).base + 288#64) := high
    rw [low', high']

  refine ⟨out,?_,⟨context,copied.live,copied.pointers⟩,copied.pc,copied.count,same⟩
  simpa [copyTrace] using Path.wrapper native (.nil _)

structure PositiveResult (initial out : Cpu) : Prop where
  state : Running initial out
  pc : out.rip = initial.rip + 0x248#64
  value : values (byteView out.mem) (resultRegion initial).base = fromFp12 (baseValue initial)

theorem positive_run {base : Val} (c : Invocation base) (s : Cpu) (ready : Running c.cpu s)
    (pc : s.rip = c.cpu.rip + 0x231#64) :

    ∃ out, Path c.cpu c.authority s (copyTrace c.cpu false) out ∧ PositiveResult c.cpu out := by
  obtain ⟨out,run,state,last,_,same⟩ := copy_run c s ready false pc
  change values (byteView out.mem) (resultRegion c.cpu).base = values (byteView s.mem) (baseRegion c.cpu).base at same
  have val := same.trans (canonical_values _ _ (ready.context.baseCanonical c))
  rw [ready.context.baseValue c] at val
  exact ⟨out,run,state,last,val⟩

end Crypto.BlsFp12CyclotomicPow.X86_64
