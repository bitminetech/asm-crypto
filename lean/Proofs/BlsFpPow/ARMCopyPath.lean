import Proofs.BlsFpPow.ARMSeedPointers

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords copied_outside)
open Crypto.BlsFp12Conjugate.ARM64 (Copied pairSource pairTarget)
open Crypto.BlsFpNeg.ARM64 (readWords)

inductive CopySite where
  | tableOne | tableBase | emptyPower | topDigit | output

def CopySite.offset : CopySite → Nat
  | .tableOne => 52
  | .tableBase => 84
  | .emptyPower => 196
  | .topDigit => 248
  | .output => 412

theorem CopySite.fetched (site : CopySite) : Checked site.offset copy48 := by
  cases site <;> decide +kernel

structure CopyAccess (s : State) (dst src : Word) : Prop where
  destination : (copiedRegion dst 6).Valid
  source : (copiedRegion src 6).Valid
  separated : dst = src ∨ (copiedRegion dst 6).Disjoint (copiedRegion src 6)
  readable : ∀ i : Fin 6, s.mem.canRead (src + BitVec.ofNat 64 (8 * i.val)) 8 = true
  writable : ∀ i : Fin 6, s.mem.canWrite (dst + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem CopyAccess.effect {s : State} {dst src : Word} (grants : CopyAccess s dst src)
    (d : pairTarget s = dst) (r : pairSource s = src) : Copied s (runDecoded copy48 s) 3 := by
  apply copy_words
  · simpa only [d] using grants.destination
  · simpa only [r] using grants.source
  · simpa only [d, r] using grants.separated
  · simpa only [r] using grants.readable
  · simpa only [d] using grants.writable

structure CopyResult (s out : State) (dst src : Word) : Prop where
  memory : out.mem = copyWords s.mem dst src 6
  words : readWords out.mem dst = readWords s.mem src
  pc : out.pc = s.pc + 24#64
  live : out.status = s.status
  stack : out.sp = s.sp
  destination : out.readReg64 .x19 = s.readReg64 .x19
  exponent : out.readReg64 .x20 = s.readReg64 .x20
  initialBase : out.readReg64 .x1 = s.readReg64 .x1
  unchanged : ∀ p, ¬(copiedRegion dst 6).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 14000 in
theorem CopySite.execute (site : CopySite) {base dst src : Word} {s : State}
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (active : s.status = .Running) (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (grants : CopyAccess s dst src) (d : pairTarget s = dst) (r : pairSource s = src) :
    ∃ events, LinkedExecution (imageAt base) s events (runDecoded copy48 s) ∧
      CopyResult s (runDecoded copy48 s) dst src := by
  let out := runDecoded copy48 s
  have copied := grants.effect d r
  have memory : out.mem = copyWords s.mem dst src 6 := by
    change (runDecoded copy48 s).mem = _
    rw [copied.memory, d, r]
  have frame := copy_argument_frame s
  obtain ⟨events, _, run⟩ := wrapper_fragment site.fetched pc image (copied.live.trans active)
  refine ⟨events, run, ⟨memory, ?_, copied.pc, copied.live, copied.stack,
    copied.dstSaved, copied.srcSaved, frame.regs 1#5 (by decide), ?_⟩⟩
  · change readWords out.mem _ = _
    rw [memory, read_copy]
  · intro p safe
    change out.mem.cells p = _
    rw [memory]
    exact copied_outside _ _ _ _ grants.destination p safe

end Crypto.BlsFpPow.ARM64
