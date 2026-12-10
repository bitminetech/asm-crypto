import Proofs.BlsFpPow.RISCVStandardCopyValue

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op execute copyLoop)

open Crypto.Baseline (Region)
open Crypto.RISCV64 (Addr CPU Memory Access)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (source target)
open Crypto.HMACSHA256 (regionSlices_disjoint regionSlice_valid)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords)

def savedImage (s : CPU) : Memory := writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

structure CallerFrame {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  work : Working c s
  output : s.reg 9#5 = c.cpu.reg 12#5
  exponent : s.reg 18#5 = c.cpu.reg 11#5
  saved : ReadSame s.mem (savedImage c.cpu) (saveArea c.cpu)

theorem caller_captured {base : Addr} (c : Invocation base) {s : CPU} {events : List (List Access)}
    (run : Serial base c.cpu events s) (effect : Captured c.cpu s) : CallerFrame c s :=
  ⟨from_captured c run effect, effect.destination, effect.exponent, fun p _ => congrArg (fun m => m.cells p) effect.memory⟩

theorem CallerFrame.pure {base : Addr} {c : Invocation base} {s t : CPU}
    (frame : CallerFrame c s) (sp : t.reg 2#5 = s.reg 2#5)
    (output : t.reg 9#5 = s.reg 9#5) (exp : t.reg 18#5 = s.reg 18#5)
    (mem : t.mem = s.mem) : CallerFrame c t :=
  ⟨frame.work.after_pure sp mem, output.trans frame.output, exp.trans frame.exponent, mem.symm ▸ frame.saved⟩

theorem slot_saved_disjoint {base : Addr} (c : Invocation base) (i : Slot) :
    (slot c.cpu i).Disjoint (saveArea c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.stack_valid
    (by change 80 + 48 * i.val + 48 ≤ 896; have := i.isLt; omega)
    (by change 896 + 112 ≤ 1008; decide)

theorem child_saved_disjoint {base : Addr} (c : Invocation base) :
    (childStack c.cpu).Disjoint (saveArea c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ c.stack_valid
    (by change 80 ≤ 896; decide) (by change 896 + 112 ≤ 1008; decide)

theorem CopyWindows.intro_regions {s : CPU} (a b : Region)
    (inSize : a.bytes = 48) (outSize : b.bytes = 48)
    (src : source s = a.base) (dst : target s = b.base)
    (input : Window a) (output : Window b)
    (read : ∀ p, a.Contains p → s.mem.canRead p 1 = true)
    (write : ∀ p, b.Contains p → s.mem.canWrite p 1 = true)
    (apart : b.base = a.base ∨ b.Disjoint a) : CopyWindows s := by
  have srcShape : copiedRegion (source s) 6 = a := by
    cases a
    simp_all only [copiedRegion]
  have dstShape : copiedRegion (target s) 6 = b := by
    cases b
    simp_all only [copiedRegion]
  refine ⟨srcShape.symm ▸ input, dstShape.symm ▸ output, ?_, ?_, ?_⟩
  · rw [srcShape]
    exact read
  · rw [dstShape]
    exact write
  · rw [srcShape, dstShape, src, dst]
    exact apart

theorem CallerFrame.copied {base : Addr} {c : Invocation base} {s out : CPU} {events : List (List Access)}
    (frame : CallerFrame c s) (run : Serial base s events out) (effect : Copied s out 6)
    (i : Slot) (dest : target s = (slot c.cpu i).base) :
    CallerFrame c out := by
  have dstShape : copiedRegion (target s) 6 = slot c.cpu i := by rw [copiedRegion, dest]; rfl
  refine ⟨Copied.slot_working frame.work run effect i dest, effect.savedOutput.trans frame.output,
    effect.savedExponent.trans frame.exponent, ?_⟩
  intro p inside
  have apart : ¬(copiedRegion (target s) 6).Contains p := by
    rw [dstShape]
    exact fun hit => slot_saved_disjoint c i p ⟨hit, inside⟩
  exact (Copied.preserves effect (dstShape.symm ▸ slot_valid c i) p apart).trans (frame.saved p inside)

end Crypto.BlsFpPow.RISCV64.Standard
