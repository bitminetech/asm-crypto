import Proofs.BlsFp2Inverse.X86ScalarFinish

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.ARM64 (valueAt MemoryStep)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion)
open Crypto.BlsFpNeg (modulus negateWords ofLE_words neg_mask_eq_reference Valid Result)
open Crypto.BlsFpNeg.X86_64 (memoryWords program writeWords clobbers)
open Crypto.ChaCha20.X86_64 (execute)

def prefixTrace (site : Site) (s : Cpu) (setup : List Event) : List Event :=
  setup ++ [((actualArgs site s).rip, call site, [callAccess (actualArgs site s)])]

def AddReplay (base : Val) (a : Authority) (s : Cpu) (trace : List Event) :=
  Crypto.P256.ModAdd.X86_64.Replay Crypto.BlsFpAdd.x86Instructions (codeBase base .add)
    a s Crypto.BlsFpAdd.X86_64.code trace (execute Crypto.BlsFpAdd.X86_64.code s)

def NegReplay (base : Val) (a : Authority) (s : Cpu) (trace : List Event) :=
  Crypto.BlsFpNeg.X86_64.Replay Crypto.BlsFpNeg.x86Instructions (codeBase base .negate)
    a s program trace (execute program s)

theorem run_add_stage {base : Val} {c : Invocation base} {s : Cpu}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (ctx : CallContext c s)
    (pc : s.rip = base + BitVec.ofNat 64 (setupOffset .norm))
    (left : valueAt (layout c.cpu) (byteView s.mem) (.temporary 0) < modulus)
    (right : valueAt (layout c.cpu) (byteView s.mem) (.temporary 48) < modulus) :
    ∃ out setup child,
      Crypto.Poly1305.X86_64.Replay x86Instructions base c.authority s (arguments .norm) setup (actualArgs .norm s) ∧
      AddReplay base c.authority (actualEntry .norm base s) child ∧
      LinkedReplay (family base) c.authority s (prefixTrace .norm s setup ++ child) out ∧
      Stage c .norm s out := by
  obtain ⟨setup, prep, leading⟩ := prepare c .norm (ctx.loaded .wrapper) live pc ptrs.work
  have childCtx := keep_context ctx leading
  have regs := child_registers .norm base ptrs live
  have src : (actualEntry .norm base s).regs.get .rsi = ((Slot.temporary 0).area (layout c.cpu)).base ∧
    (actualEntry .norm base s).regs.get .rdx = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have boundary := add_boundary regs childCtx
    (by rw [memory_words, src.1, entry_value .norm ptrs live (.temporary 0) (by decide)]; exact left)
    (by rw [memory_words, src.2, entry_value .norm ptrs live (.temporary 48) (by decide)]; exact right)
  obtain ⟨child, run, replay, ⟨result⟩, saved⟩ := add_run regs childCtx boundary
  have whole := leading.append run
  exact ⟨_, setup, child, prep, replay, whole, add_finish ptrs live ctx whole result saved⟩

theorem negate_numeric (words : Crypto.BlsFpNeg.Words) (valid : words.value < modulus) :
    (negateWords words).value = (modulus - words.value) % modulus := by
  have ref := Crypto.BlsFpNeg.negateWords_reference words valid
  unfold Result at ref
  rw [← neg_mask_eq_reference words.bytes (by simpa only [Valid, ofLE_words] using valid),
    ofLE_words, ofLE_words] at ref
  by_cases zero : words.value = 0
  · simpa [zero] using ref
  · rw [if_neg zero] at ref
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ref

theorem run_negate_stage {base : Val} {c : Invocation base} {s : Cpu}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (ctx : CallContext c s)
    (pc : s.rip = base + BitVec.ofNat 64 (setupOffset .imag))
    (valid : valueAt (layout c.cpu) (byteView s.mem) (.temporary 48) < modulus) :
    ∃ out setup child,
      Crypto.Poly1305.X86_64.Replay x86Instructions base c.authority s (arguments .imag) setup (actualArgs .imag s) ∧
      NegReplay base c.authority (actualEntry .imag base s) child ∧
      LinkedReplay (family base) c.authority s (prefixTrace .imag s setup ++ child) out ∧
      Stage c .imag s out := by
  let entry := actualEntry .imag base s
  let out := execute program entry
  obtain ⟨setup, prep, leading⟩ := prepare c .imag (ctx.loaded .wrapper) live pc ptrs.work
  have childCtx := keep_context ctx leading
  have regs := child_registers .imag base ptrs live
  have src : entry.regs.get .rsi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have dst : entry.regs.get .rdi = ((Slot.output 48).area (layout c.cpu)).base := regs.dest
  have left : (memoryWords entry (entry.regs.get .rsi)).value =
      valueAt (layout c.cpu) (byteView s.mem) (.temporary 48) := by
    rw [memory_words, src]
    exact entry_value .imag ptrs live (.temporary 48) (by decide)
  have bound : (memoryWords entry (entry.regs.get .rsi)).value < modulus := left.symm ▸ valid
  obtain ⟨child, run, replay, written, running, returns, sp⟩ := negate_run regs childCtx bound
  have whole := leading.append run
  have ref := negate_numeric _ bound
  rw [left] at ref
  have write : FieldWrite (byteView entry.mem) (byteView out.mem)
      ((Slot.output 48).area (layout c.cpu)).base (negateWords (memoryWords entry (entry.regs.get .rsi))) := by
    rw [written, dst]
    exact FieldWrite.of_store _ _ _ (slot_valid (valid_layout c) (.output 48) (by decide))
  have step := memory_step_of_field (site := .imag) write ref (entry_byte_view .imag ptrs live)
  have srcKept : out.regs.get .rbp = s.regs.get .rbp :=
    (Crypto.BlsFp2Neg.X86_64.callee_keeps entry regs.live .rbp (by decide) (by decide)).trans regs.input
  have dstKept : out.regs.get .rbx = s.regs.get .rbx :=
    (Crypto.BlsFp2Neg.X86_64.callee_keeps entry regs.live .rbx (by decide) (by decide)).trans regs.output
  exact ⟨out, setup, child, prep, replay, whole,
    ⟨⟨sp, srcKept.trans ptrs.input, dstKept.trans ptrs.output⟩,
      keep_context ctx whole, returns, running, step⟩⟩

end Crypto.BlsFp2Inverse.X86_64
