import Proofs.BlsFp2Inverse.X86ScalarFinish

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFp2Inverse.ARM64 (valueAt MemoryStep)
open Crypto.BlsFp2Mul (FieldWrite fieldRegion)
open Crypto.BlsFpNeg (modulus negateWords ofLE_words neg_mask_eq_reference Valid Result)
open Crypto.BlsFpNeg.X86_64 (memoryWords writeWords)
open Crypto.BlsFpNeg.X86_64.Standard (fullCode)
open Crypto.ChaCha20.X86_64 (execute)

def prefixTrace (fast : Bool) (site : Site) (s : Cpu) (setup : List Event) : List Event :=
  setup ++ [((actualArgs site s).rip, callFor fast site, [callAccess (actualArgs site s)])]

def AddReplay (fast : Bool) (base : Val) (a : Authority) (s : Cpu) (trace : List Event) :=
  Crypto.P256.ModAdd.X86_64.Replay (codeBytes fast .add) (codeBase fast base .add)
    a s Crypto.BlsFpAdd.X86_64.Standard.fullCode trace (execute Crypto.BlsFpAdd.X86_64.Standard.fullCode s)

def NegReplay (fast : Bool) (base : Val) (a : Authority) (s : Cpu) (trace : List Event) :=
  Crypto.BlsFpNeg.X86_64.Standard.ActualRules.Replay (codeBytes fast .negate) (codeBase fast base .negate)
    a s fullCode trace (execute fullCode s)

theorem run_add_stage {base : Val} {c : Invocation fast base} {s : Cpu}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (ctx : CallContext c s)
    (pc : s.rip = base + BitVec.ofNat 64 (setupOffset .norm))
    (left : valueAt (layout c.cpu) (byteView s.mem) (.temporary 0) < modulus)
    (right : valueAt (layout c.cpu) (byteView s.mem) (.temporary 48) < modulus) :
    ∃ out setup child,
      Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base c.authority s (arguments .norm) setup (actualArgs .norm s) ∧
      AddReplay fast base c.authority (actualEntry fast .norm base s) child ∧
      LinkedReplay (family fast base) c.authority s (prefixTrace fast .norm s setup ++ child) out ∧
      Stage c .norm s out := by
  obtain ⟨setup, prep, leading⟩ := prepare c .norm (ctx.loaded .wrapper) live pc ptrs.work
  have childCtx := keep_context ctx leading
  have regs := child_registers (fast := fast) .norm base ptrs live
  have src : (actualEntry fast .norm base s).regs.get .rdi = ((Slot.temporary 0).area (layout c.cpu)).base ∧
    (actualEntry fast .norm base s).regs.get .rsi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  obtain ⟨child, run, replay, ⟨result⟩, saved⟩ := add_run regs childCtx
    (by rw [memory_words, src.1, entry_value (fast := fast) .norm ptrs live (.temporary 0) (by decide)]; exact left)
    (by rw [memory_words, src.2, entry_value (fast := fast) .norm ptrs live (.temporary 48) (by decide)]; exact right)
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

private theorem negate_keeps (s : Cpu) (live : s.ms = none) (r : GPR)
    (kept : r ∉ Crypto.BlsFpNeg.X86_64.Standard.ActualRules.clobbers)
    (sp : r ≠ .rsp) (ax : r ≠ .rax) (di : r ≠ .rdi) (si : r ≠ .rsi) :
    (execute fullCode s).regs.get r = s.regs.get r := by
  open Crypto.BlsFpNeg.X86_64.Standard in
  let mid := execute entryMoves s
  have alive := (prefix_effect s live).2.2.2.2.1
  have same := body_frame body mid alive (fun _ h => h) r kept
  have prefixKept := prefix_preserves s live r ax di si
  change (execute (entryMoves ++ body ++ [zeroStatus, Crypto.ChaCha20.X86_64.returnInstr]) s).regs.get r = _
  rw [Crypto.Poly1305.X86_64.execute_append, Crypto.Poly1305.X86_64.execute_append]
  simp only [execute, List.foldl_cons, List.foldl_nil]
  change (step Crypto.ChaCha20.X86_64.returnInstr (step zeroStatus (execute body mid))).regs.get r = _
  rw [return_keeps _ _ sp]
  have cleared (t : Cpu) : (step zeroStatus t).regs.get r = t.regs.get r := by
    unfold zeroStatus
    cases stop : t.stopped <;>
      simp [step, stop, Op.lockIllegal, Operand.locked, Cpu.setReg, Cpu.setRip, Regs.get_set_ne,
        Value.writeView, ax.symm, wellFormed2, Operand.isMem, Cpu.undefBit, Cpu.setFlags,
        Cpu.writeOperand, Cpu.halt]
  exact (cleared _).trans (same.trans prefixKept)

theorem run_negate_stage {base : Val} {c : Invocation fast base} {s : Cpu}
    (ptrs : WrapperPointers c.cpu s) (live : s.ms = none) (ctx : CallContext c s)
    (pc : s.rip = base + BitVec.ofNat 64 (setupOffset .imag))
    (valid : valueAt (layout c.cpu) (byteView s.mem) (.temporary 48) < modulus) :
    ∃ out setup child,
      Crypto.Poly1305.X86_64.Replay (codeBytes fast .wrapper) base c.authority s (arguments .imag) setup (actualArgs .imag s) ∧
      NegReplay fast base c.authority (actualEntry fast .imag base s) child ∧
      LinkedReplay (family fast base) c.authority s (prefixTrace fast .imag s setup ++ child) out ∧
      Stage c .imag s out := by
  let entry := actualEntry fast .imag base s
  let out := execute fullCode entry
  obtain ⟨setup, prep, leading⟩ := prepare c .imag (ctx.loaded .wrapper) live pc ptrs.work
  have childCtx := keep_context ctx leading
  have regs := child_registers (fast := fast) .imag base ptrs live
  have src : entry.regs.get .rdi = ((Slot.temporary 48).area (layout c.cpu)).base := by
    simpa [Site.sources] using regs.sources
  have dst : entry.regs.get .rsi = ((Slot.output 48).area (layout c.cpu)).base := regs.dest
  have left : (memoryWords entry (entry.regs.get .rdi)).value =
      valueAt (layout c.cpu) (byteView s.mem) (.temporary 48) := by
    rw [memory_words, src]
    exact entry_value (fast := fast) .imag ptrs live (.temporary 48) (by decide)
  have bound : (memoryWords entry (entry.regs.get .rdi)).value < modulus := left.symm ▸ valid
  obtain ⟨child, run, replay, written, running, returns, sp⟩ := negate_run regs childCtx bound
  have whole := leading.append run
  have ref := negate_numeric _ bound
  rw [left] at ref
  have write : FieldWrite (byteView entry.mem) (byteView out.mem)
      ((Slot.output 48).area (layout c.cpu)).base (negateWords (memoryWords entry (entry.regs.get .rdi))) := by
    rw [written, dst]
    exact FieldWrite.of_store _ _ _ (slot_valid (valid_layout c) (.output 48) (by decide))
  have step := memory_step_of_field (site := .imag) write ref (entry_byte_view .imag ptrs live)
  have srcKept : out.regs.get .rbp = s.regs.get .rbp :=
    (negate_keeps entry regs.live .rbp (by decide +kernel) (by decide) (by decide) (by decide) (by decide)).trans regs.input
  have dstKept : out.regs.get .rbx = s.regs.get .rbx :=
    (negate_keeps entry regs.live .rbx (by decide +kernel) (by decide) (by decide) (by decide) (by decide)).trans regs.output
  exact ⟨out, setup, child, prep, replay, whole,
    ⟨⟨sp, srcKept.trans ptrs.input, dstKept.trans ptrs.output⟩,
      keep_context ctx whole, returns, running, step⟩⟩

end Crypto.BlsFp2Inverse.X86_64
