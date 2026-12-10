import Proofs.BlsFpPow.X86StandardChildInvocation
import Proofs.X86_64.Memory64

namespace Crypto.BlsFpPow.X86_64.Standard.StandardCall

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

def productOutput (base : Val) (site : Site) (s : Cpu) : Cpu :=
  execute Crypto.BlsFpMul.X86_64.StandardCall.stagedCode (entryState false base site s)

private theorem child_entry {base : Val} (c : Invocation false base) (site : Site) (s : Cpu) (dst lhs rhs : Slot) (differentLeft : dst ≠ lhs) (differentRight : dst ≠ rhs)
    (args : ProductOperands c site s dst lhs rhs)
    (code : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) (entryState false base site s)) :
    (child_invocation c site s dst lhs rhs differentLeft differentRight args code).cpu = entryState false base site s := rfl

private theorem child_grants_eq {base : Val} (c : Invocation false base) (site : Site) (s : Cpu) (dst lhs rhs : Slot) (differentLeft : dst ≠ lhs) (differentRight : dst ≠ rhs)
    (args : ProductOperands c site s dst lhs rhs)
    (code : Crypto.BlsFpMul.X86_64.StandardCall.loaded (calleeBase false base) (entryState false base site s)) :
    (child_invocation c site s dst lhs rhs differentLeft differentRight args code).authority = childAuthority (calleeBase false base) (entryState false base site s) c.authority := rfl

structure ProductResult (base : Val) (site : Site) (s t : Cpu) (answer : Crypto.BlsFpNeg.Words) : Prop where
  result : Crypto.BlsFpMul.X86_64.StandardCall.NativeResult (entryState false base site s) t answer
  left : Crypto.BlsFpMul.X86_64.StandardCall.wordsAt (Crypto.BlsFpMul.X86_64.StandardCall.afterSave (entryState false base site s)).mem
      ((entryState false base site s).regs.get .rdi) =
    Crypto.BlsFpMul.X86_64.StandardCall.wordsAt (entryState false base site s).mem ((entryState false base site s).regs.get .rdi)
  right : Crypto.BlsFpMul.X86_64.StandardCall.wordsAt (Crypto.BlsFpMul.X86_64.StandardCall.afterSave (entryState false base site s)).mem
      ((entryState false base site s).regs.get .rsi) =
    Crypto.BlsFpMul.X86_64.StandardCall.wordsAt (entryState false base site s).mem ((entryState false base site s).regs.get .rsi)
  returnPC : t.rip = returnAddress base site
  stack : t.regs.get .rsp = s.regs.get .rsp
  frame : ∀ p, ¬(Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion (entryState false base site s)).Contains p →
    ¬(Crypto.BlsFpMul.X86_64.StandardCall.resultRegion (entryState false base site s)).Contains p →
    t.mem.read p = (entryState false base site s).mem.read p

theorem ProductResult.value {base : Val} {site : Site} {s t : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (r : ProductResult base site s t answer) :
    answer.value = Crypto.BlsFpMul.referenceValue
      (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs (entryState false base site s).mem (s.regs.get .rdi)).value
      (Crypto.BlsFpMul.X86_64.StandardCall.readLimbs (entryState false base site s).mem (s.regs.get .rsi)).value := by
  have expected := r.result.value
  rw [r.left, r.right, Crypto.BlsFpMul.X86_64.StandardCall.pack_words, Crypto.BlsFpMul.X86_64.StandardCall.pack_words,
    child_register false base site s .rdi (by decide), child_register false base site s .rsi (by decide)] at expected
  exact expected

theorem ProductResult.written {base : Val} {site : Site} {s t : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (r : ProductResult base site s t answer) : Crypto.BlsFpMul.X86_64.StandardCall.readLimbs t.mem (s.regs.get .rdx) = answer := by
  have memory := r.result.memory
  rw [child_register false base site s .rdx (by decide)] at memory
  have limb (i : Fin 6) : t.mem.readSize .q (s.regs.get .rdx + BitVec.ofNat 64 (8 * i.val)) =
      Crypto.BlsFpNeg.ARM64.nthWord answer i.val := by
    rw [Crypto.X86_64.byteView_read64, memory]
    exact Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := limb 0
  have b := limb 1
  have d := limb 2
  have e := limb 3
  have f := limb 4
  have g := limb 5
  cases answer
  simp [Crypto.BlsFpMul.X86_64.StandardCall.readLimbs, Crypto.BlsFpNeg.ARM64.nthWord] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

theorem child_frame {base : Val} (site : Site) {s out : Cpu} {answer : Crypto.BlsFpNeg.Words}
    (scratch : (Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion (entryState false base site s)).Valid)
    (destination : (Crypto.BlsFpMul.X86_64.StandardCall.resultRegion (entryState false base site s)).Valid)
    (done : Crypto.BlsFpMul.X86_64.StandardCall.NativeResult (entryState false base site s) out answer) :
    ∀ p, ¬(Crypto.BlsFpMul.X86_64.StandardCall.scratchRegion (entryState false base site s)).Contains p →
      ¬(Crypto.BlsFpMul.X86_64.StandardCall.resultRegion (entryState false base site s)).Contains p →
      out.mem.read p = (entryState false base site s).mem.read p := by
  let entry := entryState false base site s
  intro p outsideStack outsideResult
  have pastStack := Crypto.ARM64.Imported.caller_outside_delta _ scratch p outsideStack
  have pastResult := Crypto.ARM64.Imported.caller_outside_delta _ destination p outsideResult
  have frame : (Crypto.X86_64.byteView out.mem).cells p = (Crypto.X86_64.byteView entry.mem).cells p := by
    rw [done.memory]
    exact (Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _ pastResult).trans
      (Crypto.BlsFpMul.X86_64.StandardCall.pushed_byte entry p pastStack)
  simpa only [Crypto.X86_64.byteView_read] using Crypto.ARM64.Imported.read8_of_cell p frame

def productEvents (base : Val) (site : Site) (s : Cpu) : List Event :=
  [callEvents false site s] ++ Crypto.BlsFpMul.X86_64.StandardCall.observe Crypto.BlsFpMul.X86_64.StandardCall.stagedCode (entryState false base site s)

end Crypto.BlsFpPow.X86_64.Standard.StandardCall
