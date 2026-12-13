import Proofs.X86_64.SHACaller
import Proofs.X86_64.PlatformFrame

namespace Crypto.X86_64.SHA

open X86

/-- The preserved architectural fields outside the core ABI's volatile
registers and arithmetic status flags. -/
def stablePlatform (s : Cpu) := (s.fsBase, s.gsBase, s.mxcsr, s.mmx, s.flags.df)

private inductive PlatformOp : Op → Type where
  | vload : ∀ k d a, PlatformOp (.vload k d a)
  | vstore : ∀ k a d, PlatformOp (.vstore k a d)
  | vmov : ∀ k d s, PlatformOp (.vmov k d s)
  | vshuf : ∀ k d s imm, PlatformOp (.vshuf k d s imm)
  | vshufb : ∀ d s, PlatformOp (.vshufb d s)
  | valignr : ∀ d s imm, PlatformOp (.valignr d s imm)
  | vsha : ∀ k d s, PlatformOp (.vsha k d s)
  | mov : ∀ sz d s, PlatformOp (.mov sz d s)
  | movx : ∀ k dsz ssz d s, PlatformOp (.movx k dsz ssz d s)
  | bin : ∀ k sz d s, PlatformOp (.bin k sz d s)
  | un : ∀ k sz d, PlatformOp (.un k sz d)
  | shift : ∀ k sz d amt, PlatformOp (.shift k sz d amt)
  | lea : ∀ sz d ea, PlatformOp (.lea sz d ea)
  | bswap : ∀ sz d, PlatformOp (.bswap sz d)
  | jcc : ∀ c d, PlatformOp (.jcc c d)
  | jmp : ∀ d, PlatformOp (.jmp (.rel d))
  | ret : PlatformOp (.ret)
  | addd : ∀ d s, PlatformOp (.vbin .addd d s)
  | xor : ∀ d s, PlatformOp (.vbin .xor d s)
  | unpckhq : ∀ d s, PlatformOp (.vbin .unpckhq d s)
  | unpcklq : ∀ d s, PlatformOp (.vbin .unpcklq d s)

private def classify : (op : Op) → Option (PlatformOp op)
  | .vload k d a => some (.vload k d a)
  | .vstore k a d => some (.vstore k a d)
  | .vmov k d s => some (.vmov k d s)
  | .vshuf k d s imm => some (.vshuf k d s imm)
  | .vshufb d s => some (.vshufb d s)
  | .valignr d s imm => some (.valignr d s imm)
  | .vsha k d s => some (.vsha k d s)
  | .mov sz d s => some (.mov sz d s)
  | .movx k dsz ssz d s => some (.movx k dsz ssz d s)
  | .bin k sz d s => some (.bin k sz d s)
  | .un k sz d => some (.un k sz d)
  | .shift k sz d amt => some (.shift k sz d amt)
  | .lea sz d ea => some (.lea sz d ea)
  | .bswap sz d => some (.bswap sz d)
  | .jcc c d => some (.jcc c d)
  | .jmp (.rel d) => some (.jmp d)
  | .ret => some .ret
  | .vbin .addd d s => some (.addd d s)
  | .vbin .xor d s => some (.xor d s)
  | .vbin .unpckhq d s => some (.unpckhq d s)
  | .vbin .unpcklq d s => some (.unpcklq d s)
  | _ => none

def platformForm (i : Instr) : Bool := (classify i.op).isSome

private theorem halt_stable (s : Cpu) (e : MsErr) : stablePlatform (s.halt e) = stablePlatform s := by
  cases h : s.ms <;> simp [Cpu.halt, h, stablePlatform]

private theorem write_stable (s : Cpu) (sz : Size) (nr : Val) (dst : Operand) (value : Val) :
    stablePlatform (s.writeOperand sz nr dst value) = stablePlatform s := by
  cases dst <;> first | rfl | exact halt_stable _ _

private theorem flags_stable (s : Cpu) (f : X86.Flags) (df : f.df = s.flags.df) :
    stablePlatform (s.setFlags f) = stablePlatform s := by simp [stablePlatform, Cpu.setFlags, df]

private theorem checked_stable (s : Cpu) (addr : Val) : stablePlatform (s.setRipChecked addr) = stablePlatform s := by
  unfold Cpu.setRipChecked
  split <;> first | rfl | exact halt_stable _ _

attribute [local irreducible] X86.step

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2500000 in
private theorem step_stable (i : Instr) (s : Cpu) (allowed : platformForm i = true) :
    stablePlatform (X86.step i s) = stablePlatform s := by
  by_cases stopped : s.stopped = true
  · rw [X86.step_stopped _ _ stopped]
  have live : s.stopped = false := Bool.eq_false_iff.mpr stopped
  rcases i with ⟨op,len⟩
  change (classify op).isSome = true at allowed
  cases h : classify op with
  | none => rw [h] at allowed; contradiction
  | some form =>
    cases form
    all_goals try cases ‹BinKind›
    all_goals try cases ‹UnKind›
    all_goals try cases ‹ShiftKind›
    all_goals simp only [X86.step, live, vbinFlags,
      show VBinKind.addd.isMinMax = false from rfl, show VBinKind.xor.isMinMax = false from rfl,
      show VBinKind.unpckhq.isMinMax = false from rfl, show VBinKind.unpcklq.isMinMax = false from rfl,
      Bool.false_eq_true, if_false, Cpu.withSimd_zero]
    all_goals repeat' first | rfl | exact halt_stable _ _ | exact checked_stable _ _ | exact write_stable _ _ _ _ _ |
      (apply flags_stable; rfl) | (split <;> try simp only [halt_stable, write_stable])

private theorem blocks (n : Nat) : (blockLoopCode n).all platformForm = true := by
  have check : (blockLoopCode 1).all platformForm = true := by decide +kernel
  simp only [blockLoopCode, List.all_append, Bool.and_eq_true] at check
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    simp only [blockLoopCode, List.all_append, Bool.and_eq_true, ih, and_true]
    exact check.1

private theorem copy (n : Nat) : (copyPrefixCode n).all platformForm = true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [copyPrefixCode, List.replicate_succ, List.flatten_cons, List.all_append, Bool.and_eq_true]
    exact ⟨by decide +kernel, ih⟩

private theorem suffix (n : Nat) : (suffixCode n).all platformForm = true := by
  rw [suffixCode_cases]
  split <;> decide +kernel

theorem native_tape_platform (data : ByteArray) : (nativeCallCode data).all platformForm = true := by
  simp only [nativeCallCode, preparedCallCode, paddingCode, preparedLoopsCode, List.all_append, Bool.and_eq_true,
    blocks, copy, suffix, true_and]
  all_goals decide +kernel

theorem LoadedSteps.platform {base code s out} (ran : LoadedSteps base code s out)
    (forms : code.all platformForm = true) : stablePlatform out = stablePlatform s := by
  induction ran with
  | nil => rfl
  | @cons i rest s mid out fetched executed more ih =>
    obtain ⟨form,tail⟩ := (show platformForm i = true ∧ rest.all platformForm = true by
      simpa only [List.all_cons, Bool.and_eq_true] using forms)
    cases live : s.stopped with
    | true => simp [stepLoaded, live, guard] at executed
    | false =>
      have h : X86.step i s = mid := by simpa [stepLoaded, live, fetched, guard] using executed
      exact (ih tail).trans (h ▸ step_stable i s form)

theorem native_platform {base s data} (entry : NativeEntry base s data) :
    ∃ out, LoadedSteps base (nativeCallCode data) s out ∧ NativeResult s out data ∧
      stablePlatform out = stablePlatform s := by
  obtain ⟨out,ran,result⟩ := native_call base s data entry
  exact ⟨out,ran,result,ran.platform (native_tape_platform data)⟩

end Crypto.X86_64.SHA
