import Proofs.BlsFp2Sqrt.X86Invocation

namespace Crypto.BlsFp2Sqrt.X86_64

variable [build : SqrtBuild]

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (Event MemoryEffect ObservedByte ReadsAgree platformState)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.Poly1305.X86_64 (localAccesses localAccesses_overlay)

private abbrev inherited := BlsFp2Inverse.X86_64.family build.adx 0#64

def childImage : Image → BlsFp2Inverse.X86_64.Image
  | .wrapper => .wrapper
  | .multiply => .multiply
  | .addition => .add
  | .power => .power
  | .inverse => .inverse

def decoder : Image → Array UInt8 → Option Instr
  | .wrapper => decodeChunk
  | i => inherited.decoder (childImage i)

/-- SETE writes the low byte of a register. Its observation is empty. -/
def wrapperObserves (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  match i.op with
  | .setcc .e (.reg _ false) => some []
  | .bin .test .b (.reg _ false) (.reg _ false) => some []
  | _ => localAccesses s i

def observes : Image → Cpu → Instr → Option (List DataAccess)
  | .wrapper => wrapperObserves
  | i => inherited.observes (childImage i)

private theorem wrapper_overlay (s : Cpu) (m : Mem) (i : Instr) :
    wrapperObserves {s with mem := m} i = wrapperObserves s i := by
  unfold wrapperObserves
  split <;> first | rfl | exact localAccesses_overlay s m i

inductive Form : Image → Instr → Prop where
  | ordinary {i} : Crypto.X25519.Invert.X86_64.LinkedForm i →
      (∀ r, i.op ≠ .setcc .e (.reg r)) →
      (∀ l r, i.op ≠ .bin .test .b (.reg l) (.reg r)) → Form .wrapper i
  | setEqual (r : GPR) (n : Nat) : Form .wrapper ⟨.setcc .e (.reg r), n⟩
  | testByte (l r : GPR) (n : Nat) : Form .wrapper ⟨.bin .test .b (.reg l) (.reg r), n⟩
  | selectEqual (d r : GPR) (n : Nat) : Form .wrapper ⟨.cmov .e .q d (.reg r), n⟩
  | mul {i} : inherited.form .multiply i → Form .multiply i
  | add {i} : inherited.form .add i → Form .addition i
  | pow {i} : inherited.form .power i → Form .power i
  | inv {i} : inherited.form .inverse i → Form .inverse i

private theorem ordinary_observes {s : Cpu} {i : Instr}
    (noSet : ∀ r, i.op ≠ .setcc .e (.reg r))
    (noTest : ∀ l r, i.op ≠ .bin .test .b (.reg l) (.reg r)) :
    wrapperObserves s i = localAccesses s i := by
  unfold wrapperObserves
  split
  · rename_i r eq
    exact (noSet r eq).elim
  · rename_i l r eq
    exact (noTest l r eq).elim
  · rfl

private theorem effect {image : Image} {i : Instr} (f : Form image i) (s : Cpu) (m : Mem)
    (data : List DataAccess) (live : s.ms = none) (seen : observes image s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ e : MemoryEffect, (∀ p, e.touches p → ObservedByte data true p) ∧
      (step i s).mem = e.apply s.mem ∧ step i {s with mem := m} = {step i s with mem := e.apply m} := by
  cases f with
  | ordinary shape noSet noTest =>
    exact shape.memory_effect s m data live ((ordinary_observes noSet noTest).symm.trans seen) reads
  | setEqual r n =>
    rw [step_setcc_reg .e r live, step_setcc_reg .e r (by exact live)]
    exact ⟨.none, fun _ h => h.elim, rfl, rfl⟩
  | testByte l r n =>
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
        Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, MemoryEffect.apply]
  | selectEqual d r n =>
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cc.eval,
        Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, MemoryEffect.apply]
  | mul shape => exact inherited.memory_effect shape s m data live seen reads
  | add shape => exact inherited.memory_effect shape s m data live seen reads
  | pow shape => exact inherited.memory_effect shape s m data live seen reads
  | inv shape => exact inherited.memory_effect shape s m data live seen reads

private theorem preserves_platform {image : Image} {i : Instr} (f : Form image i) (s : Cpu)
    (live : s.ms = none) : platformState (step i s) = platformState s := by
  cases f with
  | ordinary form => exact Crypto.X25519.Invert.X86_64.linked_platform form s live
  | setEqual r n => rw [step_setcc_reg .e r live]; rfl
  | testByte l r n =>
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
      Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, platformState, Flags.logic, Flags.fromResult]
  | selectEqual d r n =>
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cc.eval,
      Cpu.readOperand, Cpu.getReg, Cpu.setReg, Cpu.setRip, platformState]
  | mul shape => exact inherited.platform shape s live
  | add shape => exact inherited.platform shape s live
  | pow shape => exact inherited.platform shape s live
  | inv shape => exact inherited.platform shape s live

/-- Only the executable prefix reaches the return. The binder still seals the
    padding bytes and the borrow protects the whole linked symbol. -/
def executionBytes : Image → List (Array UInt8)
  | .wrapper => instructionBytes
  | i => codeBytes i

def family (base : Val) : Family Image where
  bytes := executionBytes
  address := codeBase base
  decoder := decoder
  form := Form
  observes := observes
  observes_overlay r s m i := by
    cases r
    · exact wrapper_overlay s m i
    all_goals exact inherited.observes_overlay _ s m i
  memory_effect := effect
  platform := preserves_platform

end Crypto.BlsFp2Sqrt.X86_64
