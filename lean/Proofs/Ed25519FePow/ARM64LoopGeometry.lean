import Proofs.Ed25519FePow.ARM64Latch
import Proofs.Ed25519FePow.ARM64FreshEntry

namespace Crypto.Ed25519.FePow.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_sub InstructionObservation)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch)
open Crypto.X25519.Invert.ARM64 (shift_effect)

theorem mulOutput_keeps_saved (square : Bool) (s : State) (r : Fin 3) :
    let k := BitVec.ofNat 5 (19 + r.val)
    (mulOutput square s).readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  let kept (i : Nat) := i == 19 || i == 20 || i == 21
  let k := BitVec.ofNat 5 (19 + r.val)
  have good : ∀ i : Fin 3, kept (BitVec.ofNat 5 (19 + i.val)).toNat = true := by decide +kernel
  have args : ∀ sq, (mulArgs sq).all (Crypto.AES128CTR.ARM64.preservesRegisters kept) = true := by
    decide +kernel
  have body : Crypto.Ed25519.FeMul.ARM64.program.all
      (Crypto.AES128CTR.ARM64.preservesRegisters kept) = true := by decide +kernel
  have init := (decoded_register_frame kept (mulArgs square) s (args square)).regs k (good r)
  have finish := (decoded_register_frame kept Crypto.Ed25519.FeMul.ARM64.program
    (mulEntry square s) body).regs k (good r)
  have call : (mulEntry square s).readReg64 (.gpr k) = (mulSite square s).readReg64 (.gpr k) := by
    have ranges : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
    rcases ranges r with rfl | rfl | rfl <;> rfl
  exact finish.trans (call.trans init)

private theorem probe_keeps_saved (s : State) (r : Fin 3) :
    let k := BitVec.ofNat 5 (19 + r.val)
    (powerChosen s).readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  let kept (i : Nat) := i == 19 || i == 20 || i == 21
  let k := BitVec.ofNat 5 (19 + r.val)
  have good : ∀ i : Fin 3, kept (BitVec.ofNat 5 (19 + i.val)).toNat = true := by decide +kernel
  have ranges : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide +kernel
  have load := (decoded_register_frame kept powerProbeLoad s (by decide +kernel)).regs k (good r)
  have shift : (powerShifted s).readReg64 (.gpr k) = (powerLoaded s).readReg64 (.gpr k) := by
    rw [powerShifted, shift_effect]
    rcases ranges r with rfl | rfl | rfl <;> rfl
  have branch : (powerChosen s).readReg64 (.gpr k) = (powerShifted s).readReg64 (.gpr k) := by
    rw [powerChosen, skip_effect]
    split <;> rfl
  exact branch.trans (shift.trans load)

theorem joined_keeps_saved (base : Word) (s : State) (r : Fin 3) :
    let k := BitVec.ofNat 5 (19 + r.val)
    (joined base s).readReg64 (.gpr k) = s.readReg64 (.gpr k) := by
  let kept (i : Nat) := i == 19 || i == 20 || i == 21
  let k := BitVec.ofNat 5 (19 + r.val)
  have good : ∀ i : Fin 3, kept (BitVec.ofNat 5 (19 + i.val)).toNat = true := by decide +kernel
  have ready := (probe_keeps_saved (mulOutput true s) r).trans (mulOutput_keeps_saved true s r)
  change (joined base s).readReg64 (.gpr k) = _
  unfold joined
  split
  · have jump (t : State) : (runDecoded [.b 20#64] t).readReg64 (.gpr k) =
        t.readReg64 (.gpr k) := rfl
    exact (jump _).trans ((mulOutput_keeps_saved false (afterProbe s) r).trans ready)
  · exact ((decoded_register_frame kept powerSquareCopy (afterProbe s) (by decide +kernel)).regs
      k (good r)).trans ready

theorem joined_stack {base : Word} {s : State} {index : Fin 255} {e : Nat}
    (ready : RoundValues base s index e) : (joined base s).sp = s.sp := by
  have probe : (afterProbe s).sp = s.sp :=
    (probe_stack _).trans (mulOutput_exact ready.square).2.1
  have site : (afterProbe s).pc = base + (if e.testBit index.val then 104#64 else 124#64) := by
    rw [show (afterProbe s).pc = _ from (power_chosen _ index e ready.bit).1, ready.squareReturn]
    cases e.testBit index.val <;> simp [BitVec.add_assoc]
  cases bit : e.testBit index.val
  · rw [bit] at site
    have missing : (afterProbe s).pc ≠ base + 104#64 := by rw [site]; simp
    rw [joined, if_neg missing]
    exact ((squareCopy_effect _ (ready.copy bit)).2.1).trans probe
  · rw [bit] at site
    have hit : (afterProbe s).pc = base + 104#64 := site
    rw [joined, if_pos hit]
    have jump (t : State) : (runDecoded [.b 20#64] t).sp = t.sp := rfl
    exact (jump _).trans ((mulOutput_exact (ready.product bit)).2.1.trans probe)

theorem round_control {base : Word} {s : State} {index : Fin 255} {e : Nat}
    (ready : RoundValues base s index e) (counter : s.readReg64 .x20 = BitVec.ofNat 64 index.val)
    (pc : s.pc = base + 72#64) (live : s.status = .Running)
    (text : (powerProgram base).CodeLoaded s.mem)
    (child : (imageAt base .multiplier).CodeLoaded s.mem) :
    (round base s).pc = base + (if 0 < index.val then 72#64 else 148#64) ∧
    (round base s).readReg64 .x20 = BitVec.ofNat 64 index.val - 1#64 ∧
    (round base s).sp = s.sp ∧
    (round base s).readReg64 .x21 = s.readReg64 .x21 ∧
    (round base s).readReg64 .x19 = s.readReg64 .x19 := by
  obtain ⟨_, site⟩ := round_joined ready pc live text child
  have indexAt : (joined base s).readReg64 .x20 = BitVec.ofNat 64 index.val :=
    (joined_keeps_saved base s 1).trans counter
  have latchFrame := decoded_register_frame (fun r => r == 19 || r == 21)
    powerLatch (joined base s) (by decide +kernel)
  refine ⟨?_, (latch_counter _).trans (congrArg (· - 1#64) indexAt),
    (latch_frame _).2.trans (joined_stack ready), ?_, ?_⟩
  · unfold round
    rw [latch_site _ index indexAt, site]
    by_cases more : 0 < index.val <;> simp only [more, if_true, if_false] <;> bv_omega
  · exact (latchFrame.regs 21 (by decide)).trans (joined_keeps_saved base s 2)
  · exact (latchFrame.regs 19 (by decide)).trans (joined_keeps_saved base s 0)

end Crypto.Ed25519.FePow.ARM64
