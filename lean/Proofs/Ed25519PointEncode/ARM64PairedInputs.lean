import Proofs.Ed25519PointEncode.ARM64ReferenceExecution
import Proofs.Ed25519FePow.ARM64FreshPaired

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)

structure SamePublic {base : Word} (c d : Invocation base) : Prop where
  stack : c.cpu.sp = d.cpu.sp
  source : (inputRegion c.cpu).base = (inputRegion d.cpu).base
  destination : (outputRegion c.cpu).base = (outputRegion d.cpu).base
  link : c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

theorem powerPublic {base : Word} {c d : Invocation base} (same : SamePublic c d) :
    Crypto.Ed25519.FePow.ARM64.SamePublic (childPower c) (childPower d) := by
  have a := powerEntry_arguments c
  have b := powerEntry_arguments d
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (powerEntry c.cpu).sp = (powerEntry d.cpu).sp
    rw [a.stack, b.stack, same.stack]
  · change (powerEntry c.cpu).readReg64 .x0 = (powerEntry d.cpu).readReg64 .x0
    rw [a.z, b.z]
    exact congrArg (· + 64#64) same.source
  · change (powerEntry c.cpu).readReg64 .x1 = (powerEntry d.cpu).readReg64 .x1
    rw [a.exponent, b.exponent, c.entry, d.entry]
  · change fieldAt (powerEntry c.cpu) (Crypto.Ed25519.FePow.ARM64.exponentArea (powerEntry c.cpu)).base =
      fieldAt (powerEntry d.cpu) (Crypto.Ed25519.FePow.ARM64.exponentArea (powerEntry d.cpu)).base
    rw [show (Crypto.Ed25519.FePow.ARM64.exponentArea (powerEntry c.cpu)).base = _ from congrArg Crypto.Baseline.Region.base (exponentIdentity c),
      show (Crypto.Ed25519.FePow.ARM64.exponentArea (powerEntry d.cpu)).base = _ from congrArg Crypto.Baseline.Region.base (exponentIdentity d)]
    exact (exponentKept c).trans (exponentKept d).symm
  · change (powerEntry c.cpu).readReg64 .x2 = (powerEntry d.cpu).readReg64 .x2
    rw [a.inverse, b.inverse, same.stack]
  · change (powerEntry c.cpu).readReg64 .lr = (powerEntry d.cpu).readReg64 .lr
    rw [a.link, b.link, c.entry, d.entry]

theorem fieldPublic {base : Word} {c d : Invocation base} (same : SamePublic c d)
    {s t : State} {stage : FieldStage} (left : FieldTail c s stage) (right : FieldTail d t stage) :
    (stage.enter s).pc = (stage.enter t).pc ∧ (stage.enter s).sp = (stage.enter t).sp ∧
      (stage.enter s).readReg64 .x0 = (stage.enter t).readReg64 .x0 ∧
      (stage.enter s).readReg64 .x1 = (stage.enter t).readReg64 .x1 ∧
      (stage.enter s).readReg64 .lr = (stage.enter t).readReg64 .lr := by
  obtain ⟨a0, a1, _, _, asp, _, _, apc, alr⟩ := stage.arguments s
  obtain ⟨b0, b1, _, _, bsp, _, _, bpc, blr⟩ := stage.arguments t
  have pc := left.pc.trans right.pc.symm
  have sp := left.stack.trans ((congrArg (· - 192#64) same.stack).trans right.stack.symm)
  have point := left.point.trans (same.source.trans right.point.symm)
  rw [apc, bpc, alr, blr, asp, bsp, a0, b0, a1, b1, pc, sp]
  cases stage <;> simp [FieldStage.operand1, FieldStage.operand2, point, sp]

theorem quietTracePublic {code : List Instr} {s t : State} (same : s.pc = t.pc) (stack : s.sp = t.sp)
    (silent : ∀ i ∈ code, ∀ u, dataAccesses i u = [])
    (straight : ∀ i ∈ code, ∀ u, (execute i u).pc = u.pc + 4#64 ∧ (execute i u).sp = u.sp) :
    decodedEvents code s = decodedEvents code t := by
  induction code generalizing s t with
  | nil => rfl
  | cons op rest ih =>
    have a := straight op List.mem_cons_self s
    have b := straight op List.mem_cons_self t
    have next := ih (s := execute op s) (t := execute op t)
      (a.1.trans ((congrArg (· + 4#64) same).trans b.1.symm)) (a.2.trans (stack.trans b.2.symm))
      (fun i h => silent i (List.mem_cons_of_mem _ h)) (fun i h => straight i (List.mem_cons_of_mem _ h))
    change instructionObservation op s :: decodedEvents rest (execute op s) =
      instructionObservation op t :: decodedEvents rest (execute op t)
    rw [next]
    congr 1
    change InstructionObservation.mk s.pc (execute op s).pc s.sp (execute op s).sp (dataAccesses op s) =
      InstructionObservation.mk t.pc (execute op t).pc t.sp (execute op t).sp (dataAccesses op t)
    rw [a.1, a.2, b.1, b.2, same, stack, silent op List.mem_cons_self s, silent op List.mem_cons_self t]

end Crypto.Ed25519.PointEncode.ARM64
