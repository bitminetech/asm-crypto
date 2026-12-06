import Proofs.Ed25519PublicKey.X86CallerPowerMultiply
import Proofs.Ed25519PublicKey.X86CallerPowerProbe

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.ARM64.Imported (address_delta)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X25519.Mul.X86_64 (stackBase)
open Crypto.X25519.Invert.X86_64 (shiftByCL testLowBit shift_data test_data)
open Crypto.ChaCha20.X86_64 (execute)

structure PowerMultiplyValue (product : Bool) (s : Cpu) : Prop where
  destination : (powerMultiplyEntry product s).regs.get .rdi = s.regs.get .rsp + 32#64
  left : fieldAt (powerMultiplyEntry product s) ((powerMultiplyEntry product s).regs.get .rsi) = powerAccumulator s
  right : fieldAt (powerMultiplyEntry product s) ((powerMultiplyEntry product s).regs.get .rdx) =
    fieldAt s (s.regs.get .rsp + if product then 0#64 else 32#64)
  resultStack : (execute (fieldOperations .mul) (powerMultiplyEntry product s)).regs.get .rsp = s.regs.get .rsp
  original : fieldAt (execute (fieldOperations .mul) (powerMultiplyEntry product s)) (s.regs.get .rsp) =
    fieldAt s (s.regs.get .rsp)

private theorem powerCallDistance (sp : Val) (off j : Nat) (fit : off + j < 96) :
    (sp + BitVec.ofNat 64 off + BitVec.ofNat 64 j - (sp - 8#64)).toNat = 8 + off + j := by
  have address : sp = (sp - 8#64) + 8#64 := (BitVec.sub_add_cancel _ _).symm
  conv_lhs => arg 1; arg 1; arg 1; arg 1; rw [address]
  rw [BitVec.add_assoc, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
theorem powerMultiply_values {image product base auth s} (proof : BoundPowerMultiply image product base auth s)
    (live : s.ms = none) : PowerMultiplyValue product s := by
  let ready := powerMultiplyReady product s
  let call := powerMultiplyEntry product s
  let out := execute (fieldOperations .mul) call
  have args := powerMultiplyArguments product s live
  have regs := call_operands ready (powerMultiplyDisp product) proof.call.live proof.call.canonical
  have dest : call.regs.get .rdi = s.regs.get .rsp + 32#64 := regs.1.trans args.1
  have lhs : call.regs.get .rsi = s.regs.get .rsp + 32#64 := regs.2.1.trans args.2.1
  have rhs : call.regs.get .rdx = s.regs.get .rsp + (if product then 0#64 else 32#64) :=
    regs.2.2.1.trans args.2.2.1
  have sp : call.regs.get .rsp = s.regs.get .rsp - 8#64 :=
    proof.native.stack.trans (congrArg (· - 8#64) args.2.2.2.1)
  have mem : call.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (ready.rip + 5#64) := by
    rw [show call.mem = _ from regs.2.2.2.2.2, show ready.mem = _ from args.2.2.2.2.2.2,
      show ready.regs.get .rsp = _ from args.2.2.2.1]
  have reads (off : Nat) (fit : off ≤ 32) :
      fieldAt call (s.regs.get .rsp + BitVec.ofNat 64 off) = fieldAt s (s.regs.get .rsp + BitVec.ofNat 64 off) := by
    apply fieldAt_agrees
    intro j
    have away : 8 ≤ (s.regs.get .rsp + BitVec.ofNat 64 off + BitVec.ofNat 64 j.val -
        (s.regs.get .rsp - 8#64)).toNat := by
      rw [powerCallDistance _ off j.val (by have := j.isLt; omega)]
      omega
    apply congrArg (fun byte : BitVec 8 => some (none, byte))
    rw [mem]
    exact store64_outside _ _ _ _ away
  have same : fieldAt out (s.regs.get .rsp) = fieldAt call (s.regs.get .rsp) := by
    apply fieldAt_agrees
    intro j
    have hi := j.isLt
    apply proof.result.outside
    · rw [dest]
      exact slotGap _ j.val 32 (by omega) (by decide) 32 (by decide) (Or.inl hi)
    · intro _
      rw [stackBase, sp, BitVec.sub_sub]
      change 64 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 80#64)).toNat
      have dist : s.regs.get .rsp + BitVec.ofNat 64 j.val - (s.regs.get .rsp - 80#64) =
          BitVec.ofNat 64 (80 + j.val) := by
        apply BitVec.sub_eq_iff_eq_add.mpr
        rw [BitVec.ofNat_add, show BitVec.ofNat 64 80 = 80#64 from rfl, BitVec.add_comm _ (s.regs.get .rsp - 80#64),
          ← BitVec.add_assoc, BitVec.sub_add_cancel]
      rw [dist, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      omega
  refine ⟨dest, ?_, ?_, ?_, ?_⟩
  · rw [lhs]
    exact reads 32 (by decide)
  · rw [rhs]
    cases product
    · exact reads 32 (by decide)
    · exact reads 0 (by decide)
  · rw [show out.regs.get .rsp = _ from proof.result.stack, sp, BitVec.sub_add_cancel]
  · have atZero := reads 0 (by decide)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at atZero
    exact same.trans atZero

private theorem probeBranch_memory (s : Cpu) (live : s.ms = none) :
    (step ⟨.jcc .e 18#64, 2⟩ s).mem = s.mem := by
  by_cases taken : Cc.e.eval s.flags = true <;> by_cases target : canonical (s.rip + 2#64 + 18#64) = true <;>
    simp [step, Op.lockIllegal, Cpu.stopped, live, Cpu.setRipChecked, Cpu.halt, Cpu.setRip, taken, target]

set_option maxRecDepth 8192 in
theorem callerPowerProbe_memory (s : Cpu) (i : Fin 255) (live : (powerSquared s).ms = none)
    (index : (powerSquared s).regs.get .r12 = BitVec.ofNat 64 i.val) :
    (powerProbed s).mem = (powerSquared s).mem := by
  let load := powerProbeLoaded s
  let shift := powerProbeShifted s
  let test := step testLowBit shift
  have loaded := powerProbeLoad_effect (powerSquared s) i live index
  have shifted := shift_data load loaded.2.2.2.1
  have tested := test_data shift shifted.2.2.1
  exact (probeBranch_memory test tested.2.2.1).trans (tested.2.2.2.trans (shifted.2.2.2.trans loaded.2.2.2.2))

end Crypto.Ed25519.PublicKey.X86_64
