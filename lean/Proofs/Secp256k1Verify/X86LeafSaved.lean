import Proofs.Secp256k1Verify.X86LeafReplay

namespace Crypto.Secp256k1.Verify.X86_64
open Sign (order same_limbs)
open X86
open Crypto.P256.PointLoad.X86_64 (mul_inputs)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.Ed25519.ScalarMul.X86_64 (reordered code successFrame returnCode run_append write_eq)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open PointAdd.X86_64 (fieldRun fieldInputs)

set_option maxRecDepth 27000
set_option maxHeartbeats 4000000

private theorem product_saved (cpu : Cpu) (inputs : fieldInputs .mul cpu)
    (live : cpu.ms = none) (ret : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true) :
    let t := fieldRun .mul cpu
    t.regs.get .r12 = cpu.regs.get .r12 ∧ t.regs.get .r13 = cpu.regs.get .r13 := by
  let s := reordered cpu
  have frame := inputs.1
  have ready := mul_inputs s frame live inputs.2.2 inputs.2.1
  let written := Crypto.P256.ModMul.X86_64.writtenState s
  let cleared := X86.step returnCode written
  obtain ⟨words,mem,stack,running,expected⟩ := Crypto.P256.ModMul.X86_64.computed_output s ready
  obtain ⟨newMem,newStack,newLive,_⟩ := successFrame written running
  have final := Crypto.P256.ModMul.X86_64.native_result_from_written s cleared words
    frame.stack frame.result frame.stackResult ret (newMem.trans mem) (newStack.trans stack) newLive expected
  have run : fieldRun .mul cpu = runOps Crypto.P256.ModMul.X86_64.restore cleared := by
    change runOps code cpu = _
    unfold code
    rw [run_append,run_append,write_eq cpu live]
    rfl
  dsimp only
  rw [run]
  exact ⟨final.1.saved 2,final.1.saved 3⟩

theorem leaf_saved {s : Cpu} {j : Fin 8} (inputs : fieldInputs (fieldKind j) s)
    (live : s.ms = none) (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let t := fieldRun (fieldKind j) s
    t.regs.get .r12 = s.regs.get .r12 ∧ t.regs.get .r13 = s.regs.get .r13 := by
  dsimp only
  rcases field_kind j with add|mul
  · rw [add] at inputs ⊢
    obtain ⟨_,_,_,_,_,saved⟩ := Crypto.Ed25519.ScalarAdd.X86_64.serial_effect s live
      inputs.modulusSeparate inputs.returnSeparate ret
    exact ⟨saved .r12 (by decide +kernel),saved .r13 (by decide +kernel)⟩
  · rw [mul] at inputs ⊢
    exact product_saved s inputs live ret

end Crypto.Secp256k1.Verify.X86_64
