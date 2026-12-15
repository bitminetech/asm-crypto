import Proofs.Secp256k1LiftX.X86Call

namespace Crypto.Secp256k1.LiftX.X86_64

open Crypto.P256.PointLoad.X86_64 (fieldRead MulFootprints mul_inputs)
open Crypto.Ed25519.ScalarMul.X86_64 (code reordered image_checked successFrame write_eq run_append returnCode)
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.X86_64.LocalReplay (Replay loaded checkFragment fragment_replay DataGrants)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.P256.ModAdd (Words addLimbs subLimbs selectLimbs selectLimbs_value subtractResidues subtractResidues_value)
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs wordAt)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldValue)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open EthLib.Base.ByteOrder (ofLE toLE)

set_option maxRecDepth 25000
set_option maxHeartbeats 13000000

open Crypto.Secp256k1.PointAdd.X86_64 (fieldRun LeafOperands)

theorem add_tag (s : Cpu) (args : LeafOperands s) :
    (fieldRun .add s).regs.get .r12 = s.regs.get .r12 := by
  obtain ⟨memory, live, pc, stack, status, saved⟩ :=
    Crypto.Ed25519.ScalarAdd.X86_64.serial_effect s args.live args.modulusSeparate args.returnSeparate args.returns
  exact saved .r12 (by decide +kernel)

theorem sub_tag (s : Cpu) (args : LeafOperands s) :
    (fieldRun .sub s).regs.get .r12 = s.regs.get .r12 := by
  obtain ⟨memory, live, pc, stack, status, saved⟩ :=
    Crypto.Secp256k1.ModSub.X86_64.serial_effect s args.live args.modulusSeparate args.returnSeparate args.returns
  exact saved .r12 (by decide +kernel)

private theorem multiply_tag (cpu : Cpu) (s : Cpu) (hs : s = reordered cpu) (frame : MulFootprints s) (live : s.ms = none)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (table : Crypto.P256.ModMul.Modulus (fieldRead s .rcx).value (s.mem.readSize .q (s.regs.get .rcx + 32#64)).toNat)
    (right : (fieldRead s .rdx).value < (fieldRead s .rcx).value) :
    (execute code cpu).regs.get .r12 = s.regs.get .r12 := by
  subst s
  let s := reordered cpu
  have inputs := mul_inputs s frame live table right
  let written := Crypto.P256.ModMul.X86_64.writtenState s
  let cleared := X86.step returnCode written
  obtain ⟨words, mem, stack, running, expected⟩ := Crypto.P256.ModMul.X86_64.computed_output s inputs
  obtain ⟨newMem, newStack, newLive, status⟩ := successFrame written running
  have final := Crypto.P256.ModMul.X86_64.native_result_from_written s cleared words
    frame.stack frame.result frame.stackResult returns (newMem.trans mem) (newStack.trans stack) newLive expected
  have run : execute code cpu = execute Crypto.P256.ModMul.X86_64.restore cleared := by
    unfold code
    rw [run_append, run_append, write_eq cpu live]
    rfl
  rw [run]
  exact final.1.saved (2 : Fin 6)

theorem mul_tag (s : Cpu) (frame : MulFootprints (reordered s)) (live : s.ms = none)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (table : Crypto.P256.ModMul.Modulus (fieldRead s .rdx).value (s.mem.readSize .q (s.regs.get .rdx + 32#64)).toNat)
    (right : (fieldRead s .rsi).value < (fieldRead s .rdx).value) :
    (fieldRun .mul s).regs.get .r12 = s.regs.get .r12 :=
  multiply_tag s (reordered s) rfl frame live returns table right

end Crypto.Secp256k1.LiftX.X86_64
