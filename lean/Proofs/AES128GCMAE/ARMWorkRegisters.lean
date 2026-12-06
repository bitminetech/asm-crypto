import Proofs.AES128GCMAE.ARMCipherCall
import Proofs.AES128CTR.ARM64Registers

namespace Crypto.AES128GCMAE.ARM64

open Arm64
open Crypto.ARM64.Imported (runDecoded ModeledCPUABI)
open Crypto.AES128CTR.ARM64 (RegisterFrame preservesRegisters decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (savedRegister)

def wrapperRegisters (r : Nat) : Bool := decide (19 ≤ r ∧ r ≤ 24)

structure WorkRegisters (original s : State) : Prop where
  key : s.readReg64 .x19 = original.readReg64 .x0
  iv : s.readReg64 .x20 = original.readReg64 .x1
  plaintext : s.readReg64 .x21 = original.readReg64 .x2
  associated : s.readReg64 .x22 = original.readReg64 .x3
  output : s.readReg64 .x23 = original.readReg64 .x4
  count : s.readReg64 .x24 = entryCount original

theorem Captured.work {s t : State} (values : Captured s t) : WorkRegisters s t :=
  ⟨values.key, values.iv, values.plaintext, values.associated, values.output, values.count⟩

theorem WorkRegisters.frame {original s t : State} (args : WorkRegisters original s)
    (keep : RegisterFrame wrapperRegisters s t) : WorkRegisters original t :=
  ⟨(keep.regs 19#5 (by decide)).trans args.key, (keep.regs 20#5 (by decide)).trans args.iv,
    (keep.regs 21#5 (by decide)).trans args.plaintext, (keep.regs 22#5 (by decide)).trans args.associated,
    (keep.regs 23#5 (by decide)).trans args.output, (keep.regs 24#5 (by decide)).trans args.count⟩

theorem WorkRegisters.saved {original s t : State} (args : WorkRegisters original s)
    (keep : ∀ i : Fin 12, i.val ≠ 1 → t.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    WorkRegisters original t :=
  ⟨(keep 2 (by decide)).trans args.key, (keep 3 (by decide)).trans args.iv,
    (keep 4 (by decide)).trans args.plaintext, (keep 5 (by decide)).trans args.associated,
    (keep 6 (by decide)).trans args.output, (keep 7 (by decide)).trans args.count⟩

theorem WorkRegisters.abi {original s t : State} (args : WorkRegisters original s)
    (keep : ModeledCPUABI s t) : WorkRegisters original t :=
  ⟨(keep.x18_to_x30 19 (by decide)).trans args.key, (keep.x18_to_x30 20 (by decide)).trans args.iv,
    (keep.x18_to_x30 21 (by decide)).trans args.plaintext, (keep.x18_to_x30 22 (by decide)).trans args.associated,
    (keep.x18_to_x30 23 (by decide)).trans args.output, (keep.x18_to_x30 24 (by decide)).trans args.count⟩

set_option maxRecDepth 9000 in
theorem init_keeps_args {original s : State} (args : WorkRegisters original s) :
    WorkRegisters original (runDecoded prepareEncryption (runDecoded dataCounter (runDecoded nonceBlocks (runDecoded zeroBlocks s)))) := by
  let z := runDecoded zeroBlocks s
  let n := runDecoded nonceBlocks z
  let c := runDecoded dataCounter n
  have afterZero : WorkRegisters original z := args.frame (decoded_register_frame _ zeroBlocks s (by decide +kernel))
  have afterNonce : WorkRegisters original n := afterZero.frame (decoded_register_frame _ nonceBlocks z (by decide +kernel))
  have afterCounter : WorkRegisters original c := afterNonce.frame (decoded_register_frame _ dataCounter n (by decide +kernel))
  exact afterCounter.frame (decoded_register_frame _ prepareEncryption c (by decide +kernel))

theorem ciphertext_keeps_args {original s : State} (args : WorkRegisters original s) :
    WorkRegisters original (runDecoded setCiphertext s) := by
  apply args.frame
  exact decoded_register_frame _ _ _ (by decide +kernel)

theorem associated_keeps_args {original s : State} (args : WorkRegisters original s) :
    WorkRegisters original (runDecoded setAssociated s) := by
  apply args.frame
  exact decoded_register_frame _ _ _ (by decide +kernel)

theorem hash_ciphertext_keeps_args {original s : State} (args : WorkRegisters original s) :
    WorkRegisters original (runDecoded hashCiphertext s) := by
  apply args.frame
  exact decoded_register_frame _ _ _ (by decide +kernel)

theorem hash_lengths_keeps_args {original s : State} (args : WorkRegisters original s) :
    WorkRegisters original (runDecoded hashLengths s) := by
  apply args.frame
  exact decoded_register_frame _ _ _ (by decide +kernel)

end Crypto.AES128GCMAE.ARM64
