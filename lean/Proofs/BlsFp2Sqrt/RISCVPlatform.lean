import Proofs.BlsFp2Sqrt.RISCVNative
import Proofs.BlsFpPow.RISCVStandardPlatform

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (decodeChunk Op)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay decoded_bytes fetch_instruction)

def platformChunk (bytes : Array UInt8) : Bool :=
  (decodeChunk bytes).all (fun op => decide (op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5))

def checksPlatform (chunks : List (Array UInt8)) : Bool := chunks.all platformChunk

private theorem platform_images (i : Image) : checksPlatform (codeBytes i) = true := by
  cases i <;> decide +kernel

private theorem untouched {i : Image} {off : Nat} {op : Op}
    (decoded : Crypto.P256.ModAdd.RISCV64.Linked.decodeAt (codeBytes i) off = some op) :
    op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5 := by
  obtain ⟨site⟩ := decoded_bytes decoded
  let w := site.bytes
  have includes : w ∈ site.before ++ w :: site.after := List.mem_append_right _ List.mem_cons_self
  have member : w ∈ codeBytes i := Eq.mpr (congrArg (w ∈ ·) site.partition) includes
  have h := List.all_eq_true.mp (platform_images i) w member
  unfold platformChunk at h
  have o : decodeChunk w = some op := site.decoded
  rw [o] at h
  exact of_decide_eq_true h

private theorem fragment_platform {base : Addr} {i : Image} {s t : CPU} {events : List (List Access)}
    (mapping : Mapped base s) (run : Replay (codeBytes i) (codeBase base i) s events t)
    (r : Reg) (reg : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @step before out op rest fetched grant later ih =>
    have exactOp := untouched (i := i) (fetch_instruction (mapping.encoded i) fetched)
    have keep : (op.step before).reg r = before.reg r := by
      apply op.keeps_register
      rcases reg with rfl|rfl
      · exact exactOp.1
      · exact exactOp.2
    exact (ih (mapping.step op grant)).trans keep

theorem Native.platform {base : Addr} {c : Invocation base} {s t : CPU} {events : List (List Access)}
    (run : Native c s events t) (r : Reg) (held : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction run with
  | empty => rfl
  | segment mapped _ _ path => exact fragment_platform mapped path r held
  | power _ path => exact path.platform r held
  | inverse _ _ _ path => exact path.platform r held
  | append _ _ a b => exact b.trans a

end Crypto.BlsFp2Sqrt.RISCV64
