import Proofs.P256PointLoad.RISCVNative
import Proofs.BlsFpPow.RISCVStandardPlatform

namespace Crypto.P256.PointLoad.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (decodeChunk Op)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay decoded_bytes fetch_instruction)

open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
set_option maxRecDepth 32000
set_option maxHeartbeats 18000000

theorem ImageMap.step {base : Addr} {s : CPU} (mapping : ImageMap base s) (op : Op)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) :
    ImageMap base (op.step s) := by
  refine ⟨?_, ?_⟩
  · intro i j fits
    let p := i.address base + BitVec.ofNat 64 j
    have fetched := (allPerm_true_iff _ _ _ _).mp (mapping.executable i) j (by omega)
    change (s.mem.perm p).x = true at fetched
    have unchanged := op.protected_cell s p grants (by simp [fetched])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ unchanged)).trans (mapping.code i j fits)
  · intro i
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions s) (·.x)]
    exact mapping.executable i

def platformChunk (bytes : Array UInt8) : Bool :=
  (decodeChunk bytes).all (fun op => decide (op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5))

def checksPlatform (chunks : List (Array UInt8)) : Bool := chunks.all platformChunk

private theorem platform_images (i : Image) : checksPlatform (i.bytes) = true := by
  cases i with
  | parent => decide +kernel
  | field op => cases op <;> decide +kernel

private theorem untouched {i : Image} {off : Nat} {op : Op}
    (decoded : Crypto.P256.ModAdd.RISCV64.Linked.decodeAt (i.bytes) off = some op) :
    op.registerTarget ≠ some 3#5 ∧ op.registerTarget ≠ some 4#5 := by
  obtain ⟨site⟩ := decoded_bytes decoded
  let w := site.bytes
  have includes : w ∈ site.before ++ w :: site.after := List.mem_append_right _ List.mem_cons_self
  have member : w ∈ i.bytes := Eq.mpr (congrArg (w ∈ ·) site.partition) includes
  have h := List.all_eq_true.mp (platform_images i) w member
  unfold platformChunk at h
  have o : decodeChunk w = some op := site.decoded
  rw [o] at h
  exact of_decide_eq_true h

private theorem fragment_platform {base : Addr} {i : Image} {s t : CPU} {events : List (List Access)}
    (mapping : ImageMap base s) (run : Replay (i.bytes) (i.address base) s events t)
    (r : Reg) (reg : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | @step before out op rest fetched grant later ih =>
    have exactOp := untouched (i := i) (fetch_instruction (mapping.code i) fetched)
    have keep : (op.step before).reg r = before.reg r := by
      apply op.keeps_register
      rcases reg with rfl|rfl
      · exact exactOp.1
      · exact exactOp.2
    exact (ih (mapping.step op grant)).trans keep

theorem Native.platform {base : Addr} {c : Invocation base} {s t : CPU} {events : List (List Access)}
    (run : Native c s events t) (r : Reg) (held : r = 3#5 ∨ r = 4#5) : t.reg r = s.reg r := by
  induction run with
  | nil => rfl
  | segment mapped path => exact fragment_platform mapped.image path r held
  | append _ _ a b => exact b.trans a

end Crypto.P256.PointLoad.RISCV64
