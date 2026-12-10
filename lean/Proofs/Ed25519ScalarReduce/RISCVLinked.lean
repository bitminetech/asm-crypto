import Proofs.Ed25519ScalarReduce.RISCVUpperRun
import Proofs.Ed25519ScalarMul.RISCV64Sail
import Proofs.ModularAdd.RISCVEqual
import Proofs.BlsFp2Sgn0.RISCVProjection

namespace Crypto.Ed25519.ScalarReduce.RISCV64

set_option maxRecDepth 16384
set_option maxHeartbeats 6200000

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (Op observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded CheckedSailImage)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell caller_region_contains_offset)
open Crypto.SHA512Block.RISCV64 (poly_to_aes)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

private theorem extend_certificate {chunks : List (Array UInt8)} {m : RegisterMachine} {i : Nat}
    (data : ChunkImageDecodeAt polyInstruction Crypto.Poly1305.RISCV64.decodeChunk chunks m i) :
    ChunkImageDecodeAt aesInstruction Crypto.AES128CTR.RISCV64.decodeChunk chunks m i := by
  obtain ⟨w, ast, op, decoded, projected, legacy⟩ := data
  exact ⟨w, ast, .core op, decoded, poly_to_aes _ _ projected, Crypto.BlsFp2Sgn0.RISCV64.extend_legacy _ legacy⟩

theorem Text.verified (text : Text) : CheckedSailImage text.bytes := by
  cases text with
  | entry =>
    refine ⟨by decide +kernel, ?_⟩
    intro machine profile idx within
    apply extend_certificate
    exact ed25519scalarreduceDecodeAtStarts machine profile idx (by
      rw [← Option.some.inj ed25519scalarreduceDecodeStartsComplete]
      exact List.mem_range.mpr within)
  | multiply =>
    refine ⟨by decide +kernel, ?_⟩
    intro machine profile idx within
    exact extend_certificate (ScalarMul.RISCV64.sail_certificate machine idx profile within)
  | addition =>
    refine ⟨by decide +kernel, ?_⟩
    intro machine profile idx within
    apply ed25519scalaraddDecodeAtStarts machine profile idx
    rw [← Option.some.inj ed25519scalaraddDecodeStartsComplete]
    exact List.mem_range.mpr within

theorem Text.aligned {base : Addr} (text : Text) (even : base.toNat % 2 = 0) :
    (text.address base).toNat % 2 = 0 := by
  cases text with
  | entry => exact even
  | multiply =>
    change (base + 192#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change (base.toNat + 192) % 2 ^ 64 % 2 = 0
    omega
  | addition =>
    change (base + 1360#64).toNat % 2 = 0
    rw [BitVec.toNat_add]
    change (base.toNat + 1360) % 2 ^ 64 % 2 = 0
    omega

structure Placed (base : Addr) (s : CPU) : Prop where
  image : ∀ text : Text, Loaded text.bytes (text.address base) s.mem
  exec : ∀ text : Text, s.mem.canExec (text.address base) (text.region base).bytes = true
  align : base.toNat % 2 = 0

theorem Invocation.placed {base : Addr} (call : Invocation base) : Placed base call.cpu :=
  ⟨call.code, call.executable, call.codeAlign⟩

theorem Placed.grants {base : Addr} {cpu : CPU} (placed : Placed base cpu) (text : Text) :
    Crypto.Poly1305.RISCV64.CodeGrants text.bytes (text.address base) cpu := by
  refine ⟨text.aligned placed.align, (allPerm_true_iff _ _ _ _).mpr ?_⟩
  intro i fit
  exact (allPerm_true_iff _ _ _ _).mp (placed.exec text) i (by change _ < byteLength text.bytes + 2; omega)

private theorem Placed.advance {base : Addr} {s : CPU} (places : Placed base s) (op : Op)
    (grants : (op.accesses s).all (Access.permitted s.mem) = true) : Placed base (op.step s) := by
  refine ⟨?_, ?_, places.align⟩
  · intro text i inside
    have pinned := (allPerm_true_iff _ _ _ _).mp (places.exec text) i (by change _ < byteLength text.bytes + 2; omega)
    change (s.mem.perm (text.address base + BitVec.ofNat 64 i)).x = true at pinned
    have preserved := op.protected_cell s (text.address base + BitVec.ofNat 64 i) grants (by simp [pinned])
    exact (congrArg UInt8.ofBitVec (read8_of_cell _ preserved)).trans (places.image text i inside)
  · intro text
    simp only [Arm64.Memory.canExec, allPerm_eq_of_perm (op.permissions s) (·.x)]
    exact places.exec text

private theorem replay_placement {bytes : List (Array UInt8)} {address base : Addr} {s out : CPU}
    {events : List (List Access)} (replay : Replay bytes address s events out) (placed : Placed base s) :
    Placed base out := by
  induction replay with
  | nil => exact placed
  | step _ access _ tail => exact tail (placed.advance _ access)

inductive Path (base : Addr) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Path base s [] s
  | segment {s next out : CPU} {first later : List (List Access)} (text : Text)
      (front : Replay text.bytes (text.address base) s first next) (tail : Path base next later out) :
    Path base s (first ++ later) out

theorem Path.append {base : Addr} {s middle out : CPU} {first last : List (List Access)}
    (front : Path base s first middle) (back : Path base middle last out) : Path base s (first ++ last) out := by
  induction front with
  | nil => exact back
  | segment text head _ ih => simpa only [List.append_assoc] using Path.segment text head (ih back)

theorem Path.keeps_placed {base : Addr} {s out : CPU} {events : List (List Access)} (path : Path base s events out)
    (placed : Placed base s) : Placed base out := by
  induction path with
  | nil => exact placed
  | segment _ front _ tail => exact tail (replay_placement front placed)

theorem core_grants {ops : List Crypto.Poly1305.RISCV64.Op} {s : CPU}
    (data : Crypto.Poly1305.RISCV64.DataGrants ops s) : Crypto.AES128CTR.RISCV64.DataGrants (ops.map Op.core) s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih => exact ⟨data.1, ih data.2⟩

theorem Invocation.code_held {base : Addr} (call : Invocation base) (text : Text) (i : Nat)
    (fits : i < (text.region base).bytes) :
    (scopeAt base call.cpu).protected (text.address base + BitVec.ofNat 64 i) :=
  .inl (.inl ⟨text, caller_region_contains_offset _ (call.codeValid text) i fits⟩)

end Crypto.Ed25519.ScalarReduce.RISCV64
