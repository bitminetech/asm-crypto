import Proofs.Ed25519FePow.RISCV64FreshFragments
import Proofs.RISCV64.Generated.SailEd25519FePowProbeDecode
import Proofs.RISCV64.Generated.SailEd25519FePowLatchDecode

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey.RISCV64
  (CallerText forwardEven NativeOp nativeInstruction decodeNative BorrowedSailTrace borrowedFetchOnly)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (allPerm_true_iff)

private theorem wordPlacement {s : CPU} {base : Addr} {off : Nat} {parcel : Array UInt8}
    (text : CallerText instructions base 196 s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (even : s.pc.toNat % 2 = 0) (within : off + 4 ≤ 196) (length : off + 4 ≤ byteLength instructions)
    (size : parcel.size = 4)
    (bytes : ∀ j : Fin 4, (instructions.flatMap Array.toList)[off + j.val]! = parcel[j.val]!) :
    FetchPlacement s.mem s.pc ∧
      ∀ j < parcel.size, s.mem.read8 (s.pc + BitVec.ofNat 64 j) = parcel[j]!.toBitVec := by
  refine ⟨⟨even, ?_, ?_⟩, ?_⟩
  · rw [pc]
    exact text.ram.offset within (by decide)
  · rw [pc]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (allPerm_true_iff _ _ _ _).mp text.exec _ (by omega)
  · intro j fit
    rw [size] at fit
    have value := text.loaded (off + j) (by omega)
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (congrArg UInt8.toBitVec value).trans (congrArg UInt8.toBitVec (bytes ⟨j, fit⟩))

def shiftOp : NativeOp := .core (.shiftRight 5#5 5#5 9#5)
def branchOp : NativeOp := .core (.core (.branchNonnegative 9#5 (-64#64)))

private theorem shiftCertificate (m : Machine) (profile : DecodeProfile m) :
    ChunkImageDecodeAt nativeInstruction decodeNative (codeWindow 34 7) m 4 := by
  exact ed25519fepowprobeDecodeAtStarts m profile 4 (by decide +kernel)

private theorem branchCertificate (m : Machine) (profile : DecodeProfile m) :
    ChunkImageDecodeAt nativeInstruction decodeNative (codeWindow 54 2) m 1 := by
  exact ed25519fepowlatchDecodeAtStarts m profile 1 (by decide +kernel)

private theorem nativeFetcher {s : CPU} {base : Addr} {scope : BorrowScope} {off idx : Nat}
    {chunks : List (Array UInt8)} (op : NativeOp)
    (text : CallerText instructions base 196 s) (pc : s.pc = base + BitVec.ofNat 64 off)
    (even : s.pc.toNat % 2 = 0) (within : off + 4 ≤ 196) (length : off + 4 ≤ byteLength instructions)
    (size : chunks[idx]!.size = 4)
    (bytes : ∀ j : Fin 4, (instructions.flatMap Array.toList)[off + j.val]! = chunks[idx]![j.val]!)
    (retiredWidth : op.width = 4) (well : op.valid = true) (effect : op.accesses s = [.fetch s.pc 4])
    (legacy : decodeNative chunks[idx]! = some op)
    (wordTag : (chunks[idx]![1]!.toBitVec ++ chunks[idx]![0]!.toBitVec).setWidth 2 = 3#2)
    (certificate : ∀ m : Machine, DecodeProfile m → ChunkImageDecodeAt nativeInstruction decodeNative chunks m idx)
    (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 4]] (op.step s) := by
  obtain ⟨room, content⟩ := wordPlacement text pc even within length size bytes
  apply borrowedFetchOnly room effect well ?_ rights
  intro m profile
  obtain ⟨w, ast, decodedOp, decoded, projects, legacyOp⟩ := certificate m profile
  have opEq : op = decodedOp := Option.some.inj (legacy.symm.trans legacyOp)
  subst decodedOp
  have width : w = 4 := by
    have h := decoded
    change decodeResult m (fun i => chunks[idx]![i]!.toBitVec) 0 chunks[idx]!.size = _ at h
    rw [size] at h
    unfold decodeResult at h
    simp only [Nat.zero_mod, Nat.zero_add, wordTag, if_true] at h
    exact (congrArg Prod.fst (Option.some.inj h)).symm
  rw [width] at decoded projects
  exact ⟨ast, by rw [retiredWidth]; exact decodeFetched_of_chunk content decoded,
    by rw [retiredWidth]; exact projects⟩

theorem shift_trace {base : Addr} {s : CPU} {scope : BorrowScope} (text : CallerText instructions base 196 s)
    (pc : s.pc = base + 92#64) (even : base.toNat % 2 = 0) (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 4]] (shiftOp.step s) := by
  exact nativeFetcher (off := 92) (idx := 4) (chunks := codeWindow 34 7) shiftOp text pc
    (pc ▸ forwardEven base 92 even (by decide)) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    shiftCertificate rights

theorem branch_trace {base : Addr} {s : CPU} {scope : BorrowScope} (text : CallerText instructions base 196 s)
    (pc : s.pc = base + 134#64) (even : base.toNat % 2 = 0) (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s [[.fetch s.pc 4]] (branchOp.step s) := by
  exact nativeFetcher (off := 134) (idx := 1) (chunks := codeWindow 54 2) branchOp text pc
    (pc ▸ forwardEven base 134 even (by decide)) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) rfl (by decide +kernel) rfl (by decide +kernel) (by decide +kernel)
    branchCertificate rights

end Crypto.Ed25519.FePow.RISCV64
