import Proofs.Ed25519PublicKey.RISCV64PointMaskSail
import Proofs.Ed25519PublicKey.RISCV64FieldPublicTrace

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.Baseline (BorrowScope)
open Crypto.Poly1305.RISCV64 (PublicFlow publicPath public_path)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

def maskPublicRegisters : List (BitVec 5) := [9, 18]

private theorem maskLoadEvents (s : CPU) :
    observePolyCode maskLoadCode s =
      [[.fetch s.pc 4], [.fetch (s.pc + 4#64) 2],
        [.fetch (s.pc + 6#64) 4, .read ((s.reg 18#5 >>> (3 : Nat)) + s.reg 9#5) .byte],
        [.fetch (s.pc + 10#64) 4]] := by
  simp (config := {decide := true}) [observePolyCode, maskLoadCode, Crypto.Poly1305.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Instruction.step,
    Crypto.RISCV64.Op.accesses, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

private theorem maskLoadCursor (s : CPU) : (maskLoaded s).pc = s.pc + 14#64 := by
  simp (config := {decide := true}) [maskLoaded, execute, maskLoadCode, Crypto.Poly1305.RISCV64.scalar,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, CPU.put, CPU.advance,
    BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem pointMask_sailTracePublic_count {s t : CPU} {a b : BorrowScope}
    (first : PointMaskPlacement s) (second : PointMaskPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow maskPublicRegisters s t) :
    ∃ es, BorrowedSailTrace a.protected s es (maskRun s) ∧ BorrowedSailTrace b.protected t es (maskRun t) ∧ es.length ≤ 32 := by
  have sameLoad : observePolyCode maskLoadCode s = observePolyCode maskLoadCode t := by
    rw [maskLoadEvents, maskLoadEvents, same.pc, same.regs 18#5 (by decide), same.regs 9#5 (by decide)]
  have startedS := borrowedSegment_observed first.load maskLoad_checked.1 maskLoad_checked.2 maskLoad_decode rs
  have startedT := borrowedSegment_observed second.load maskLoad_checked.1 maskLoad_checked.2 maskLoad_decode rt
  have shiftS := maskShift_borrowed (maskLoaded s) first.shift first.shiftCode (rs.preserved startedS.permissions)
  have shiftT := maskShift_borrowed (maskLoaded t) second.shift second.shiftCode (rt.preserved startedT.permissions)
  have pc : (maskLoaded s).pc = (maskLoaded t).pc :=
    (maskLoadCursor s).trans ((congrArg (· + 14#64) same.pc).trans (maskLoadCursor t).symm)
  have frontS := startedS.append shiftS
  have shiftedEvents : ([[Access.fetch (maskLoaded s).pc 4]] : List (List Access)) =
      [[Access.fetch (maskLoaded t).pc 4]] := by rw [pc]
  have frontT := (sameLoad.symm ▸ startedT).append (shiftedEvents.symm ▸ shiftT)
  have finalS := borrowedSegment_observed first.tail maskTail_checked.1 maskTail_checked.2 maskTail_decode
    (rs.preserved frontS.permissions)
  have finalT := borrowedSegment_observed second.tail maskTail_checked.1 maskTail_checked.2 maskTail_decode
    (rt.preserved frontT.permissions)
  have pcShift (u : CPU) : (maskShifted u).pc = (maskLoaded u).pc + 4#64 := rfl
  have next : (maskShifted s).pc = (maskShifted t).pc :=
    (pcShift s).trans ((congrArg (· + 4#64) pc).trans (pcShift t).symm)
  have addressFree : PublicFlow [] (maskShifted s) (maskShifted t) := ⟨next, by simp⟩
  have tailChecked : (publicPath maskTailCode []).isSome = true := by decide +kernel
  obtain ⟨_, tailFlow⟩ := Option.isSome_iff_exists.mp tailChecked
  have sameTail := (observePoly_eq maskTailCode (maskShifted s)).trans
    ((public_path tailFlow addressFree).1.trans (observePoly_eq maskTailCode (maskShifted t)).symm)
  rw [maskRun_split, maskRun_split]
  exact ⟨_, frontS.append finalS, frontT.append (sameTail.symm ▸ finalT),
     by simp only [List.length_append, observePolyCode_length, List.length_cons, List.length_nil]; decide +kernel⟩

set_option maxRecDepth 8192 in
theorem pointMask_sailTracePublic {s t : CPU} {a b : BorrowScope}
    (first : PointMaskPlacement s) (second : PointMaskPlacement t)
    (rs : ScopedPermissions a s.mem) (rt : ScopedPermissions b t.mem)
    (same : PublicFlow maskPublicRegisters s t) :
    ∃ es, BorrowedSailTrace a.protected s es (maskRun s) ∧ BorrowedSailTrace b.protected t es (maskRun t) := by
  obtain ⟨es, a', b', _⟩ := pointMask_sailTracePublic_count first second rs rt same
  exact ⟨es, a', b'⟩

end Crypto.Ed25519.PublicKey.RISCV64
