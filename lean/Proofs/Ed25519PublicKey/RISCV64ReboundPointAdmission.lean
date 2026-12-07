import Proofs.Ed25519PublicKey.RISCV64ReboundRootPhase
import Proofs.Ed25519PublicKey.RISCV64ReboundCallerPrefix
import Proofs.Ed25519PublicKey.RISCV64PointMulEntryAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (allPerm_true_iff)
open Crypto.Reference.SHA512Block (hashSeed)

structure ReboundPointView (root expanded : CPU) (seed : Vector UInt8 32) : Prop where
  pc : (reboundPointEntry expanded).pc = root.pc + 2752#64
  frame : reservedStack (reboundPointEntry expanded) 384 = (root.reg 2#5 - 1664#64) + 864#64
  stack : (reboundPointEntry expanded).reg 2#5 = root.reg 2#5 - 304#64
  scalar : (reboundPointEntry expanded).reg 11#5 = root.reg 2#5 - 304#64
  destination : (reboundPointEntry expanded).reg 10#5 = root.reg 2#5 - 240#64
  table : (reboundPointEntry expanded).reg 12#5 = root.pc + 6448#64
  link : (reboundPointEntry expanded).reg 1#5 = root.pc + 54#64
  bytes : ∀ i : Fin 32, (reboundPointEntry expanded).mem.read8
    ((reboundPointEntry expanded).reg 11#5 + BitVec.ofNat 64 i.val) = (prunedBytes (hashSeed seed))[i.val].toBitVec

private theorem expandOutputAddr (s : CPU) :
    (publicKeyExpandEntry s).reg 10#5 = (publicKeyExpandEntry s).reg 2#5 :=
  expandDest_stack s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2600000 in
theorem reboundPointView {root expanded : CPU} {seed : Vector UInt8 32}
    (result : FullExpansionResult (publicKeyExpandEntry root) expanded seed) :
    ReboundPointView root expanded seed := by
  have args := reboundPointArguments expanded
  have pc := result.abi.returns.trans (rootExpandReturnAddress root)
  have stack : expanded.reg 2#5 = root.reg 2#5 - 304#64 :=
    result.abi.stack.trans (reboundExpandEntry_stack root)
  have targetStack := args.2.2.2.2.1.trans stack
  have addr : (reboundPointEntry expanded).reg 11#5 = (publicKeyExpandEntry root).reg 10#5 :=
    args.2.1.trans (result.abi.stack.trans (expandOutputAddr root).symm)
  refine ⟨?_, ?_, targetStack, args.2.1.trans stack, ?_, ?_, ?_, ?_⟩
  · rw [args.2.2.2.2.2.2, pc, BitVec.add_assoc]; rfl
  · rw [reservedStack, targetStack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [args.1, stack]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [args.2.2.1, pc, BitVec.add_assoc]; rfl
  · rw [args.2.2.2.2.2.1, pc, BitVec.add_assoc]; rfl
  · intro i
    exact (congrArg (fun mem : Arm64.Memory => mem.read8
      ((reboundPointEntry expanded).reg 11#5 + BitVec.ofNat 64 i.val)) args.2.2.2.1).trans
      ((congrArg (fun p => expanded.mem.read8 (p + BitVec.ofNat 64 i.val)) addr).trans (result.scalar i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3200000 in
theorem reboundPoint_fromRootMemory {s expanded : CPU} {seed : Vector UInt8 32} {events}
    {P : Addr → Prop} (caller : PublicKeyEntryMemory s) (view : ReboundPointView s expanded seed)
    (run : BorrowedSailTrace P s events (reboundPointEntry expanded))
    (code : CallerText Ed25519PublicKeyImage.RISCV64.point_mul (s.pc + 2752#64) 386 s)
    (literal : RAMWindow (s.pc + 6448#64) 128)
    (literalAligned : (s.pc + 6448#64).toNat % 8 = 0)
    (literalRead : ∀ i < 16, s.mem.canRead (s.pc + 6448#64 + wordOffset i) 8 = true) :
    PointMulEntryMemory (reboundPointEntry expanded) := by
  let target := reboundPointEntry expanded
  let frame := s.reg 2#5 - 1664#64
  have alignment : frame.toNat % 8 = 0 := by
    change (s.reg 2#5 - 1664#64).toNat % 8 = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
    change (2 ^ 64 - 1664 + (s.reg 2#5).toNat) % 8 = 0
    have h := caller.stackAligned
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (view.pc.symm ▸ code.native run)
  · rw [show target.pc = _ from view.pc]
    exact forwardEven _ _ caller.pcEven (by decide)
  · rw [view.frame]
    exact caller.stackRAM.offset (k := 864) (size := 496) (by decide) (by decide)
  · rw [view.frame]
    exact aligned_add _ _ alignment (by decide)
  · intro i fit
    rw [view.frame, BitVec.add_assoc, ← BitVec.ofNat_add]
    change target.mem.allPerm (fun p => p.w && !p.x) (frame + BitVec.ofNat 64 (864 + i)) 1 = true
    rw [allPerm_eq_of_perm run.permissions]
    apply (allPerm_true_iff _ _ _ _).mpr
    intro k small
    have zero : k = 0 := by omega
    subst k
    simpa using (allPerm_true_iff _ _ _ _).mp caller.stackWrite (864 + i) (by omega)
  · exact view.table.symm ▸ literal
  · exact view.table.symm ▸ literalAligned
  · intro i fit
    apply run.keepsRead
    rw [show target.reg 12#5 = _ from view.table]
    exact literalRead i fit

end Crypto.Ed25519.PublicKey.RISCV64
