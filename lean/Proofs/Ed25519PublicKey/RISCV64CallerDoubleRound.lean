import Proofs.Ed25519PublicKey.RISCV64CallerPointCore
import Proofs.Ed25519PublicKey.RISCV64CallerPointDoubleInput

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey (double)

private abbrev dbl := PointOperation.doubling

structure DoubleRoundMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText pointMulInstructions base 386 s
  pc : s.pc = base + 172#64
  aligned : base.toNat % 2 = 0
  code : PointFieldLinkage dbl (base + 896#64) s
  frame : PointByteArea s (s.reg 2#5 - 560#64) 560
  accumulator : PointByteArea s (s.reg 2#5) 128

private theorem keepTextGap {i : List (Array UInt8)} {a : Addr} {n : Nat} {s t : CPU}
    (text : CallerText i a n s) (mem : t.mem = s.mem) : CallerText i a n t := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro j fit
    change UInt8.ofBitVec (t.mem.read8 _) = _
    rw [mem]
    exact text.loaded j fit
  · rw [mem]
    exact text.exec

set_option maxRecDepth 8192 in
theorem doubleRound_fromMemory {base : Addr} {s : CPU} (entry : DoubleRoundMemory base s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    let u := doubleEntry s
    PointCoreInput dbl u ∧ PointCorePlacement dbl u ∧ PointCoreSaved dbl u := by
  let u := doubleEntry s
  have args : PointDoubleArgs s u := doubleEntry_args s
  have pc : u.pc = base + 896#64 := by
    rw [args.pc, entry.pc, BitVec.add_assoc]
    rfl
  have aligned : u.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base 896 entry.aligned (by decide)
  have code : PointFieldLinkage dbl u.pc u := by
    rw [pc]
    exact ⟨keepTextGap entry.code.core args.memory, fun op => keepTextGap (entry.code.field op) args.memory⟩
  have frame : PointByteArea u (reservedStack u dbl.locals - 64#64) (64 + dbl.locals + 112) := by
    have offset : reservedStack u dbl.locals - 64#64 = s.reg 2#5 - 560#64 := by
      unfold reservedStack
      rw [args.stack, BitVec.sub_sub]
      rfl
    rw [offset]
    exact entry.frame.copy (fun p => congrArg (fun m : Arm64.Memory => m.perm p) args.memory)
      (fun p n allowed => by rw [args.memory]; exact allowed)
  have area : PointByteArea u (s.reg 2#5) 128 :=
    entry.accumulator.copy (fun p => congrArg (fun m : Arm64.Memory => m.perm p) args.memory)
      (fun p n allowed => by rw [args.memory]; exact allowed)
  have read : PointByteArea u (u.reg 11#5) 128 := args.input.symm ▸ area
  have write : PointByteArea u (u.reg 10#5) 128 := args.target.symm ▸ area
  have memory : PointCoreMemory dbl u := ⟨code, aligned, frame, write, read, (fun h => nomatch h), (fun h => nomatch h)⟩
  have target : u.reg 10#5 = u.reg 2#5 := args.target.trans args.stack.symm
  have input : PointCoreInput dbl u := doubleCoreInput_fromPointers u aligned target (args.input.trans args.stack.symm)
  have returns : (u.reg 1#5).toNat % 2 = 0 := by
    rw [args.link, entry.pc, BitVec.add_assoc]
    exact forwardEven base 180 entry.aligned (by decide)
  have dest : u.reg 10#5 = u.reg 2#5 + BitVec.ofNat 64 (pointRoundOutputOffset dbl) := by
    change u.reg 10#5 = u.reg 2#5 + 0#64
    rw [BitVec.add_zero]
    exact target
  have saved := pointCoreSaved_fromPointers dbl u input dest returns
  have allowed := rights.preserved (fun p => congrArg (fun m : Arm64.Memory => m.perm p) args.memory)
  exact ⟨input, pointCore_fromMemory memory input allowed, saved⟩

set_option maxRecDepth 8192 in
theorem doubleRound_sailFromMemory {base : Addr} {s : CPU} (entry : DoubleRoundMemory base s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    NativePhase s (mulDoubled s) ∧
    (pointAt (mulDoubled s) (s.reg 2#5)).point = double (pointAt s (s.reg 2#5)).point := by
  let u := doubleEntry s
  let round := doubleRound_fromMemory entry rights
  have even : s.pc.toNat % 2 = 0 := by rw [entry.pc]; exact forwardEven base 172 entry.aligned (by decide)
  have front := doubleCall_sail s (pointDoubleCall_fromText entry.text entry.pc even)
  have body := pointCore_sail dbl u round.1 round.2.1
  refine ⟨front.trans body, ?_⟩
  have result := pointCore_reference dbl u round.1
  have args := doubleEntry_args s
  rw [show u.reg 10#5 = _ from args.target, pointReference, show u.reg 11#5 = _ from args.input] at result
  have same : pointAt u (s.reg 2#5) = pointAt s (s.reg 2#5) := by
    apply pointAt_agrees
    intro i
    rw [show u.mem = s.mem from args.memory]
  rw [same] at result
  exact result

end Crypto.Ed25519.PublicKey.RISCV64
