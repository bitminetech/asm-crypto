import Proofs.Ed25519PublicKey.RISCV64CallerPointAddInput
import Proofs.Ed25519PublicKey.RISCV64CallerDoubleRound

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Ed25519.PublicKey (linkedTwiceCoefficient)

private abbrev op := PointOperation.addition

structure AddRoundMemory (base : Addr) (s : CPU) : Prop where
  text : CallerText pointMulInstructions base 386 s
  pc : s.pc = base + 180#64
  aligned : base.toNat % 2 = 0
  code : PointFieldLinkage op (base + 384#64) s
  frame : PointByteArea s (s.reg 2#5 - 752#64) 752
  accumulator : PointByteArea s (s.reg 2#5) 128
  output : PointByteArea s (s.reg 2#5 + 128#64) 128
  basepoint : PointByteArea s (s.reg 2#5 + 256#64) 128
  coefficient : PointCoefficientRead s (base + 3464#64)
  coefficientValue : fieldAt s (base + 3464#64) = linkedTwiceCoefficient
  literalFrame : ∀ j : Fin 32, 752 ≤
    (base + 3464#64 + BitVec.ofNat 64 j.val - (s.reg 2#5 - 752#64)).toNat
  literalOutput : ∀ j : Fin 32, 128 ≤
    (base + 3464#64 + BitVec.ofNat 64 j.val - (s.reg 2#5 + 128#64)).toNat

private theorem holdText {i : List (Array UInt8)} {a : Addr} {n : Nat} {s t : CPU}
    (text : CallerText i a n s) (mem : t.mem = s.mem) : CallerText i a n t := by
  refine ⟨?_, text.ram, ?_, text.length⟩
  · intro j fit
    change UInt8.ofBitVec (t.mem.read8 _) = _
    rw [mem]
    exact text.loaded j fit
  · rw [mem]
    exact text.exec

set_option maxRecDepth 8192 in
theorem addRound_fromMemory {base : Addr} {s : CPU} (entry : AddRoundMemory base s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    let u := addEntry s
    PointCoreInput op u ∧ PointCorePlacement op u ∧ PointCoreSaved op u := by
  let u := addEntry s
  have args : PointAddArgs s u := addEntry_args s
  have pc : u.pc = base + 384#64 := by
    rw [args.pc, entry.pc, BitVec.add_assoc]
    rfl
  have aligned : u.pc.toNat % 2 = 0 := by
    rw [pc]
    exact forwardEven base 384 entry.aligned (by decide)
  have code : PointFieldLinkage op u.pc u := by
    rw [pc]
    exact ⟨holdText entry.code.core args.memory, fun which => holdText (entry.code.field which) args.memory⟩
  have perm (p : Addr) : u.mem.perm p = s.mem.perm p := congrArg (fun m : Arm64.Memory => m.perm p) args.memory
  have read (p : Addr) (n : Nat) (allowed : s.mem.canRead p n = true) : u.mem.canRead p n = true := by
    rw [args.memory]
    exact allowed
  have frame : PointByteArea u (reservedStack u op.locals - 64#64) (64 + op.locals + 112) := by
    have offset : reservedStack u op.locals - 64#64 = s.reg 2#5 - 752#64 := by
      unfold reservedStack
      rw [args.stack, BitVec.sub_sub]
      rfl
    rw [offset]
    exact entry.frame.copy perm read
  have inputLeft : PointByteArea u (u.reg 11#5) 128 := by
    rw [args.left]
    exact entry.accumulator.copy perm read
  have inputRight : PointByteArea u (u.reg 12#5) 128 := by
    rw [args.right]
    exact entry.basepoint.copy perm read
  have output : PointByteArea u (u.reg 10#5) 128 := by
    rw [args.target]
    exact entry.output.copy perm read
  have lit : u.pc + 3080#64 = base + 3464#64 := by
    rw [pc, BitVec.add_assoc]
    rfl
  have coefficient : PointCoefficientRead u (u.pc + 3080#64) := by
    rw [lit]
    exact entry.coefficient.copy (read _ _)
  have staticLiteral : PointAddLiteralInput u := by
    refine ⟨?_, ?_, ?_⟩
    · rw [lit]
      have same : fieldAt u (base + 3464#64) = fieldAt s (base + 3464#64) := by
        apply fieldAt_agrees
        intro j
        rw [show u.mem = s.mem from args.memory]
      exact same.trans entry.coefficientValue
    · intro j
      rw [lit, show u.reg 2#5 = _ from args.stack]
      exact entry.literalFrame j
    · intro j
      rw [lit, show u.reg 2#5 = _ from args.stack]
      exact entry.literalOutput j
  have memory : PointCoreMemory op u := ⟨code, aligned, frame, output, inputLeft,
    fun _ => inputRight, fun _ => coefficient⟩
  have dst : u.reg 10#5 = u.reg 2#5 + 128#64 := by rw [args.target, args.stack]
  have right : u.reg 12#5 = u.reg 2#5 + 256#64 := by rw [args.right, args.stack]
  have input : PointCoreInput op u :=
    addCoreInput_fromPointers u aligned dst (args.left.trans args.stack.symm) right staticLiteral
  have returns : (u.reg 1#5).toNat % 2 = 0 := by
    rw [args.link, entry.pc, BitVec.add_assoc]
    exact forwardEven base 190 entry.aligned (by decide)
  have saved := pointCoreSaved_fromPointers op u input dst returns
  exact ⟨input, pointCore_fromMemory memory input (rights.preserved perm), saved⟩

set_option maxRecDepth 8192 in
theorem addRound_sailFromMemory {base : Addr} {s : CPU} (entry : AddRoundMemory base s)
    {scope : Crypto.Baseline.BorrowScope} (rights : ScopedPermissions scope s.mem) :
    NativePhase s (pointReturned op (addEntry s)) ∧
    (pointAt (pointReturned op (addEntry s)) (s.reg 2#5 + 128#64)).point =
      Crypto.Ed25519.PublicKey.add (pointAt s (s.reg 2#5)).point (pointAt s (s.reg 2#5 + 256#64)).point := by
  let u := addEntry s
  let round := addRound_fromMemory entry rights
  have even : s.pc.toNat % 2 = 0 := by rw [entry.pc]; exact forwardEven base 180 entry.aligned (by decide)
  have front := addCall_sail s (pointAddCall_fromText entry.text entry.pc even)
  have body := pointCore_sail op u round.1 round.2.1
  refine ⟨front.trans body, ?_⟩
  have result := pointCore_reference op u round.1
  have args := addEntry_args s
  rw [show u.reg 10#5 = _ from args.target, pointReference, show u.reg 11#5 = _ from args.left,
    show u.reg 12#5 = _ from args.right] at result
  have same (p : Addr) : pointAt u p = pointAt s p := by
    apply pointAt_agrees
    intro i
    rw [show u.mem = s.mem from args.memory]
  rw [same, same] at result
  exact result

end Crypto.Ed25519.PublicKey.RISCV64
