import Proofs.Secp256k1PublicKey.RISCVRejectedSail
import Proofs.Secp256k1PointMul.RISCVBoundaryTrace

namespace Crypto.Secp256k1.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (checkFragment fetch_head)
open Crypto.X25519.Invert.RISCV64 (Op observations execute observations_append scalar)
open Crypto.Secp256k1.PointMul.RISCV64 (dataEvents saveCode restoreCode save_public restore_public)
open AES128GHASH.RV64 (loadBE loadSuffix loadStart appendByteCode LoadRegs)

set_option maxRecDepth 17000
set_option maxHeartbeats 800000

private theorem fixed_arity (op : Op) (s t : CPU) :
    ((op.accesses s).drop 1).length = ((op.accesses t).drop 1).length := by
  cases op with
  | shiftRight => rfl
  | core op =>
    cases op with
    | loadUnsignedWord | setIfZero | xorImmediate | branchNonnegative => rfl
    | core op =>
      cases op with
      | mul | sltu => rfl
      | core op =>
        cases op with
        | addImmediateWord => rfl
        | core instr =>
          cases instr with
          | sub | lui | jal => rfl
          | scalar i => rcases i with ⟨i, _⟩; cases i <;> rfl

theorem fragment_public {off : Nat} {ops : List Op} {s t : CPU}
    (checked : checkFragment (imagesAt 0) .main off ops = true) (pc : s.pc = t.pc)
    (data : dataEvents ops s = dataEvents ops t) : observations ops s = observations ops t := by
  induction ops generalizing s t off with
  | nil => rfl
  | cons i tail ih =>
    simp only [checkFragment, Bool.and_eq_true] at checked
    have flat : (i.accesses s).drop 1 ++ dataEvents tail (i.step s) =
        (i.accesses t).drop 1 ++ dataEvents tail (i.step t) := data
    obtain ⟨same, after⟩ := List.append_inj flat (fixed_arity i s t)
    have head : i.accesses s = i.accesses t := by
      calc
        _ = .fetch s.pc i.width :: (i.accesses s).drop 1 := fetch_head i s
        _ = .fetch t.pc i.width :: (i.accesses t).drop 1 := by rw [pc, same]
        _ = _ := (fetch_head i t).symm
    cases tail with
    | nil => exact congrArg (· :: []) head
    | cons j rest =>
      have straight : i.linear = true := by simpa using checked.1.2
      have next : (i.step s).pc = (i.step t).pc := by rw [i.linear_pc straight s, i.linear_pc straight t, pc]
      exact congrArg₂ List.cons head (ih checked.2 next after)


private theorem data_append (xs ys : List Op) (s : CPU) :
    dataEvents (xs ++ ys) s = dataEvents xs s ++ dataEvents ys (execute xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [List.cons_append, dataEvents, execute, List.foldl_cons, ← List.append_assoc] at ih ⊢
    rw [ih, List.append_assoc]

private theorem limb_addresses (s : CPU) (dest : Reg) (off : Nat)
    (layout : LoadRegs dest 9#5 31#5) :
    dataEvents (loadLimb dest off) s =
      (List.range 8).map fun i => Access.read (s.reg 9#5 + BitVec.ofNat 64 (off + i)) .byte := by
  have liftStart (d src : Reg) (addr : Addr) :
      (loadStart d src addr).map Op.core = [scalar (.load .byte d src addr) 4] := rfl
  have liftByte (d src tmp : Reg) (addr : Addr) :
      (appendByteCode d src tmp addr).map Op.core =
        [scalar (.slli d d 8) 2, scalar (.load .byte tmp src addr) 4, scalar (.or d d tmp) 4] := rfl
  have noWrite : (9#5 : Reg) ≠ dest := layout.baseDst
  simp (config := {decide := true}) [loadLimb, loadBE, loadSuffix, liftStart, liftByte, List.map_append, dataEvents, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    noWrite, BitVec.ofNat_add, -BitVec.toNat_ofNat]
  have values : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := by decide +kernel
  rw [values]
  simp only [List.map_cons, List.map_nil]
  change [Access.read (s.reg 9#5 + BitVec.ofNat 64 off) .byte, _ , _, _, _, _, _, _] =
    [Access.read (s.reg 9#5 + (BitVec.ofNat 64 off + 0#64)) .byte, _, _, _, _, _, _, _]
  rw [BitVec.add_zero]

private theorem scalar_addresses {s t : CPU} (same : s.reg 9#5 = t.reg 9#5) :
    dataEvents loadScalar s = dataEvents loadScalar t := by
  have app (xs ys : List Op) (v : CPU) :
      execute (xs ++ ys) v = execute ys (execute xs v) := by simp only [execute, List.foldl_append]
  have limb (d : Reg) (o : Nat) (l : LoadRegs d 9#5 31#5) (u v : CPU)
      (p : u.reg 9#5 = v.reg 9#5) : dataEvents (loadLimb d o) u = dataEvents (loadLimb d o) v := by
    rw [limb_addresses u d o l, limb_addresses v d o l, p]
  have l17 : LoadRegs 17 9 31 := by constructor <;> decide +kernel
  have l16 : LoadRegs 16 9 31 := by constructor <;> decide +kernel
  have l15 : LoadRegs 15 9 31 := by constructor <;> decide +kernel
  have l14 : LoadRegs 14 9 31 := by constructor <;> decide +kernel
  have preserves (d : Reg) (o : Nat) (l : LoadRegs d 9#5 31#5) {u v : CPU}
      (p : u.reg 9#5 = v.reg 9#5) :
      (execute (loadLimb d o) u).reg 9#5 = (execute (loadLimb d o) v).reg 9#5 :=
    (read_limb u d o l).source.trans (p.trans (read_limb v d o l).source.symm)
  have s1 := preserves 17 0 l17 same
  have s2 := preserves 16 8 l16 s1
  have s3 := preserves 15 16 l15 s2
  simp only [loadScalar, data_append, app]
  rw [limb 17 0 l17 _ _ same, limb 16 8 l16 _ _ s1, limb 15 16 l15 _ _ s2, limb 14 24 l14 _ _ s3]

structure SamePublic (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5
  input : s.reg 10#5 = t.reg 10#5
  output : s.reg 11#5 = t.reg 11#5
  acceptance : valid (inputValue s) = valid (inputValue t)

theorem entry_public {s t : CPU} (same : SamePublic s t) : observations entryCode s = observations entryCode t := by
  have a := save_effect s
  have b := save_effect t
  have x := pointer_effect (saved s)
  have y := pointer_effect (saved t)
  have stackPc : (saved s).pc = (saved t).pc := a.pc.trans ((congrArg (· + 28#64) same.pc).trans b.pc.symm)
  have ptrPc : (pointed s).pc = (pointed t).pc := x.pc.trans ((congrArg (· + 4#64) stackPc).trans y.pc.symm)
  have ptrReg : (pointed s).reg 9#5 = (pointed t).reg 9#5 :=
    x.input.trans (a.input.trans (same.input.trans (b.input.symm.trans y.input.symm)))
  have checkPtr : checkFragment (imagesAt 0) .main 28 pointPointers = true := by decide +kernel
  have checkInput : checkFragment (imagesAt 0) .main 32 loadScalar = true := by decide +kernel
  have pointerFlat : dataEvents pointPointers (saved s) = dataEvents pointPointers (saved t) := by
    change ([] : List Access) = []
    rfl
  have args : observations pointPointers (saved s) = observations pointPointers (saved t) :=
    @fragment_public 28 pointPointers (saved s) (saved t) checkPtr stackPc pointerFlat
  have flat : dataEvents loadScalar (pointed s) = dataEvents loadScalar (pointed t) :=
    @scalar_addresses (pointed s) (pointed t) ptrReg
  have bytes : observations loadScalar (pointed s) = observations loadScalar (pointed t) :=
    fragment_public (s := pointed s) (t := pointed t) (ops := loadScalar) checkInput ptrPc flat
  have app (xs ys : List Op) (v : CPU) :
      execute (xs ++ ys) v = execute ys (execute xs v) := by simp only [execute, List.foldl_append]
  simp only [entryCode, observations_append, app]
  change (observations saveCode s ++ observations pointPointers (saved s)) ++ observations loadScalar (pointed s) =
    (observations saveCode t ++ observations pointPointers (saved t)) ++ observations loadScalar (pointed t)
  rw [save_public same.pc same.stack, args, bytes]

theorem rejection_public {base : Addr} {s t : CPU} (c : Invocation base s) (d : Invocation base t)
    (same : SamePublic s t) (bad : valid (inputValue s) = false) :
    rejectedEvents s = rejectedEvents t := by
  have badT : valid (inputValue t) = false := same.acceptance.symm.trans bad
  have entryPC := (enter_native s).pc.trans ((congrArg (· + 328#64) same.pc).trans (enter_native t).pc.symm)
  have endPC := (rejected_returns c bad).1.trans (rejected_returns d badT).1.symm
  have endStack : (tested s).reg 2#5 = (tested t).reg 2#5 :=
    ((native_gate c).stack.trans (enter_native s).sp).trans ((congrArg (· - 400#64) same.stack).trans
      ((native_gate d).stack.trans (enter_native t).sp).symm)
  rw [rejectedEvents, rejectedEvents, entry_public same, gate_public entryPC, restore_public endPC endStack]

#print axioms rejection_public

end Crypto.Secp256k1.PublicKey.RISCV64
