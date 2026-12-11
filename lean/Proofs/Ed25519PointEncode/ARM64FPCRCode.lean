import Proofs.Ed25519PointEncode.ARM64FieldBorrow

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (localInstruction routineImage)

def scalarFPCRNeutral (op : Instr) : Bool :=
  localInstruction op || match op with
  | .bl .. | .tbz .. | .dataProc2 .W64 .LSRV .. => true
  | _ => false

def allFetchesScalar (program : Program) : Bool :=
  (List.range program.code.length).all fun offset =>
    ((program.readWordOff offset).bind Arm64.decode).all scalarFPCRNeutral

theorem allFetchesScalar_usesCode (a b : Program) (same : a.code = b.code) :
    allFetchesScalar a = allFetchesScalar b := by
  unfold allFetchesScalar Program.readWordOff
  rw [same]

theorem scalarOfFetch {prog : Program} {pc : Word} {op : Instr}
    (scalar : allFetchesScalar prog = true) (fetched : prog.fetch pc = some op) :
    scalarFPCRNeutral op = true := by
  unfold Program.fetch at fetched
  split at fetched
  next => contradiction
  next =>
    let offset := (pc - prog.base).toNat
    have inside : offset < prog.code.length := by
      by_contra! past
      have absent : prog.code.drop offset = [] := List.drop_eq_nil_iff.mpr past
      unfold Program.readWordOff at fetched
      split at fetched
      · contradiction
      · change (match prog.code.drop offset with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode = some op at fetched
        rw [absent] at fetched
        contradiction
    have checked := List.all_eq_true.mp scalar offset (List.mem_range.mpr inside)
    change ((prog.readWordOff offset).bind Arm64.decode).all scalarFPCRNeutral = true at checked
    rw [fetched] at checked
    exact checked

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem encoderAllScalar (base : Word) : allFetchesScalar (image base) = true := by
  rw [allFetchesScalar_usesCode (image base) (image 0#64) rfl]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem powerAllScalar (base : Word) :
    allFetchesScalar (Crypto.Ed25519.FePow.ARM64.powerProgram base) = true := by
  rw [allFetchesScalar_usesCode (Crypto.Ed25519.FePow.ARM64.powerProgram base) (Crypto.Ed25519.FePow.ARM64.powerProgram 0#64) rfl]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem multiplyAllScalar (base : Word) :
    allFetchesScalar (Crypto.Ed25519.FeMul.ARM64.image base) = true := by
  rw [allFetchesScalar_usesCode (Crypto.Ed25519.FeMul.ARM64.image base) (Crypto.Ed25519.FeMul.ARM64.image 0#64) rfl]
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem freezeAllScalar (base : Word) :
    allFetchesScalar (Crypto.Ed25519.Freeze.ARM64.image base) = true := by
  rw [allFetchesScalar_usesCode (Crypto.Ed25519.Freeze.ARM64.image base) (Crypto.Ed25519.Freeze.ARM64.image 0#64) rfl]
  decide +kernel

end Crypto.Ed25519.PointEncode.ARM64
