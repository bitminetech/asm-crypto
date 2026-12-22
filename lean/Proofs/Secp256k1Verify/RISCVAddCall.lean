import Proofs.Secp256k1Verify.RISCVMulCall
import Proofs.Secp256k1PointMul.RISCVInvocation

namespace Crypto.Secp256k1.Verify.RISCV64.Combine

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.Poly1305.RISCV64 (CodeGrants aligned_add)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice regionSlice_valid regionSlice_inside
  regionSlices_disjoint disjoint_subsets)
open Crypto.Keccak256 (byteLength)
open Crypto.Secp256k1.PointMul.RISCV64

set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

open Crypto.Secp256k1.PointMul

theorem invocation {base s t u}
    (prep : PointPrepared .combine s t) (call : Entered (pointSite .combine) base t u)
    (env : Multiply.Context (base + destination .multiply) (s.reg 2) u) :
    PointAdd.RISCV64.Invocation (addBase (base + destination .multiply)) u := by
  have w := env.window.toSpace
  have sp : u.reg 2#5 = s.reg 2 := (call.saved 2 (by decide)).trans (prep.saved 2 (by decide))
  have ieq : PointAdd.RISCV64.inputBuffer u = slotAt (s.reg 2) 192 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 10 (by decide)).trans prep.first)
  have keq : PointAdd.RISCV64.secondBuffer u = slotAt (s.reg 2) 288 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 11 (by decide)).trans prep.second)
  have oeq : PointAdd.RISCV64.outputBuffer u = slotAt (s.reg 2) 384 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 12 (by decide)).trans (prep.product (by decide)))
  have feq : PointAdd.RISCV64.reserved u = substack (s.reg 2) 0 592 := by
    rw [PointAdd.RISCV64.reserved,sp,Space.stack_zero]
  have ofit := w.slot 384 96 (by decide)
  have ffit := w.stack 0 592 (by decide)
  have ip := env.window.permit (w.slot 192 96 (by decide))
  have kp := env.window.permit (w.slot 288 96 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 192 96 (by decide)
  have oa := w.slot_align 384 96 (by decide)
  have table : PointAdd.RISCV64.tableAt (addBase (base + destination .multiply)) = PointMul.RISCV64.tableAt (base + destination .multiply) := by
    unfold PointAdd.RISCV64.tableAt PointMul.RISCV64.tableAt addBase
    rw [BitVec.add_assoc]; rfl
  exact {
    pc := by rw [call.target,addBase,BitVec.add_assoc]; rfl
    stackAvailable := by rw [sp]; exact Nat.le_trans (by decide : 592 ≤ 992) w.lower
    stackAligned := by rw [sp]; exact w.aligned
    input := by rw [ieq]; exact ip.1
    second := by rw [keq]; exact kp.1
    output := by rw [oeq]; exact op.2
    stackRead := by rw [feq]; exact fp.1
    stackWrite := by rw [feq]; exact fp.2
    inputAligned := by rw [ieq]; exact ia
    secondAligned := by rw [keq]; exact w.slot_align 288 96 (by decide)
    outputAligned := by rw [oeq]; exact oa
    separate := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    separateSecond := by rw [oeq,keq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    stackInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackSecond := by rw [feq,keq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackTable := by rw [feq,table]; exact ffit.2.away env.clear
    outputTable := by rw [oeq,table]; exact ofit.2.away env.clear
    primeWord := by rw [table]; exact env.tablePrime
    inverseWord := by rw [table]; exact env.tableInverse
    coefficientWord := by rw [table]; exact env.tableCoefficient
    tableRead := by rw [table]; exact env.table
    literalAligned := by rw [table]; exact env.tableAligned
    parentImage := env.loaded.bytes (.add .parent)
    parentExec := env.executable (.add .parent)
    childImage := fun k => env.loaded.bytes (.add (.field k))
    childExec := fun k => env.executable (.add (.field k)) }

end Crypto.Secp256k1.Verify.RISCV64.Combine
