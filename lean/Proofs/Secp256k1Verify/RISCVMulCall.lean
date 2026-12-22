import Proofs.Secp256k1Verify.RISCVPointEntry
import Proofs.Secp256k1PointMul.RISCVInvocation

namespace Crypto.Secp256k1.Verify.RISCV64.Multiply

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

structure Context (base sp : BitVec 64) (s : CPU) : Prop where
  window : NativeWindow s.mem sp 992
  clear : (work sp 992).Disjoint (PointMul.RISCV64.tableAt base)
  table : Readable s.mem (PointMul.RISCV64.tableAt base)
  tableAligned : (PointMul.RISCV64.tableAt base).base.toNat % 8 = 0
  tablePrime : (readLimbs s.mem (PointMul.RISCV64.tableAt base).base).value = PointAdd.prime
  tableInverse : (s.mem.read64 ((PointMul.RISCV64.tableAt base).base + 32#64)).toNat = 0xd838091dd2253531
  tableCoefficient : (readLimbs s.mem ((PointMul.RISCV64.tableAt base).base + 272#64)).value = PointAdd.coefficient.raw.val
  tableOne : (readLimbs s.mem ((PointMul.RISCV64.tableAt base).base + 40#64)).value = infinity.y.raw.val
  loaded : Loaded (PointMul.RISCV64.imagesAt base) s.mem
  codeExtent : ∀ i, (PointMul.RISCV64.codeRegion base i).Valid
  executable : ∀ i, CodeGrants ((PointMul.RISCV64.imagesAt base).bytes i) ((PointMul.RISCV64.imagesAt base).address i) s
  geometry : PointMul.RISCV64.Geometry base

theorem invocation {base s t u}
    (prep : PointPrepared .generator s t) (call : Entered (pointSite .generator) base t u)
    (link : base.toNat % 2 = 0)
    (env : Context (base + destination .multiply) (s.reg 2) u) :
    PointMul.RISCV64.Invocation (base + destination .multiply) u := by
  have w := env.window.toSpace
  have sp : u.reg 2#5 = s.reg 2 := (call.saved 2 (by decide)).trans (prep.saved 2 (by decide))
  have ieq : PointMul.RISCV64.input u = slotAt (s.reg 2) 96 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 10 (by decide)).trans prep.first)
  have keq : PointMul.RISCV64.exponent u = slotAt (s.reg 2) 672 32 :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ((call.saved 11 (by decide)).trans prep.second)
  have oeq : PointMul.RISCV64.output u = slotAt (s.reg 2) 192 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 12 (by decide)).trans (prep.product (by decide)))
  have feq : PointMul.RISCV64.frame u = substack (s.reg 2) 0 992 := by
    rw [PointMul.RISCV64.frame,sp,Space.stack_zero]
  have ofit := w.slot 192 96 (by decide)
  have ffit := w.stack 0 992 (by decide)
  have ip := env.window.permit (w.slot 96 96 (by decide))
  have kp := env.window.permit (w.slot 672 32 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 96 96 (by decide)
  have oa := w.slot_align 192 96 (by decide)
  exact {
    pc := call.target
    stackAvailable := by rw [sp]; exact Nat.le_trans (by decide : 992 ≤ 992) w.lower
    stackAligned := by rw [sp]; exact w.aligned
    returnAligned := by
      change u.reg 1 &&& ~~~(1#64) = u.reg 1
      rw [call.link]
      change (base + 1586#64 + 4#64) &&& ~~~(1#64) = base + 1586#64 + 4#64
      apply Crypto.Poly1305.RISCV64.align_link
      bv_omega
    inputRead := by rw [ieq]; exact ip.1
    exponentRead := by rw [keq]; exact kp.1
    outputWrite := by rw [oeq]; exact op.2
    stackRead := by rw [feq]; exact fp.1
    stackWrite := by rw [feq]; exact fp.2
    table := env.table
    inputAligned := by rw [ieq]; exact ia
    scalarAligned := by rw [keq]; exact w.slot_align 672 32 (by decide)
    targetAligned := by rw [oeq]; exact oa
    tableAligned := env.tableAligned
    separate := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    separateScalar := by rw [oeq,keq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    frameInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameScalar := by rw [feq,keq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameTable := by rw [feq]; exact ffit.2.away env.clear
    outputTable := by rw [oeq]; exact ofit.2.away env.clear
    tablePrime := env.tablePrime
    tableInverse := env.tableInverse
    tableCoefficient := env.tableCoefficient
    tableOne := env.tableOne
    loaded := env.loaded
    codeExtent := env.codeExtent
    executable := env.executable
    geometry := env.geometry }

end Crypto.Secp256k1.Verify.RISCV64.Multiply

namespace Crypto.Secp256k1.Verify.RISCV64.Peer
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
    (prep : PointPrepared .peer s t) (call : Entered (pointSite .peer) base t u)
    (link : base.toNat % 2 = 0)
    (env : Multiply.Context (base + destination .multiply) (s.reg 2) u) :
    PointMul.RISCV64.Invocation (base + destination .multiply) u := by
  have w := env.window.toSpace
  have sp : u.reg 2#5 = s.reg 2 := (call.saved 2 (by decide)).trans (prep.saved 2 (by decide))
  have ieq : PointMul.RISCV64.input u = slotAt (s.reg 2) 0 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 10 (by decide)).trans prep.first)
  have keq : PointMul.RISCV64.exponent u = slotAt (s.reg 2) 704 32 :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ((call.saved 11 (by decide)).trans prep.second)
  have oeq : PointMul.RISCV64.output u = slotAt (s.reg 2) 288 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 12 (by decide)).trans (prep.product (by decide)))
  have feq : PointMul.RISCV64.frame u = substack (s.reg 2) 0 992 := by
    rw [PointMul.RISCV64.frame,sp,Space.stack_zero]
  have ofit := w.slot 288 96 (by decide)
  have ffit := w.stack 0 992 (by decide)
  have ip := env.window.permit (w.slot 0 96 (by decide))
  have kp := env.window.permit (w.slot 704 32 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 0 96 (by decide)
  have oa := w.slot_align 288 96 (by decide)
  exact {
    pc := call.target
    stackAvailable := by rw [sp]; exact Nat.le_trans (by decide : 992 ≤ 992) w.lower
    stackAligned := by rw [sp]; exact w.aligned
    returnAligned := by
      change u.reg 1 &&& ~~~(1#64) = u.reg 1
      rw [call.link]
      change (base + 1596#64 + 4#64) &&& ~~~(1#64) = base + 1596#64 + 4#64
      apply Crypto.Poly1305.RISCV64.align_link
      bv_omega
    inputRead := by rw [ieq]; exact ip.1
    exponentRead := by rw [keq]; exact kp.1
    outputWrite := by rw [oeq]; exact op.2
    stackRead := by rw [feq]; exact fp.1
    stackWrite := by rw [feq]; exact fp.2
    table := env.table
    inputAligned := by rw [ieq]; exact ia
    scalarAligned := by rw [keq]; exact w.slot_align 704 32 (by decide)
    targetAligned := by rw [oeq]; exact oa
    tableAligned := env.tableAligned
    separate := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    separateScalar := by rw [oeq,keq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    frameInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameScalar := by rw [feq,keq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameTable := by rw [feq]; exact ffit.2.away env.clear
    outputTable := by rw [oeq]; exact ofit.2.away env.clear
    tablePrime := env.tablePrime
    tableInverse := env.tableInverse
    tableCoefficient := env.tableCoefficient
    tableOne := env.tableOne
    loaded := env.loaded
    codeExtent := env.codeExtent
    executable := env.executable
    geometry := env.geometry }

end Crypto.Secp256k1.Verify.RISCV64.Peer
