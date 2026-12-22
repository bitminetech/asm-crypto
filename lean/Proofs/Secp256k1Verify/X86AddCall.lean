import Proofs.Secp256k1Verify.X86MulCall
import Proofs.Secp256k1PointMul.X86Invocation

namespace Crypto.Secp256k1.Verify.X86_64.Combine

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_slice regionSlice)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (byteView)
open Crypto.Keccak256 (byteLength)
open Crypto.Secp256k1.PointMul.X86_64

set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

open Crypto.Secp256k1.PointMul

open Crypto.P256.PointLoad.ARM64 (FieldOp)

private theorem add_targets {base sp : Val} {a : Authority} {s : Cpu} (w : Multiply.Context base sp a s)
    (i : PointAdd.X86_64.CallIndex) :
    canonical (PointAdd.X86_64.branchTarget (addBase base) i) = true ∧
      canonical (addBase base + BitVec.ofNat 64 (PointAdd.X86_64.linkOffset i)) = true := by
  have target (k : FieldOp) :
      canonical (addBase base + BitVec.ofInt 64 (PointAdd.X86_64.target k)) = true := by
    cases k
    · change canonical (base + 512#64 + 0xa60#64) = true
      simpa only [BitVec.add_assoc] using w.canonicalCode 0xc60 (by decide)
    · change canonical (base + 512#64 + 0xe30#64) = true
      simpa only [BitVec.add_assoc] using w.canonicalCode 0x1030 (by decide)
    · change canonical (base + 512#64 + 0xea0#64) = true
      simpa only [BitVec.add_assoc] using w.canonicalCode 0x10a0 (by decide)
  refine ⟨target _, ?_⟩
  have limit : 512 + PointAdd.X86_64.linkOffset i ≤ 0x1238 := by
    revert i
    decide +kernel
  change canonical (base + BitVec.ofNat 64 512 + BitVec.ofNat 64 (PointAdd.X86_64.linkOffset i)) = true
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact w.canonicalCode _ limit

theorem invocation {base a s t u}
    (prep : PointPrepared .combine s t) (call : Entered (pointSite .combine) base t u)
    (link : X86.canonical (base + BitVec.ofNat 64 (site (pointSite .combine)) + 5#64) = true)
    (env : Multiply.Context (base + destination .multiply) (s.regs.get .rsp) a u) :
    PointAdd.X86_64.Invocation (addBase (base + destination .multiply)) a u := by
  have w := env.window.toSpace
  have sp : u.regs.get .rsp = s.regs.get .rsp - 8#64 := by rw [call.stack,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  have ieq : PointAdd.X86_64.inputRegion u = slotAt (s.regs.get .rsp) 192 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved .rdi (by decide)).trans prep.first)
  have keq : PointAdd.X86_64.secondRegion u = slotAt (s.regs.get .rsp) 288 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved .rsi (by decide)).trans prep.second)
  have oeq : PointAdd.X86_64.outputBuffer u = slotAt (s.regs.get .rsp) 384 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved .rdx (by decide)).trans (prep.product (by decide)))
  have feq : PointAdd.X86_64.reserved u = substack (s.regs.get .rsp) 8 560 := by
    rw [PointAdd.X86_64.reserved,sp]; rfl
  have leq : PointAdd.X86_64.returnBuffer u = substack (s.regs.get .rsp) 0 8 := by rw [PointAdd.X86_64.returnBuffer,sp,Space.link_slot]
  have lp := env.window.permit (w.stack 0 8 (by decide))
  have child := w.child_stack 560 (by decide)
  have ofit := w.slot 384 96 (by decide)
  have ffit := w.stack 8 560 (by decide)
  have ip := env.window.permit (w.slot 192 96 (by decide))
  have kp := env.window.permit (w.slot 288 96 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 192 96 (by decide)
  have oa := w.slot_align 384 96 (by decide)
  have table : PointAdd.X86_64.tableAt (addBase (base + destination .multiply)) = PointMul.X86_64.tableAt (base + destination .multiply) := by
    unfold PointAdd.X86_64.tableAt PointMul.X86_64.tableAt addBase
    rw [BitVec.add_assoc]; rfl
  have span : PointAdd.X86_64.frameSpan u = substack (s.regs.get .rsp) 0 568 := by
    rw [PointAdd.X86_64.frameSpan,feq,Space.stack_zero]
    simp [substack,stackRegion,BitVec.sub_sub]
  have all := w.stack 0 568 (by decide)
  exact {
    pc := by rw [call.target,addBase,BitVec.add_assoc]; rfl
    live := call.live
    stackAligned := by rw [sp]; exact child.2
    input := by rw [ieq]; exact ip.1
    second := by rw [keq]; exact kp.1
    output := by rw [oeq]; exact op.2
    stackRead := by rw [feq]; exact fp.1
    stackWrite := by rw [feq]; exact fp.2
    returnRead := by rw [leq]; exact lp.1
    returnCanonical := by rw [call.link]; exact link
    inputAligned := by rw [ieq]; exact ia
    secondAligned := by rw [keq]; exact w.slot_align 288 96 (by decide)
    outputAligned := by rw [oeq]; exact oa
    separate := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    separateSecond := by rw [oeq,keq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    frameInput := by rw [span,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameSecond := by rw [span,keq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameOutput := by rw [span,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameTable := by rw [span,table]; exact all.2.away env.clear
    outputTable := by rw [oeq,table]; exact ofit.2.away env.clear
    primeWord := by rw [table]; exact env.primeWord
    inverseWord := by rw [table]; exact env.inverseWord
    coefficientWord := by rw [table]; exact env.coefficientWord
    tableRead := by rw [table]; exact env.tableRead
    tableReadonly := by rw [table]; exact env.tableReadonly
    frameValid := by rw [span]; exact all.1
    parentImage := env.code (.add .parent)
    parentExec := env.executable (.add .parent)
    childImage := fun k => env.code (.add (.field k))
    childExec := fun k => env.executable (.add (.field k))
    targets := add_targets env }

end Crypto.Secp256k1.Verify.X86_64.Combine
