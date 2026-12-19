import Proofs.Secp256k1Sign.X86PointEntry
import Proofs.Secp256k1PointMul.X86Invocation

namespace Crypto.Secp256k1.Sign.X86_64.Multiply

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

structure Context (base sp : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  window : AuthorityWindow a sp 920
  clear : (work sp 920).Disjoint (PointMul.X86_64.tableAt base)
  tableRead : Readable a (PointMul.X86_64.tableAt base)
  tableReadonly : ∀ p, (PointMul.X86_64.tableAt base).Contains p → ¬a.writable p
  primeWord : (readLimbs (byteView s.mem) (PointMul.X86_64.tableAt base).base).value = PointAdd.prime
  inverseWord : (s.mem.readSize .q ((PointMul.X86_64.tableAt base).base + 32#64)).toNat = 0xd838091dd2253531
  coefficientWord : (readLimbs (byteView s.mem) ((PointMul.X86_64.tableAt base).base + 272#64)).value = PointAdd.coefficient.raw.val
  oneWord : (readLimbs (byteView s.mem) ((PointMul.X86_64.tableAt base).base + 40#64)).value = infinity.y.raw.val
  code : ∀ i, Crypto.X86_64.FieldReplay.loaded ((PointMul.X86_64.family base).bytes i) ((PointMul.X86_64.family base).address i) s
  executable : ∀ i, CodeAuthority ((PointMul.X86_64.family base).bytes i) ((PointMul.X86_64.family base).address i) a
  extents : ∀ i, (PointMul.X86_64.codeRegion base i).Valid
  canonicalCode : ∀ n : Nat, n ≤ 0x1238 → canonical (base + BitVec.ofNat 64 n) = true

theorem invocation {os base a s t u}
    (prep : PointPrepared true s t) (call : Entered os (pointSite true) base t u)
    (link : X86.canonical (base + BitVec.ofNat 64 (site (pointSite true)) + 5#64) = true)
    (env : Context (base + destination os .multiply) (s.regs.get .rsp) a u) :
    PointMul.X86_64.Invocation (base + destination os .multiply) a u := by
  have w := env.window.toSpace
  have sp : u.regs.get .rsp = s.regs.get .rsp - 8#64 := by rw [call.stack,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  have ieq : PointMul.X86_64.input u = slotAt (s.regs.get .rsp) 520 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved .rdi (by decide)).trans prep.first)
  have keq : PointMul.X86_64.exponent u = slotAt (s.regs.get .rsp) 488 32 :=
    congrArg (fun p => (⟨p,32⟩ : Region)) ((call.saved .rsi (by decide)).trans prep.second)
  have oeq : PointMul.X86_64.output u = slotAt (s.regs.get .rsp) 616 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved .rdx (by decide)).trans (prep.product rfl))
  have feq : PointMul.X86_64.frame u = substack (s.regs.get .rsp) 8 912 := by
    rw [PointMul.X86_64.frame,sp]; rfl
  have leq : PointMul.X86_64.returnSlot u = substack (s.regs.get .rsp) 0 8 := by rw [PointMul.X86_64.returnSlot,sp,Space.link_slot]
  have lp := env.window.permit (w.stack 0 8 (by decide))
  have child := w.child_stack 912 (by decide)
  have ofit := w.slot 616 96 (by decide)
  have ffit := w.stack 8 912 (by decide)
  have ip := env.window.permit (w.slot 520 96 (by decide))
  have kp := env.window.permit (w.slot 488 32 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 520 96 (by decide)
  have oa := w.slot_align 616 96 (by decide)
  exact {
    pc := call.target
    live := call.live
    aligned := by rw [sp]; exact child.2
    inputRead := by rw [ieq]; exact ip.1
    exponentRead := by rw [keq]; exact kp.1
    outputWrite := by rw [oeq]; exact op.2
    stackRead := by rw [feq]; exact fp.1
    stackWrite := by rw [feq]; exact fp.2
    returnRead := by rw [leq]; exact lp.1
    returnCanonical := by rw [call.link]; exact link
    tableRead := env.tableRead
    tableReadonly := env.tableReadonly
    separate := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    separateScalar := by rw [oeq,keq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    inputAligned := by rw [ieq]; exact ia
    scalarAligned := by rw [keq]; exact w.slot_align 488 32 (by decide)
    targetAligned := by rw [oeq]; exact oa
    frameInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameExponent := by rw [feq,keq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    frameTable := by rw [feq]; exact ffit.2.away env.clear
    frameReturn := by rw [feq,leq]; exact w.return_slot _ (by decide)
    outputReturn := by rw [oeq,leq]; exact fun p hp => w.stack_slot 0 8 616 96 (by decide) (by decide) p ⟨hp.2,hp.1⟩
    outputTable := by rw [oeq]; exact ofit.2.away env.clear
    primeWord := env.primeWord
    inverseWord := env.inverseWord
    coefficientWord := env.coefficientWord
    oneWord := env.oneWord
    code := env.code
    executable := env.executable
    extents := env.extents
    canonicalCode := env.canonicalCode }

end Crypto.Secp256k1.Sign.X86_64.Multiply
