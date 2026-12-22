import Proofs.Secp256k1Verify.X86PointEntry
import Proofs.Secp256k1PointAffine.X86Invocation

namespace Crypto.Secp256k1.Verify.X86_64.Affine

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append push_grants storeImmediate store_immediate_effect)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.Secp256k1.ModPow.X86_64 (Readable Writable)
open Crypto.Secp256k1.PointAffine.X86_64

set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

open Crypto.Secp256k1.PointAffine

structure Context (base sp : BitVec 64) (a : Authority) (s : Cpu) : Prop where
  window : AuthorityWindow a sp 920
  clear : (work sp 920).Disjoint (PointAffine.X86_64.modulusTable base)
  clearExp : (work sp 920).Disjoint (PointAffine.X86_64.exponentTable base)
  powerCanonical : X86.canonical (PointAffine.X86_64.powerBase base) = true
  powerReturnCanonical : X86.canonical (base + 79#64) = true
  table : Readable (PointAffine.X86_64.modulusTable base) a
  exp : Readable (PointAffine.X86_64.exponentTable base) a
  code : ∀ r : PointAffine.X86_64.Image, Crypto.X86_64.FieldReplay.loaded r.bytes (r.address base) s
  access : ∀ r : PointAffine.X86_64.Image, CodeAuthority r.bytes (r.address base) a
  powerCodeValid : (Crypto.Secp256k1.ModPow.X86_64.codeRegion (PointAffine.X86_64.powerBase base)).Valid
  multiplyCodeValid : (Crypto.Secp256k1.ModPow.X86_64.childCodeRegion (PointAffine.X86_64.powerBase base)).Valid
  primeWord : (readLimbs s.mem (PointAffine.X86_64.modulusTable base).base).value = prime
  inverseWord : (s.mem.readSize .q ((PointAffine.X86_64.modulusTable base).base + 32#64)).toNat = 0xd838091dd2253531
  oneWord : (readLimbs s.mem ((PointAffine.X86_64.modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  exponentWord : (readLimbs s.mem (PointAffine.X86_64.exponentTable base).base).value = PointAffine.exponent

theorem invocation {base a s t u}
    (prep : PointPrepared .normalize s t) (call : Entered (pointSite .normalize) base t u)
    (link : X86.canonical (base + BitVec.ofNat 64 (site (pointSite .normalize)) + 5#64) = true)
    (env : Context (base + destination .affine) (s.regs.get .rsp) a u)
    (bounds : ∀ i : Fin 3, (readLimbs u.mem ((slotAt (s.regs.get .rsp) 384 96).base + BitVec.ofNat 64 (32 * i.val))).value < prime) :
    PointAffine.X86_64.Invocation (base + destination .affine) a u := by
  have w := env.window.toSpace
  have sp : u.regs.get .rsp = s.regs.get .rsp - 8#64 := by rw [call.stack,prep.saved .rsp (by decide) (by decide) (by decide) (by decide)]
  have ieq : PointAffine.X86_64.inputBuffer u = slotAt (s.regs.get .rsp) 384 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved .rdi (by decide)).trans prep.first)
  have oeq : PointAffine.X86_64.outputBuffer u = slotAt (s.regs.get .rsp) 480 64 :=
    congrArg (fun p => (⟨p,64⟩ : Region)) ((call.saved .rsi (by decide)).trans prep.second)
  have feq : PointAffine.X86_64.stackBuffer u = substack (s.regs.get .rsp) 8 336 := by
    rw [PointAffine.X86_64.stackBuffer,sp]; rfl
  have leq : PointAffine.X86_64.returnBuffer u = substack (s.regs.get .rsp) 0 8 := by rw [PointAffine.X86_64.returnBuffer,sp,Space.link_slot]
  have lp := env.window.permit (w.stack 0 8 (by decide))
  have child := w.child_stack 336 (by decide)
  have ofit := w.slot 480 64 (by decide)
  have ffit := w.stack 8 336 (by decide)
  have ip := env.window.permit (w.slot 384 96 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  exact {
    pc := call.target
    live := call.live
    stackAvailable := by rw [sp]; exact child.1
    stackAlignment := by rw [sp]; exact child.2
    returnCanonical := by unfold PointAffine.X86_64.returnBuffer; simp only; rw [call.link]; exact link
    powerCanonical := env.powerCanonical
    powerReturnCanonical := env.powerReturnCanonical
    input := by rw [ieq]; exact ⟨ip.1.valid, ip.1.grant⟩
    output := by rw [oeq]; exact ⟨op.2.valid, op.2.grant⟩
    outputRead := by rw [oeq]; exact ⟨op.1.valid, op.1.grant⟩
    stackRead := by rw [feq]; exact ⟨fp.1.valid, fp.1.grant⟩
    stackWrite := by rw [feq]; exact ⟨fp.2.valid, fp.2.grant⟩
    returns := by rw [leq]; exact ⟨lp.1.valid, lp.1.grant⟩
    table := env.table
    exp := env.exp
    stackInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackTable := by rw [feq]; exact ffit.2.away env.clear
    stackExponent := by rw [feq]; exact ffit.2.away env.clearExp
    stackReturn := by rw [feq,leq]; exact w.return_slot _ (by decide)
    outputReturn := by rw [oeq,leq]; exact fun p hp => w.stack_slot 0 8 480 64 (by decide) (by decide) p ⟨hp.2,hp.1⟩
    outputTable := by rw [oeq]; exact ofit.2.away env.clear
    outputExponent := by rw [oeq]; exact ofit.2.away env.clearExp
    separated := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    code := env.code
    access := env.access
    powerCodeValid := env.powerCodeValid
    multiplyCodeValid := env.multiplyCodeValid
    primeWord := env.primeWord
    inverseWord := env.inverseWord
    oneWord := env.oneWord
    exponentWord := env.exponentWord
    canonical := by rw [ieq]; exact bounds }

end Crypto.Secp256k1.Verify.X86_64.Affine
