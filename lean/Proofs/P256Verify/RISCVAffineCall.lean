import Proofs.P256Verify.RISCVPointEntry
import Proofs.P256PointAffine.RISCVInvocation

namespace Crypto.P256.Verify.RISCV64.Affine

open Crypto.RISCV64 (CPU Addr Access Reg reg_put)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (stackRegion stackRegion_aligned regionSlice)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlot_index)
open Crypto.ARM64.Imported (caller_region_write)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.Poly1305.RISCV64 (Op execute scalar CodeGrants
  DataGrants dataEvents dataEvents_append data_grants_of_events aligned_add)
open Crypto.Secp256k1.ModPow.RISCV64 (liftProduct Readable Writable codeRegion)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.P256.PointAffine.RISCV64

set_option maxRecDepth 26000
set_option maxHeartbeats 3500000

open Crypto.P256.PointAffine

structure Context (base sp : BitVec 64) (s : CPU) : Prop where
  window : NativeWindow s.mem sp 992
  clear : (work sp 992).Disjoint (PointAffine.RISCV64.modulusTable base)
  clearExp : (work sp 992).Disjoint (PointAffine.RISCV64.exponentTable base)
  table : Readable s.mem (PointAffine.RISCV64.modulusTable base)
  exp : Readable s.mem (PointAffine.RISCV64.exponentTable base)
  code : Loaded (PointAffine.RISCV64.imagesAt base) s.mem
  wrapperExec : CodeGrants ((PointAffine.RISCV64.imagesAt base).bytes .wrapper) base s
  codeExtent : ∀ r, (Crypto.Secp256k1.ModPow.RISCV64.codeRegion (PointAffine.RISCV64.powerBase base) r).Valid
  codeAligned : ∀ r, ((PointAffine.RISCV64.powerImages base).address r).toNat % 2 = 0
  codeExec : ∀ r, s.mem.canExec (Crypto.Secp256k1.ModPow.RISCV64.codeRegion (PointAffine.RISCV64.powerBase base) r).base (Crypto.Secp256k1.ModPow.RISCV64.codeRegion (PointAffine.RISCV64.powerBase base) r).bytes = true
  primeWord : (readLimbs s.mem (PointAffine.RISCV64.modulusTable base).base).value = prime
  inverseWord : (s.mem.read64 ((PointAffine.RISCV64.modulusTable base).base + 32#64)).toNat = 1
  oneWord : (readLimbs s.mem ((PointAffine.RISCV64.modulusTable base).base + 40#64)).value = Crypto.P256.ModPow.encodeMont prime 1
  exponentWord : (readLimbs s.mem (PointAffine.RISCV64.exponentTable base).base).value = PointAffine.exponent

theorem invocation {base s t u}
    (prep : PointPrepared .normalize s t) (call : Entered (pointSite .normalize) base t u)
    (link : base.toNat % 2 = 0)
    (env : Context (base + destination .affine) (s.reg 2) u)
    (bounds : ∀ i : Fin 3, (readLimbs u.mem ((slotAt (s.reg 2) 384 96).base + BitVec.ofNat 64 (32 * i.val))).value < prime) :
    PointAffine.RISCV64.Invocation (base + destination .affine) u := by
  have w := env.window.toSpace
  have sp : u.reg 2 = s.reg 2 := (call.saved 2 (by decide)).trans (prep.saved 2 (by decide))
  have ieq : PointAffine.RISCV64.inputBuffer u = slotAt (s.reg 2) 384 96 :=
    congrArg (fun p => (⟨p,96⟩ : Region)) ((call.saved 10 (by decide)).trans prep.first)
  have oeq : PointAffine.RISCV64.outputBuffer u = slotAt (s.reg 2) 480 64 :=
    congrArg (fun p => (⟨p,64⟩ : Region)) ((call.saved 11 (by decide)).trans prep.second)
  have feq : PointAffine.RISCV64.stackBuffer u = substack (s.reg 2) 0 400 := by
    rw [PointAffine.RISCV64.stackBuffer,sp,Space.stack_zero]
  have ofit := w.slot 480 64 (by decide)
  have ffit := w.stack 0 400 (by decide)
  have ip := env.window.permit (w.slot 384 96 (by decide))
  have op := env.window.permit ofit
  have fp := env.window.permit ffit
  have ia := w.slot_align 384 96 (by decide)
  have oa := w.slot_align 480 64 (by decide)
  have fa := w.aligned_stack 0 400 (by decide) (by decide)
  exact {
    pc := call.target
    stackAvailable := by rw [sp]; exact Nat.le_trans (by decide : 400 ≤ 992) w.lower
    stackAligned := by rw [sp]; exact w.aligned
    returnAligned := by
      rw [call.link]
      change (base + 1606#64 + 4#64).toNat % 2 = 0
      bv_omega
    input := by rw [ieq]; exact ⟨ip.1.valid, ia, ip.1.read⟩
    output := by rw [oeq]; exact ⟨op.2.valid, oa, op.2.write⟩
    outputRead := by rw [oeq]; exact ⟨op.1.valid, oa, op.1.read⟩
    stackRead := by rw [feq]; exact ⟨fp.1.valid, fa, fp.1.read⟩
    stackWrite := by rw [feq]; exact ⟨fp.2.valid, fa, fp.2.write⟩
    table := env.table
    exp := env.exp
    stackInput := by rw [feq,ieq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackOutput := by rw [feq,oeq]; exact w.stack_slot _ _ _ _ (by decide) (by decide)
    stackTable := by rw [feq]; exact ffit.2.away env.clear
    stackExponent := by rw [feq]; exact ffit.2.away env.clearExp
    outputTable := by rw [oeq]; exact ofit.2.away env.clear
    outputExponent := by rw [oeq]; exact ofit.2.away env.clearExp
    separated := by rw [oeq,ieq]; exact w.slots _ _ _ _ (by decide) (by decide) (by decide)
    code := env.code
    wrapperExec := env.wrapperExec
    codeExtent := env.codeExtent
    codeAligned := env.codeAligned
    codeExec := env.codeExec
    primeWord := env.primeWord
    inverseWord := env.inverseWord
    oneWord := env.oneWord
    exponentWord := env.exponentWord
    canonical := by rw [ieq]; exact bounds }

end Crypto.P256.Verify.RISCV64.Affine
