import Proofs.KzgVerifyKzgProof.X86ScalarSpace

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Scalar

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.FrFromDigest.X86_64 (stack wideStack)
open Crypto.Kzg.FrFromBytes.X86_64

structure Site (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  code : Crypto.X86_64.FieldReplay.loaded Crypto.Kzg.FrFromBytes.x86Instructions base cpu
  multiplyImage : Crypto.Kzg.FrMul.X86_64.loaded (multiplyBase base) cpu
  stackAlign : (stack cpu).toNat % 16 = 8
  radixAlign : (radixRegion base).base.toNat % 8 = 0
  constantsAlign : (constantsRegion base).base.toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  calleeValid : (multiplyCodeRegion base).Valid
  radixValid : (radixRegion base).Valid
  constantsValid : (constantsRegion base).Valid
  stackRadix : (wideStack cpu).Disjoint (radixRegion base)
  stackConstants : (wideStack cpu).Disjoint (constantsRegion base)
  stackCode : (wideStack cpu).Disjoint (codeRegion base)
  stackCallee : (wideStack cpu).Disjoint (multiplyCodeRegion base)
  outputCode : (outputRegion cpu).Disjoint (codeRegion base)
  outputCallee : (outputRegion cpu).Disjoint (multiplyCodeRegion base)
  outputConstants : (outputRegion cpu).Disjoint (constantsRegion base)
  codeRights : ∀ p, (codeRegion base).Contains p → canonical p = true ∧ authority.executable p
  calleeRights : ∀ p, (multiplyCodeRegion base).Contains p → canonical p = true ∧ authority.executable p
  codeReadOnly : ∀ p, authority.executable p → ¬authority.writable p
  outputRadix : (outputRegion cpu).Disjoint (radixRegion base)
  readInput : ∀ p, (inputRegion cpu).Contains p → canonical p = true ∧ authority.readable p
  readRadix : ∀ p, (radixRegion base).Contains p → canonical p = true ∧ authority.readable p
  readConstants : ∀ p, (constantsRegion base).Contains p → canonical p = true ∧ authority.readable p
  readStack : ∀ p, (wideStack cpu).Contains p → canonical p = true ∧ authority.readable p
  writeStack : ∀ p, (ownedStack cpu).Contains p → canonical p = true ∧ authority.writable p
  writeOutput : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  returnCanonical : canonical (cpu.mem.readSize .q (stack cpu)) = true
  radixImage : (readLimbs cpu.mem (radixRegion base).base).value = radixSquared
  modulusImage : Crypto.Kzg.FrMul.pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (multiplyBase base)) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (multiplyBase base) 32 = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

end Crypto.Kzg.VerifyKzgProof.X86_64.Scalar

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages


open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)


def scalarCall (p : Entry l v base fast auth a) (h : Launched l v base fast a s c)
    (q : c.scalar) (g : Scalar.Site (target c fast base) s auth) :
    Crypto.Kzg.BlobToPoly.X86_64.Parser.Passing (target c fast base) s auth := by
  have worker := p.inputs.valid.worker h.step.room
  have separate := h.scalar_separated p q
  exact {
    pc := h.pc
    live := h.live
    code := g.code
    multiplyImage := g.multiplyImage
    stackAlign := g.stackAlign
    radixAlign := g.radixAlign
    outputAlign := by rw [h.scalar_output q,VerifyImpl.Layout.at_slot];exact worker.aligned _
    constantsAlign := g.constantsAlign
    stackValid := (h.scalar_bounds p).1
    codeValid := g.codeValid
    calleeValid := g.calleeValid
    inputValid := by rw [h.scalar_input q];exact p.inputs.valid.input _
    radixValid := g.radixValid
    outputValid := by rw [h.scalar_output q];exact worker.slot _
    constantsValid := g.constantsValid
    stackInput := separate.1
    outputInput := separate.2.1
    stackRadix := g.stackRadix
    stackOutput := separate.2.2
    stackConstants := g.stackConstants
    stackCode := g.stackCode
    stackCallee := g.stackCallee
    outputCode := g.outputCode
    outputCallee := g.outputCallee
    outputConstants := g.outputConstants
    codeRights := g.codeRights
    calleeRights := g.calleeRights
    codeReadOnly := g.codeReadOnly
    outputRadix := g.outputRadix
    readInput := g.readInput
    readRadix := g.readRadix
    readConstants := g.readConstants
    readStack := g.readStack
    writeStack := g.writeStack
    writeOutput := g.writeOutput
    returnCanonical := g.returnCanonical
    radixImage := g.radixImage
    modulusImage := g.modulusImage
    inverseImage := g.inverseImage
    stackCoverage := by
      intro x hit
      let sp := s.regs.get .rsp
      have room : 136 ≤ sp.toNat := by
        unfold sp
        rw [h.sp]
        exact Nat.le_trans (by change 136 ≤ 3752;decide) (Stack.available p.inputs.room)
      have endAt : (sp-136#64).toNat + 136 = sp.toNat :=
        Crypto.HMACSHA256.frame_base_end sp 136 room
      change (sp-136#64).toNat ≤ x.toNat ∧ x.toNat < (sp-136#64).toNat+144 at hit
      by_cases link : sp.toNat ≤ x.toNat
      · refine .inl (.inr (.inr (.inr (.inl ?_))))
        change sp.toNat ≤ x.toNat ∧ x.toNat < sp.toNat + 8
        omega
      · refine .inr (.inl ?_)
        change (sp-136#64).toNat ≤ x.toNat ∧ x.toNat < (sp-136#64).toNat+136
        omega
  }

#print axioms scalarCall

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
