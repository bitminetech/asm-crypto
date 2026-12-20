import Proofs.KzgComputeCells.ARMDecodePair
import Proofs.KzgVerifyBlobKzgProof.Workspace
import Proofs.KzgVerifyBlobKzgProof.Values

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.BlobToPoly.ARM64

open Arm64 (State Program)
open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.Kzg.FrMul (negInverse)
open Crypto.Kzg.FrFromDigest (radixSquared)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.Kzg.VerifyBlobKzgProof (Layout Input Space Workspace Data)

structure BlobVerifierSite (base : Word) (cpu : State) : Prop where
  count : countWord cpu = BitVec.ofNat 64 4096
  countAligned : (countArea cpu).base.toNat % 8 = 0
  loaded : ∀ image, (imageAt base image).CodeLoaded cpu.mem
  stackAligned : cpu.sp.toNat % 16 = 0
  linkAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  modulusAligned : (Child.constantsRegion (parserBase base)).base.toNat % 8 = 0
  radixAligned : (Child.radixRegion (parserBase base)).base.toNat % 8 = 0
  fixedValid : ∀ r ∈ fixedRegions base cpu, r.Valid
  stackFixed : ∀ r ∈ fixedRegions base cpu, (frameArea cpu).Disjoint r
  outputFixed : ∀ r ∈ fixedRegions base cpu, (outputArea cpu 4096).Disjoint r
  stackReadable : ∀ p, (frameArea cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWritable : ∀ p, (frameArea cpu).Contains p → cpu.mem.canWrite p 1 = true
  outputWritable : ∀ p, (outputArea cpu 4096).Contains p → cpu.mem.canWrite p 1 = true
  inputReadable : ∀ p, (inputArea cpu 4096).Contains p → cpu.mem.canRead p 1 = true
  fixedReadable : ∀ r ∈ fixedRegions base cpu, ∀ p, r.Contains p → cpu.mem.canRead p 1 = true
  radixMatch : (readLimbs cpu.mem (Child.radixRegion (parserBase base)).base).value = radixSquared
  constantsMatch : readLimbs cpu.mem (Child.constantsRegion (parserBase base)).base = modulusWords
  inverseMatch : cpu.mem.read64 ((Child.constantsRegion (parserBase base)).base + 32#64) =
    BitVec.ofNat 64 negInverse

variable {base : Word} {cpu : State} {l : Layout} {v : Input} {k : Stack}

theorem blob_input (arg : cpu.readReg64 .x0 = l.blob) : inputArea cpu 4096 = l.source .blob := by
  unfold inputArea
  rw [arg]
  rfl

theorem blob_output (arg : cpu.readReg64 .x2 = l.poly.base) : outputArea cpu 4096 = l.poly := by
  unfold outputArea
  rw [arg]
  rfl

def BlobVerifierSite.call (site : BlobVerifierSite base cpu)
    (s : Space l v k) (w : Workspace l v) (pc : cpu.pc = base) (live : cpu.status = .Running)
    (sp : cpu.sp = k.child) (fit : 224 ≤ k.depth)
    (arg : cpu.readReg64 .x0 = l.blob) (dest : cpu.readReg64 .x2 = l.poly.base) : Invocation base := by
  have inside : Within (frameArea cpu) k.full := by
    unfold frameArea
    rw [sp]
    exact Stack.child_in s.room fit
  have stackOut : (frameArea cpu).Disjoint (outputArea cpu 4096) := by
    rw [blob_output dest]
    exact fun p x => s.scratch p ⟨inside p x.1,w.poly_in p x.2⟩
  have target := blob_output dest
  have input := blob_input arg
  exact {
    cpu := cpu
    n := 4096
    pc := pc
    live := live
    count := site.count
    countAligned := site.countAligned
    loaded := site.loaded
    stackSpace := by rw [sp];exact fit.trans (Stack.available s.room)
    stackAligned := site.stackAligned
    linkAligned := site.linkAligned
    outputAligned := by rw [dest];exact w.aligned.2.1
    modulusAligned := site.modulusAligned
    radixAligned := site.radixAligned
    outputValid := by rw [target];exact w.poly
    inputValid := by rw [input];exact s.valid.input .blob
    fixedValid := site.fixedValid
    stackOutput := stackOut
    stackInput := by rw [input];exact fun p x => s.inputs .blob p ⟨inside p x.1,x.2⟩
    outputInput := by rw [target,input];exact fun p x => s.valid.stable .blob p ⟨x.2,w.poly_in p x.1⟩
    stackFixed := site.stackFixed
    outputFixed := site.outputFixed
    stackReadable := site.stackReadable
    stackWritable := site.stackWritable
    outputWritable := site.outputWritable
    inputReadable := site.inputReadable
    fixedReadable := site.fixedReadable
    radixMatch := site.radixMatch
    constantsMatch := site.constantsMatch
    inverseMatch := site.inverseMatch
  }

theorem BlobVerifierSite.input (site : BlobVerifierSite base cpu)
    (s : Space l v k) (w : Workspace l v) (pc : cpu.pc = base) (live : cpu.status = .Running)
    (sp : cpu.sp = k.child) (fit : 224 ≤ k.depth)
    (arg : cpu.readReg64 .x0 = l.blob) (dest : cpu.readReg64 .x2 = l.poly.base)
    (data : Data l v cpu.mem) :
    inputs (site.call s w pc live sp fit arg dest) = ComputeCells.fields v.blob := by
  change ComputeCells.fields (inputVector (n := 4096) cpu.mem (cpu.readReg64 .x0)) = _
  rw [arg]
  exact congrArg ComputeCells.fields data.blob

#print axioms blob_input
#print axioms blob_output
#print axioms BlobVerifierSite.input

end Crypto.Kzg.BlobToPoly.ARM64
