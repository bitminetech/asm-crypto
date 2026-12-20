import Proofs.KzgComputeCells.X86DecodePair
import Proofs.KzgVerifyBlobKzgProof.Workspace
import Proofs.KzgVerifyBlobKzgProof.Values

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.BlobToPoly.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (CodeAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrMul (pack negInverse)
open Crypto.Kzg.FrSub (modulus)
open Crypto.Kzg.FrFromDigest (radixSquared)
open Crypto.Kzg.RootsOfUnity.Qualified.X86_64 (restrict restrict_scoped)
open Crypto.ARM64.Imported (caller_region_contains_offset)

open Crypto.BlsMillerLoop (Stack Within)
open Crypto.Kzg.VerifyBlobKzgProof (Layout Input Space Workspace Data)

structure BlobVerifierSite (base : Val) (cpu : Cpu) (authority : Authority) : Prop where
  count : countWord cpu = BitVec.ofNat 64 4096
  countAlign : (countArea cpu).base.toNat % 8 = 0
  image : ∀ (r : Image), loaded r.bytes (r.address base) cpu
  codeExec : ∀ (r : Image) (i : Nat), i < byteLength r.bytes →
    canonical (r.address base + BitVec.ofNat 64 i) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 i)
  stackAlign : (cpu.regs.get .rsp).toNat % 16 = 8
  radixAlign : (Child.radixRegion (parserBase base)).base.toNat % 8 = 0
  poolAlign : (Child.constantsRegion (parserBase base)).base.toNat % 8 = 0
  linkCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  fixedValid : ∀ r ∈ fixedRegions base cpu, r.Valid
  stackFixed : ∀ r ∈ fixedRegions base cpu, (stackArea cpu).Disjoint r
  outputFixed : ∀ r ∈ fixedRegions base cpu, (outputArea cpu 4096).Disjoint r
  readable : ∀ p, (scope base cpu 4096).shared p ∨ (stackArea cpu).Contains p →
    canonical p = true ∧ authority.readable p
  writable : ∀ p, (scope base cpu 4096).exclusive p → canonical p = true ∧ authority.writable p
  radixImage : (readLimbs cpu.mem (Child.radixRegion (parserBase base)).base).value = radixSquared
  modulusImage : pack (Crypto.Kzg.FrMul.X86_64.correctionConstants cpu (Child.multiplyBase (parserBase base))) = modulus
  inverseImage : Crypto.Kzg.FrMul.X86_64.constantWord cpu (Child.multiplyBase (parserBase base)) 32 =
    BitVec.ofNat 64 negInverse
  code : ∀ (r : Image), CodeAuthority r.bytes (r.address base) authority
  permissions : ScopedAuthority (scope base cpu 4096) authority

variable {base : Val} {cpu : Cpu} {authority : Authority} {l : Layout} {v : Input} {k : Stack}

theorem blob_input (arg : cpu.regs.get .rdi = l.blob) : inputArea cpu 4096 = l.source .blob := by
  unfold inputArea
  rw [arg]
  rfl

theorem blob_output (arg : cpu.regs.get .rdx = l.poly.base) : outputArea cpu 4096 = l.poly := by
  unfold outputArea
  rw [arg]
  rfl

def BlobVerifierSite.call (site : BlobVerifierSite base cpu authority)
    (s : Space l v k) (w : Workspace l v) (pc : cpu.rip = base) (live : cpu.ms = none)
    (sp : cpu.regs.get .rsp = k.child) (fit : 200 ≤ k.depth)
    (arg : cpu.regs.get .rdi = l.blob) (dest : cpu.regs.get .rdx = l.poly.base) : Invocation base := by
  have inside : Within (stackArea cpu) k.full := by
    unfold stackArea
    rw [sp]
    exact Stack.child_in s.room fit
  have stackOut : (stackArea cpu).Disjoint (outputArea cpu 4096) := by
    rw [blob_output dest]
    exact fun p x => s.scratch p ⟨inside p x.1,w.poly_in p x.2⟩
  have target := blob_output dest
  have input := blob_input arg
  exact {
    cpu := cpu
    n := 4096
    authority := authority
    pc := pc
    live := live
    count := site.count
    countAlign := site.countAlign
    image := site.image
    codeExec := site.codeExec
    stackRoom := by rw [sp];exact fit.trans (Stack.available s.room)
    stackAlign := site.stackAlign
    outputAlign := by rw [dest];exact w.aligned.2.1
    radixAlign := site.radixAlign
    poolAlign := site.poolAlign
    linkCanonical := site.linkCanonical
    inputValid := by rw [input];exact s.valid.input .blob
    outputValid := by rw [target];exact w.poly
    fixedValid := site.fixedValid
    stackFixed := site.stackFixed
    outputFixed := site.outputFixed
    stackOutput := stackOut
    stackInput := by rw [input];exact fun p x => s.inputs .blob p ⟨inside p x.1,x.2⟩
    outputInput := by rw [target,input];exact fun p x => s.valid.stable .blob p ⟨x.2,w.poly_in p x.1⟩
    readable := site.readable
    writable := site.writable
    radixImage := site.radixImage
    modulusImage := site.modulusImage
    inverseImage := site.inverseImage
    code := site.code
    permissions := site.permissions
  }

theorem BlobVerifierSite.input (site : BlobVerifierSite base cpu authority)
    (s : Space l v k) (w : Workspace l v) (pc : cpu.rip = base) (live : cpu.ms = none)
    (sp : cpu.regs.get .rsp = k.child) (fit : 200 ≤ k.depth)
    (arg : cpu.regs.get .rdi = l.blob) (dest : cpu.regs.get .rdx = l.poly.base)
    (data : Data l v (Crypto.X86_64.byteView cpu.mem)) :
    inputs (site.call s w pc live sp fit arg dest) = ComputeCells.fields v.blob := by
  change ComputeCells.fields (inputVector (n := 4096) cpu.mem (cpu.regs.get .rdi)) = _
  rw [arg]
  exact congrArg ComputeCells.fields data.blob

#print axioms blob_input
#print axioms blob_output
#print axioms BlobVerifierSite.input

end Crypto.Kzg.BlobToPoly.X86_64
