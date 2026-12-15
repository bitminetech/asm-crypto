import Proofs.BlsSkToPk.X86ADXCompressShift

namespace Crypto.BlsSkToPk.X86_64.ADX
open X86 Crypto.Baseline
open Crypto.BlsG1Compress.X86_64.ADX (affineEntry skIndex SkData constantsMember imageMember)
open Crypto.BlsG1Mul.Standard.X86_64.ADX (literalAt)
open Crypto.BlsSecretKey.X86_64 (tableRegion codeRegion)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG1Mul.Standard.X86_64 (clippedAuthority)
set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

def index (base : Val) (s : Cpu) := affineEntry (skIndex (compressBase base) s)
def region (base : Val) (s : Cpu) (i : Part) : Region :=
  ⟨(family base (index base s)).address i,byteLength ((family base (index base s)).bytes i)⟩
def codeAt (base : Val) (s : Cpu) (p : Val) := ∃ i, (region base s i).Contains p
def incoming (s : Cpu) : Region := ⟨s.regs.get .rsp,8⟩
def dataAt (base : Val) (s : Cpu) (p : Val) :=
  (tableRegion (secretBase base)).Contains p ∨
  (generatorXY base).Contains p ∨ (oneLiteral base).Contains p ∨ literalAt (mulBase base) p ∨
  constantsMember (compressBase base) (skIndex (compressBase base) s) p

def scopeAt (base : Val) (s : Cpu) : BorrowScope where
  shared p := codeAt base s p ∨ dataAt base s p ∨ (input s).Contains p ∨ (incoming s).Contains p
  exclusive p := (layoutAt s).area.Contains p ∨ (output s).Contains p

def authority (base : Val) (s : Cpu) (outer : Authority) :=
  clippedAuthority outer (scopeAt base s) (codeAt base s)

structure Resources (base : Val) (a : Authority) (s : Cpu) : Prop where
  mul : MulResources base a s
  validImages : ∀ i, (region base s i).Valid
  compression : SkData (compressBase base) s a
  compressTarget : canonical (compressBase base) = true
  validOutput : (output s).Valid
  alignOutput : (output s).base.toNat % 8 = 0
  alignInput : (input s).base.toNat % 8 = 0
  stackAway : ∀ p, (layoutAt s).area.Contains p → ¬(scopeAt base s).shared p
  outputAway : ∀ p, (output s).Contains p → ¬((scopeAt base s).shared p ∨ (layoutAt s).area.Contains p)
  readOutput : ∀ p, (output s).Contains p → canonical p = true ∧ a.readable p
  writeOutput : ∀ p, (output s).Contains p → canonical p = true ∧ a.writable p
  linkValid : (incoming s).Valid
  linkRead : ∀ p, (incoming s).Contains p → canonical p = true ∧ a.readable p
  returnPC : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true

variable {base : Val} {a : Authority} {s t : Cpu}

def compressStatic (base : Val) (s : Cpu) (p : Val) :=
  imageMember (compressBase base) (skIndex (compressBase base) s) p ∨
    constantsMember (compressBase base) (skIndex (compressBase base) s) p

theorem static_shared (base : Val) (s : Cpu) (p : Val) (h : compressStatic base s p) :
    (scopeAt base s).shared p := by
  rcases h with ⟨i,x⟩|x
  · exact .inl ⟨.compress i,x⟩
  · exact .inr (.inl (.inr (.inr (.inr (.inr x)))))

theorem Resources.good (r : Resources base a s) : (layoutAt s).Good := r.mul.start.parser.space

theorem Resources.parts (r : Resources base a s) (h : AtCompress base s t) :
    BlsG1Compress.X86_64.ADX.frame t = (layoutAt s).part 496 1384 ∧
    BlsG1Compress.X86_64.ADX.incoming t = linkSlot s ∧
    BlsG1Compress.X86_64.ADX.input t = (layoutAt s).part 2064 144 ∧
    BlsG1Compress.X86_64.ADX.output t = output s := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [BlsG1Compress.X86_64.ADX.frame,BlsG1Compress.X86_64.ADX.stack,h.stack]
    unfold Stack.part Stack.area Stack.bytes Stack.low layoutAt Crypto.HMACSHA256.stackRegion
      Crypto.HMACSHA256.regionSlice
    congr 1
    bv_omega
  · rw [BlsG1Compress.X86_64.ADX.incoming,BlsG1Compress.X86_64.ADX.stack,h.stack,link_eq]
  · rw [BlsG1Compress.X86_64.ADX.input,h.input]
    exact (layoutAt s).result_eq.symm
  · rw [BlsG1Compress.X86_64.ADX.output,h.output];rfl

theorem sameIndex (r : Resources base a s) (h : AtCompress base s t) :
    (affineEntry t).rip = (index base s).rip :=
  (BlsG1Compress.X86_64.ADX.sk_affine h.pc h.live (r.compression.childCanonical .affine)).trans
    (BlsG1Compress.X86_64.ADX.sk_affine (s := skIndex (compressBase base) s) rfl rfl
      (r.compression.childCanonical .affine)).symm

end Crypto.BlsSkToPk.X86_64.ADX
