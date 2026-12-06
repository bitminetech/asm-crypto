import Proofs.KzgCellChallenge.RISCVHashEntry
import Proofs.KzgChallenge.RISCVDigest

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.CellChallenge.RISCV64.Digest

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline
open Crypto.Kzg.Challenge.RISCV64.Digest (ChildInvocation childScope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside stackRegion_aligned)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read8 restricted_read64 restricted_scope
  restricted_exec restricted_read restricted_write)
open Crypto.Poly1305.RISCV64 (loaded)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrFromDigest.RISCV64 (stackRegion inputRegion outputRegion radixRegion constantRegion imageRegion multiplyBase)

structure ABI (args : Inputs) (outer inner : CPU) : Prop where
  output : inner.reg 10#5 = outer.reg 10#5
  input : inner.reg 11#5 = (args.digest (outer.reg 12#5)).base
  stack : inner.reg 2#5 = outer.reg 2#5 - 112#64

abbrev ChildImage := Crypto.Kzg.FrFromDigest.RISCV64.Image

structure Loaded (base : Addr) (s : CPU) : Prop where
  code : ∀ i : ChildImage, loaded i.bytes (i.address base) s
  executable : ∀ i : ChildImage, s.mem.canExec (i.address base) (byteLength i.bytes + 2) = true
  radix : (readLimbs s.mem (radixRegion base).base).value = Crypto.Kzg.FrFromDigest.radixSquared
  modulus : readLimbs s.mem (constantRegion base).base = Crypto.Kzg.FrSub.modulusWords
  inverse : s.mem.read64 ((constantRegion base).base + 32#64) = BitVec.ofNat 64 Crypto.Kzg.FrMul.negInverse

private theorem stack_slice {args : Inputs} {a b : CPU} (abi : ABI args a b) :
    stackRegion b = regionSlice (frame a) 256 224 := by
  have addr : b.reg 2#5 - 224#64 = a.reg 2#5 - 592#64 + BitVec.ofNat 64 256 := by
    rw [abi.stack]
    bv_omega
  exact congrArg (fun p : Addr => (⟨p, 224⟩ : Region)) addr

private theorem result_slice {args : Inputs} {a b : CPU} (abi : ABI args a b) :
    outputRegion b = (⟨a.reg 10#5, 32⟩ : Region) :=
  congrArg (fun p : Addr => (⟨p,32⟩ : Region)) abi.output

private theorem digest_slice {args : Inputs} {a b : CPU} (abi : ABI args a b) :
    inputRegion b = args.digest (a.reg 12#5) :=
  congrArg (fun p : Addr => (⟨p,32⟩ : Region)) abi.input

set_option maxHeartbeats 5500000 in
noncomputable def invocation {image : Image} {base : Addr} (c : RISCV64.Invocation image base) (s : CPU)
    (abi : ABI c.args c.cpu s) (pc : s.pc = digestBase image base)
    (code : Loaded (digestBase image base) s)
    (read : ∀ p, c.scope.protected p → s.mem.canRead p 1 = true)
    (write : ∀ p, c.scope.exclusive p → s.mem.canWrite p 1 = true)
    (codeAlign : (digestBase image base).toNat % 2 = 0)
    (multiplyAlign : (multiplyBase (digestBase image base)).toNat % 2 = 0)
    (linkAlign : (s.reg 1#5).toNat % 2 = 0)
    (radixAlign : (radixRegion (digestBase image base)).base.toNat % 8 = 0)
    (constantAlign : (constantRegion (digestBase image base)).base.toNat % 8 = 0) :
    ChildInvocation (digestBase image base) := by
  let d := digestBase image base
  let scope' := childScope d s
  let work := c.args.work (c.cpu.reg 12#5)
  let saved := frame c.cpu
  let result : Region := ⟨c.cpu.reg 10#5, 32⟩
  have w : work ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [work, exclusive]
  have f : saved ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [saved, exclusive]
  have o : result ∈ exclusive c.args (c.cpu.reg 10#5) (c.cpu.reg 12#5) (frame c.cpu) := by simp [result, exclusive]
  have pool : constantRegion d ∈ shared c.request (codeRegions image base) := by simp [d, shared, codeRegions]
  have rad : radixRegion d ∈ shared c.request (codeRegions image base) := by simp [d, shared, codeRegions]
  have text (i : ChildImage) : imageRegion d i ∈ shared c.request (codeRegions image base) := by
    cases i <;> simp [d, shared, codeRegions]
  have wv := c.geometry.valid _ (List.mem_append_right _ w)
  have sv := c.geometry.valid _ (List.mem_append_right _ f)
  have ov := c.geometry.valid _ (List.mem_append_right _ o)
  have atSaved : ∀ p, (stackRegion s).Contains p → saved.Contains p := by
    intro p hit
    rw [stack_slice abi] at hit
    exact regionSlice_inside _ _ _ sv (by change _ ≤ 592; decide) p hit
  have atDigest : ∀ p, (inputRegion s).Contains p → work.Contains p := by
    intro p hit
    rw [digest_slice abi] at hit
    exact digest_inside wv p hit
  have atResult : ∀ p, (outputRegion s).Contains p → result.Contains p := by
    intro p hit
    rw [result_slice abi] at hit
    exact hit
  have separated : ∀ p, scope'.shared p → ¬scope'.exclusive p := by
    intro p hs he
    rcases hs with ⟨i, textByte⟩ | poolByte | radixByte | inputByte
    · rcases he with outByte | stackByte
      · exact c.geometry.readWrite _ o _ (text i) p ⟨atResult p outByte, textByte⟩
      · exact c.geometry.readWrite _ f _ (text i) p ⟨atSaved p stackByte, textByte⟩
    · rcases he with outByte | stackByte
      · exact c.geometry.readWrite _ o _ pool p ⟨atResult p outByte, poolByte⟩
      · exact c.geometry.readWrite _ f _ pool p ⟨atSaved p stackByte, poolByte⟩
    · rcases he with outByte | stackByte
      · exact c.geometry.readWrite _ o _ rad p ⟨atResult p outByte, radixByte⟩
      · exact c.geometry.readWrite _ f _ rad p ⟨atSaved p stackByte, radixByte⟩
    · rcases he with outByte | stackByte
      · exact c.geometry.resultWork p ⟨atResult p outByte, atDigest p inputByte⟩
      · exact c.geometry.workStack p ⟨atDigest p inputByte, atSaved p stackByte⟩
  have ownsRead (p : Addr) (h : c.scope.protected p) (held : scope'.protected p) :
      (restrictMem scope' s.mem).canRead p 1 = true :=
    (restricted_read (fun i hi => by
      have zero : i = 0 := by omega
      subst i
      simpa using held)).trans (read p h)
  have ownsWrite (p : Addr) (h : c.scope.exclusive p) (held : scope'.exclusive p) :
      (restrictMem scope' s.mem).canWrite p 1 = true :=
    (restricted_write (fun i hi => by
      have zero : i = 0 := by omega
      subst i
      simpa using held)).trans (write p h)
  have codeValid (i : ChildImage) := c.geometry.valid _ (List.mem_append_left _ (text i))
  refine
    { cpu := view scope' s
      pc := pc
      image := ?_
      imageValid := codeValid
      executable := ?_
      codeAlign := codeAlign
      multiplyAlign := multiplyAlign
      stackAlign := ?_
      returnAlign := linkAlign
      radixAlign := radixAlign
      outputAlign := ?_
      constantAlign := constantAlign
      stackRoom := ?_
      stackValid := ?_
      inputValid := ?_
      radixValid := c.geometry.valid _ (List.mem_append_left _ rad)
      outputValid := ?_
      constantValid := c.geometry.valid _ (List.mem_append_left _ pool)
      stackInput := fun p h => c.geometry.workStack p ⟨atDigest p h.2, atSaved p h.1⟩
      outputInput := fun p h => c.geometry.resultWork p ⟨atResult p h.1, atDigest p h.2⟩
      stackRadix := fun p h => c.geometry.readWrite _ f _ rad p ⟨atSaved p h.1, h.2⟩
      stackOutput := fun p h => c.geometry.resultStack p ⟨atResult p h.2, atSaved p h.1⟩
      scopeSeparated := separated
      readInput := fun p h => ownsRead p (.inr ⟨_, w, atDigest p h⟩) (.inl (.inr (.inr (.inr h))))
      readRadix := fun p h => ownsRead p (.inl ⟨_, rad, h⟩) (.inl (.inr (.inr (.inl h))))
      readConstants := fun p h => ownsRead p (.inl ⟨_, pool, h⟩) (.inl (.inr (.inl h)))
      readStack := fun p h => ownsRead p (.inr ⟨_, f, atSaved p h⟩) (.inr (.inr h))
      writeStack := fun p h => ownsWrite p ⟨_, f, atSaved p h⟩ (.inr h)
      writeOutput := fun p h => ownsWrite p ⟨_, o, atResult p h⟩ (.inl h)
      radix := ?_
      constants := ?_
      inverse := by simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, restricted_read64] using code.inverse
      permissionScope := restricted_scope scope' s.mem }
  · intro i j within
    change UInt8.ofBitVec ((restrictMem scope' s.mem).read8 _) = _
    rw [restricted_read8]
    exact code.code i j within
  · intro i
    change (restrictMem scope' s.mem).canExec (i.address d) (byteLength i.bytes + 2) = true
    have p (j : Nat) (within : j < byteLength i.bytes + 2) :
        scope'.protected (i.address d + BitVec.ofNat 64 j) :=
      .inl (.inl ⟨i, caller_region_contains_offset _ (codeValid i) j within⟩)
    exact (restricted_exec p).trans (code.executable i)
  · change (s.reg 2#5).toNat % 16 = 0
    rw [abi.stack]
    exact stackRegion_aligned _ 112 c.stackAligned (by decide) (by have := c.availableStack; omega)
  · change (outputRegion s).base.toNat % 8 = 0
    rw [result_slice abi]
    exact c.geometry.aligned _ (List.mem_append_right _ o)
  · change 224 ≤ (s.reg 2#5).toNat
    rw [abi.stack, BitVec.toNat_sub]
    change 224 ≤ (2 ^ 64 - 112 + (c.cpu.reg 2#5).toNat) % 2 ^ 64
    have := c.availableStack
    have := (c.cpu.reg 2#5).isLt
    omega
  · change (stackRegion s).Valid
    rw [stack_slice abi]
    exact regionSlice_valid _ _ _ sv (by change _ ≤ 592; decide)
  · change (inputRegion s).Valid
    rw [digest_slice abi]
    exact digest_valid wv
  · change (outputRegion s).Valid
    rw [result_slice abi]
    exact ov
  · simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs, restricted_read64] using code.radix
  · simpa only [Crypto.BlsFp6Mul.RISCV64.view_mem, readLimbs, restricted_read64] using code.modulus

end Crypto.Kzg.CellChallenge.RISCV64.Digest
