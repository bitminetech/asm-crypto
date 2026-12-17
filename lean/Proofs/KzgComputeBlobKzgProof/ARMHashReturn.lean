import Proofs.KzgComputeBlobKzgProof.ARMHashKeep

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Region → Prop}

variable {base : Word} {s t u v : State} {size tick : Nat}

variable {c : Invocation rom base s size} {d : Invocation rom base t size}

open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)
open Crypto.ARM64.SHA (PreservedVectors)

def finalOrigin (s u : State) := {s with vregs := u.vregs}

structure VectorFrame (image : HashImage) (s v : State) : Prop where
  kept : PreservedVectors s v
  scalar : image.fast = false → v.vregs = s.vregs

open Crypto.Kzg.ExtendedCells (serialized)
open Crypto.ChaCha20 (readBytes)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.Challenge.ARM64 (exclusiveRegions)

private theorem scalar_bytes (x : State) (p : Address) :
    toLE 32 (Crypto.P256.ModAdd.ARM64.readLimbs x.mem p).value = readBytes x.mem p 32 := by
  rw [← serialized]
  rfl

theorem resume_hash {image : HashImage} {load : HashLoad image c}
    {env : Environment rom base s size} {fpcr : BitVec 32} {events : Trace} (a : Hashing c u)
    (run : HashRun load a env fpcr tick events v) :
    Decoded (buffers s size) (source s) (commitmentBytes s) v.mem ∧ Resume s (finalOrigin s v) v ∧ v.pc = base + 140#64 ∧
    v.readReg64 .x19 = (buffers s size).settings ∧
    v.readReg64 .x23 = (buffers s size).output.base ∧
    v.readReg64 .x24 = (buffers s size).poly.base ∧
    v.readReg64 .x25 = (buffers s size).scalar.base ∧
    VectorFrame image s v := by
  have result := run.result
  have abi := result.abi
  refine ⟨?_,⟨abi.stack.trans a.args.stack,result.live,abi.threadPointer.trans a.anchor.thread,rfl,
    abi.fpsr.trans a.anchor.fpsr,(congrFun abi.nonvolatile 0).trans a.anchor.x18⟩,
    result.returned.trans a.link,(congrFun abi.nonvolatile 1).trans a.setup,
    (congrFun abi.nonvolatile 5).trans a.dest,
    (congrFun abi.nonvolatile 6).trans a.poly,
    (congrFun abi.nonvolatile 7).trans a.scalar,?_,fun h => (abi.scalar h).trans a.anchor.vectors⟩
  · apply Decoded.of_bytes a.valid
    rw [← scalar_bytes]
    rw [← a.args.result_area]
    exact result.value
  · intro r lo hi
    have eq := abi.vectors r lo hi
    change v.readVReg128 r = u.readVReg128 r at eq
    simpa only [Arm64.State.readVReg128,a.anchor.vectors] using eq

theorem HashRun.unchanged {image : HashImage} {load : HashLoad image c} {a : Hashing c u}
    {env : Environment rom base s size} {fpcr : BitVec 32} {events : Trace}
    (run : HashRun load a env fpcr tick events v) :
    Parsed (buffers s size) (source s) v.mem ∧ OutputSame c v := by
  constructor
  · refine a.parsed.keep a.call.ready ?_
    intro p hit
    apply run.keeps p (.inr (.inr (.inl (a.call.ready.poly_inside p hit))))
    rintro ⟨r,member,owned⟩
    simp only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [a.args.result_area] at owned
      exact a.call.ready.poly_scalar p ⟨hit,owned⟩
    · exact a.call.ready.poly_transcript p ⟨hit,a.args.work_inside a.call p owned⟩
    · exact c.mapping.stackStorage p ⟨a.args.inside a.call.parent p owned,a.call.ready.poly_inside p hit⟩
  · intro p hit
    refine (run.keeps p (.inr (.inr (.inr hit))) ?_).trans (a.same p hit)
    rintro ⟨r,member,owned⟩
    simp only [exclusiveRegions,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [a.args.result_area] at owned
      exact a.call.ready.outputScratch p ⟨hit,a.call.ready.scalar_inside p owned⟩
    · exact a.call.ready.outputScratch p ⟨hit,a.call.ready.transcript_inside p (a.args.work_inside a.call p owned)⟩
    · exact c.mapping.stackOutput p ⟨a.args.inside a.call.parent p owned,hit⟩

#print axioms resume_hash
#print axioms HashRun.unchanged

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
