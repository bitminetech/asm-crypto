import Proofs.BlsG2MulNegX.RISCVMulPlacement

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5500000
namespace Crypto.BlsG2MulNegX.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations)
open Crypto.BlsG1Double.RISCV64 (ReturnFacts)
open Crypto.HMACSHA256.ARM64 (writeWords read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG2Double.RISCV64 (read_slice write_slice)
open Crypto.Baseline (Region)
variable {base : Addr} {c : Invocation base} {s t : CPU}

open Crypto.BlsG2Double (pointRegion)

theorem link_even (c : Invocation base) (k : Nat) (hk : (BitVec.ofNat 64 k).toNat % 2 = 0) :
    (c.cpu.pc + BitVec.ofNat 64 k).toNat % 2 = 0 := by
  have a : c.cpu.pc.toNat % 2 = 0 := c.placed.even .main
  rw [BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64),Nat.add_mod,a,hk]

theorem frame_aligned (c : Invocation base) : (frame c.cpu).base.toNat % 16 = 0 := by
  change (c.cpu.reg 2 - 112#64).toNat % 16 = 0
  rw [BitVec.toNat_sub]
  change ((2^64-112+(c.cpu.reg 2).toNat) % 2^64) % 16 = 0
  have := c.stackAligned
  omega

theorem MulEntry.inside (h : MulEntry c s) (p : Addr)
    (hit : (BlsG2Mul.Standard.RISCV64.stackRegion s).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [h.stack] at hit
  exact slice_inside (stackRegion c.cpu) 0 3312 (c.destValid .stack)
    (by change 0+3312 ≤ 3424;decide) (by decide) p hit

theorem MulEntry.inputs (h : MulEntry c s) :
    BlsG2Mul.Standard.RISCV64.point s = point c.cpu ∧
    BlsG2Mul.Standard.RISCV64.scalarRegion s = source c.cpu .scalar ∧
    BlsG2Mul.Standard.RISCV64.output s = pos c.cpu :=
  ⟨h.src,congrArg (fun p => (⟨p,32⟩ : Region)) h.key,h.dst⟩

def mul_resources (c : Invocation base) (h : MulEntry c s) :
    BlsG2Mul.Standard.RISCV64.Resources (mulBase c.cpu.pc) := by
  have src := h.inputs.1
  have key := h.inputs.2.1
  have dst := h.inputs.2.2
  have pool := h.pool_eq.1
  have arithmetic := h.pool_eq.2.1
  have one := h.pool_eq.2.2.1
  have infinity := h.pool_eq.2.2.2
  have fit : 0+3312 ≤ (destination c.cpu .stack).bytes := by change 0+3312 ≤ 3424;decide
  have safe (i : Input) : (BlsG2Mul.Standard.RISCV64.stackRegion s).Disjoint (source c.cpu i) :=
    fun p hp => c.immutable .stack i p ⟨h.inside p hp.1,hp.2⟩
  exact {
    cpu := s
    pc := h.pc
    placed := h.placement
    sourceValid := by rw [src];exact c.sourceValid .point
    outputValid := by rw [dst];exact c.destValid .pos
    stackValid := by rw [h.stack];exact slice_valid _ _ _ (c.destValid .stack) fit (by decide)
    poolValid := by rw [pool];exact c.sourceValid .pool
    codeValid := fun r => by rw [h.extent_eq];exact c.codeValid (.mul r)
    arithmeticValid := fun op => by rw [arithmetic];exact c.sourceValid (.arithmetic op)
    stackArithmetic := fun op => by rw [arithmetic];exact safe (.arithmetic op)
    outArithmetic := fun op => by rw [dst,arithmetic];exact c.immutable .pos (.arithmetic op)
    readArithmetic := fun op => by rw [arithmetic];exact h.read (.arithmetic op)
    arithmeticModulus := fun op => by rw [arithmetic];exact h.pool.arithmetic op
    stackSource := by rw [src];exact safe .point
    stackOutput := by
      rw [dst]
      exact fun p hp => c.disjoint .stack .pos (by decide) p ⟨h.inside p hp.1,hp.2⟩
    stackPool := by rw [pool];exact safe .pool
    stackCode := fun r => by
      rw [h.extent_eq]
      exact fun p hp => c.separate .stack (.mul r) p ⟨h.inside p hp.1,hp.2⟩
    outPool := by rw [dst,pool];exact c.immutable .pos .pool
    outCode := fun r => by rw [dst,h.extent_eq];exact c.separate .pos (.mul r)
    disjoint := by rw [dst,src];exact c.immutable .pos .point
    readSource := by rw [src];exact h.read .point
    readStack := by rw [h.stack];exact read_slice (h.read_dest .stack) 0 3312 (by decide) fit
    readPool := by rw [pool];exact h.read .pool
    writeStack := by rw [h.stack];exact write_slice (h.write .stack) 0 3312 (by decide) fit
    writeOutput := by rw [dst];exact h.write .pos
    stackAligned := by rw [h.sp];exact frame_aligned c
    returnAligned := by rw [h.link];exact link_even c 44 (by decide)
    sourceAligned := by rw [src];exact c.sourceAligned
    outputAligned := by rw [dst];exact c.posAligned
    canonical := by rw [src];exact h.input.canonical
    padding := by
      have pc : s.pc = (mulAnchor c.cpu).pc := h.pc
      constructor <;> rw [pc]
      · exact h.padding.mul.main
      · exact h.padding.mul.addition
      · exact h.padding.mul.doubling
    readOutput := by rw [dst];exact h.read_dest .pos
    scalarValid := by rw [key];exact c.sourceValid .scalar
    stackScalar := by rw [key];exact safe .scalar
    outScalar := by rw [dst,key];exact c.immutable .pos .scalar
    scalarAligned := by unfold BlsG2Mul.Standard.RISCV64.scalarPtr;rw [h.key];exact c.parameterAligned
    readScalar := by rw [key];exact h.read .scalar
    infinityValid := by rw [infinity];exact c.sourceValid .infinity
    readInfinity := by rw [infinity];exact h.read .infinity
    stackInfinity := by rw [infinity];exact safe .infinity
    outInfinity := by rw [dst,infinity];exact c.immutable .pos .infinity
    infinityAligned := by rw [infinity];exact c.infinityAligned
    literal := by rw [infinity];exact h.literal
    oneValid := by rw [one];exact c.sourceValid .one
    readOne := by rw [one];exact h.read .one
    stackOne := by rw [one];exact safe .one
    outOne := by rw [dst,one];exact c.immutable .pos .one
    oneMatches := by rw [one];exact h.one
    modulusMatches := by rw [pool];exact h.pool.words
    inverseMatches := by rw [pool];exact h.pool.inverse }

#print axioms mul_resources
end Crypto.BlsG2MulNegX.RISCV64
