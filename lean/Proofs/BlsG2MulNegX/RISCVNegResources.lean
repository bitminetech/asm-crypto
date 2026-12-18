import Proofs.BlsG2MulNegX.RISCVMulResources
import Proofs.BlsG2MulNegX.RISCVSpill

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

open Crypto.BlsG2Neg.RISCV64 (AmbientInvocation frameRegion imageRegion)
open Crypto.BlsG2Mul (Holds)
open Crypto.BlsG2Double (pointRegion)

structure NegEntry (c : Invocation base) (s : CPU) extends Current c s where
  pc : s.pc = negBase c.cpu.pc
  link : s.reg 1#5 = c.cpu.pc + 52#64
  sp : s.reg 2#5 = (frame c.cpu).base
  src : BlsG2Neg.RISCV64.source s = pos c.cpu
  dst : BlsG2Neg.RISCV64.destination s = neg c.cpu
  positiveValue : Holds s.mem (pos c.cpu) (positive (inputPoint c.cpu))

def negImage : BlsG2Neg.RISCV64.Image → FullImage
  | .wrapper => .neg
  | .callee => .fp .caller
  | .coefficient => .fp .fpNeg

theorem image_eq (entry : CPU) (i : BlsG2Neg.RISCV64.Image) :
    imageRegion (negBase entry.pc) i = extent entry (negImage i) := by cases i <;> rfl

theorem NegEntry.stack (h : NegEntry c s) : frameRegion s = slice (stackRegion c.cpu) 2528 224 := by
  unfold frameRegion
  rw [h.sp]
  unfold frame stackRegion slice
  congr 1
  bv_omega

theorem NegEntry.inside (h : NegEntry c s) (p : Addr) (hit : (frameRegion s).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [h.stack] at hit
  exact slice_inside (stackRegion c.cpu) 2528 224 (c.destValid .stack)
    (by change 2528+224 ≤ 2864;decide) (by decide) p hit

theorem NegEntry.away (h : NegEntry c s) (p : Addr)
    (hit : (BlsG2Neg.RISCV64.scope (negBase c.cpu.pc) s).exclusive p) :
    (destination c.cpu .neg).Contains p ∨ (destination c.cpu .stack).Contains p := by
  rcases hit with a | b
  · rw [h.dst] at a
    exact .inl a
  exact .inr (h.inside p b)

theorem NegEntry.separate (h : NegEntry c s) (p : Addr)
    (here : (BlsG2Neg.RISCV64.scope (negBase c.cpu.pc) s).shared p) :
    ¬(BlsG2Neg.RISCV64.scope (negBase c.cpu.pc) s).exclusive p := by
  intro hit
  have branch := h.away p hit
  rcases here with ⟨i,code⟩ | pool | ⟨input,_⟩
  · rw [image_eq] at code
    exact branch.elim (fun a => c.separate .neg _ p ⟨a,code⟩) (fun b => c.separate .stack _ p ⟨b,code⟩)
  · exact branch.elim (fun a => c.immutable .neg .negModulus p ⟨a,pool⟩)
      (fun b => c.immutable .stack .negModulus p ⟨b,pool⟩)
  · rw [h.src] at input
    exact branch.elim (fun a => c.disjoint .neg .pos (by decide) p ⟨a,input⟩)
      (fun b => c.disjoint .stack .pos (by decide) p ⟨b,input⟩)

theorem frame_room (c : Invocation base) : 224 ≤ (frame c.cpu).base.toNat := by
  have valid : (c.cpu.reg 2 - 2864#64).toNat + 2864 ≤ 2^64 := c.destValid .stack
  rw [frame_eq]
  change 224 ≤ (c.cpu.reg 2 - 2864#64 + 2752#64).toNat
  rw [BitVec.toNat_add]
  change 224 ≤ ((c.cpu.reg 2 - 2864#64).toNat + 2752) % 2^64
  omega

def neg_resources (c : Invocation base) (h : NegEntry c s) : AmbientInvocation (negBase c.cpu.pc) where
  cpu := s
  pc := h.pc
  nativeImage := by
    intro i
    cases i
    · exact h.placed.loaded.bytes .neg
    · exact h.placed.loaded.bytes (.fp .caller)
    · exact h.placed.loaded.bytes (.fp .fpNeg)
  baseAligned := c.negBaseAligned
  stackAligned := by rw [h.sp];exact frame_aligned c
  stackRoom := by rw [h.sp];exact frame_room c
  inputAligned := by rw [h.src];exact c.posAligned
  outputAligned := by rw [h.dst];exact c.negAligned
  returnAligned := by rw [h.link];exact link_even c 52 (by decide)
  inputExtent := by rw [h.src];exact c.destValid .pos
  outputExtent := by rw [h.dst];exact c.destValid .neg
  frameExtent := by
    rw [h.stack]
    exact slice_valid (stackRegion c.cpu) 2528 224 (c.destValid .stack)
      (by change 2528+224 ≤ 2864;decide) (by decide)
  imageExtent := fun i => by rw [image_eq];exact c.codeValid _
  poolExtent := c.sourceValid .negModulus
  point := by rw [h.src];exact neg_input h.positiveValue
  pool := h.neg_modulus
  pointsDisjoint := by rw [h.src,h.dst];exact c.disjoint .pos .neg (by decide)
  frameSource := by
    rw [h.src]
    exact fun p hp => c.disjoint .stack .pos (by decide) p ⟨h.inside p hp.1,hp.2⟩
  frameDestination := by
    rw [h.dst]
    exact fun p hp => c.disjoint .stack .neg (by decide) p ⟨h.inside p hp.1,hp.2⟩
  separation := h.separate
  nativeExecutable := by
    intro i
    cases i
    · exact h.placed.exec .neg
    · exact h.placed.exec (.fp .caller)
    · exact h.placed.exec (.fp .fpNeg)
  readable := by
    rintro p (src|st|pool)
    · rw [h.src] at src;exact h.byteRead p (c.readDest .pos p src)
    · exact h.byteRead p (c.readDest .stack p (h.inside p st))
    · exact h.byteRead p (c.reads .negModulus p pool)
  writable := fun p hit => h.byteWrite p ((h.away p hit).elim (c.writes .neg p) (c.writes .stack p))

#print axioms neg_resources
end Crypto.BlsG2MulNegX.RISCV64
