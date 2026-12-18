import Proofs.BlsMiller.X86Call
import Proofs.BlsFp2NegStandard.X86Equal
import Proofs.BlsG2Double.Representation

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 1600000

namespace Crypto.BlsMiller.X86_64.neg

open X86 Crypto.Baseline
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
open Crypto.X86_64 (byteView byteView_read Event)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2NegStandard.X86_64 (Boundary destination left scratch outerLink modulusTable
  readCoefficients mem_layout fullRun highReturn upper_effect outside_scratch_and_output
  final_words serial Routes Placed calleeAddr resume)
namespace N
export Crypto.BlsFp2NegStandard.X86_64 (Image Image.address Path Grants run Trace)
end N
variable {s start : Cpu} {a : Authority}

private theorem shift {u v curr out : Cpu} {es : List Event}
    (pc : u.rip = v.rip) (path : N.Path u a curr es out) : N.Path v a curr es out := by
  induction path with
  | nil => exact .nil _
  | segment i h _ ih =>
    have eq : i.address u = i.address v := by cases i <;> simp only [BlsFp2NegStandard.X86_64.Image.address,pc]
    rw [eq] at h
    exact .segment i h ih
  | call high live fetched atPC target rights _ ih =>
    rw [pc] at fetched atPC target ih
    exact .call high live fetched atPC target rights ih

private theorem coeff (s : Cpu) (p : Val) :
    readCoefficients s p = readFp2 (byteView s.mem) p := by
  simp only [readCoefficients,mem_layout,readFp2]

variable [FeatureProfile] {k : Bool} {l : Layout} {own : Nat} {lhs rhs dest : Slot}

theorem placed (c : Call k start a l own s ⟨.neg,lhs,rhs,dest⟩) : Placed s s a := by
  have eq (i : N.Image) : i.address s = (Image.neg (k:=k) i).addr start := by
    have pc : s.rip = (anchor k start .neg).rip := c.pc
    cases i <;> simp only [BlsFp2NegStandard.X86_64.Image.address,Image.addr,pc]
  constructor
  · intro i
    rw [eq]
    exact c.ctx.code (.neg i)
  · intro i
    rw [eq]
    have rights := c.ctx.codeRights (.neg i)
    exact ⟨rights.code,rights.separate⟩

theorem boundary (c : Call k start a l own s ⟨.neg,lhs,rhs,dest⟩) : Boundary s := by
  have b := c.ctx.bounds
  have code := (placed c).code
  have d : destination s = l.slot dest := by
    unfold destination
    rw [show s.regs.get .rsi = (l.slot dest).base from c.output]
    rfl
  have x : left s = l.slot lhs := by
    unfold left
    rw [show s.regs.get .rdi = (l.slot lhs).base from c.first]
    rfl
  have f : scratch s = below l 64 8 := c.frame 64
  have q : outerLink s = below l 8 0 := c.link_region
  have table : modulusTable s = negPool k start := neg_table c.pc
  have room := c.fits (by decide : 64 ≤ 312)
  have target := ((code .coefficient).code 0 (by decide +kernel)).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at target
  exact {
    live := c.live
    target := target
    lowerReturn := ((code .wrapper).code 32 (by decide +kernel)).1
    upperReturn := ((code .wrapper).code 45 (by decide +kernel)).1
    returnCanonical := c.link
    dstValid := by rw [d]; exact Layout.slot_valid b.space.valid c.ports.output
    leftValid := by rw [x]; exact Layout.slot_valid b.space.valid c.ports.left
    poolValid := by rw [table]; exact b.negValid
    scratchValid := by rw [f]; exact b.space.below_valid room (by decide)
    returnValid := by rw [q]; exact b.space.below_valid c.link_fits (by decide)
    scratchLeft := by rw [f,x]; exact b.space.below_slot room (by decide) c.ports.left
    scratchResult := by rw [f,d]; exact b.space.below_slot room (by decide) c.ports.output
    scratchPool := by rw [f,table]; exact b.space.below_fixed room (by decide) b.negFixed
    scratchReturn := by rw [f,q]; exact b.space.below_link room (by decide)
    resultPool := by rw [d,table]; exact c.fixed b.negFixed
    resultReturn := by rw [d,q]; exact c.output_link
    leftDisjoint := by rw [d,x]; exact c.ports.leftSep
    leftBound := by rw [coeff,x]; exact c.operands.left
    pool := by rw [mem_layout,table]; exact c.ctx.neg
  }

theorem grants (c : Call k start a l own s ⟨.neg,lhs,rhs,dest⟩) : N.Grants s a := by
  have d : destination s = l.slot dest := by
    unfold destination
    rw [show s.regs.get .rsi = (l.slot dest).base from c.output]
    rfl
  have x : left s = l.slot lhs := by
    unfold left
    rw [show s.regs.get .rdi = (l.slot lhs).base from c.first]
    rfl
  have f : scratch s = below l 64 8 := c.frame 64
  have q : outerLink s = below l 8 0 := c.link_region
  have table : modulusTable s = negPool k start := neg_table c.pc
  have rights := c.stack_rights (by decide : 64 ≤ 312) (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [x]; exact c.ctx.memory.read_slot c.ports.left c.leftRead
  · rw [table]; exact c.ctx.readNeg
  · rw [f]; exact rights.1
  · rw [f]; exact rights.2
  · rw [d]; exact c.ctx.memory.write_slot c.ports.output c.ports.writable
  · rw [q]; exact c.read_link

attribute [local irreducible] fullRun

theorem execution (c : Call k start a l own s ⟨.neg,lhs,rhs,dest⟩) :
    ∃ t, Routes s a t ∧ Returns k start a l s ⟨.neg,lhs,rhs,dest⟩ t.events (fullRun s) := by
  have b := boundary c
  obtain ⟨t,routes,path⟩ := N.run b (placed c) (grants c)
  have fin := serial s b
  have pc : s.rip = (anchor k start .neg).rip := c.pc
  refine ⟨t,routes,?_,⟨c.ports.output,c.ports.writable,?_,?_⟩,fin.pc,fin.live,fin.stack,fin.saved⟩
  · rw [← List.append_nil t.events]
    exact Path.neg (shift pc path) (.nil _)
  · have value := (congrArg BlsFp2Add.Coefficients.values (final_words s b)).trans
      (BlsFp2NegStandard.coefficients_reference _ b.leftBound)
    change _ = BlsFp2Neg.reference (readCoefficients s (left s).base).bytes at value
    rw [coeff,coeff,← neg_reference,BlsG2Double.bytes_value] at value
    change (readFp2 _ (s.regs.get .rsi)).values = negate (readFp2 _ (s.regs.get .rdi)).values at value
    rw [show s.regs.get .rsi = (l.slot dest).base from c.output,
      show s.regs.get .rdi = (l.slot lhs).base from c.first] at value
    exact value
  · intro p awayStack awayDst
    have frame : (fullRun s).mem.read p = (highReturn s).mem.read p := by
      have memory := fin.memory.trans (upper_effect s b).memory.symm
      simpa only [byteView_read] using congrArg (fun m : Arm64.Memory => m.read8 p) memory
    have dst : ¬(destination s).Contains p := by
      unfold destination
      rw [show s.regs.get .rsi = (l.slot dest).base from c.output]
      exact awayDst
    have no : ¬(scratch s).Contains p := by
      rw [show scratch s = below l 64 8 from c.frame 64]
      exact fun h => awayStack (c.ctx.bounds.space.below_spill (c.fits (by decide : 64 ≤ 312)) (by decide) p h)
    exact congrArg (fun v => some (none,v)) (frame.trans (outside_scratch_and_output s b p
      (caller_outside_delta _ b.dstValid p dst) (caller_outside_delta _ b.scratchValid p no)))

#print axioms placed
#print axioms boundary
#print axioms grants
#print axioms execution

end Crypto.BlsMiller.X86_64.neg
