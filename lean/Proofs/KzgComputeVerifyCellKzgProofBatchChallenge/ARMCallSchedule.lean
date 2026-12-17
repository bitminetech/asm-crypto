import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexSchedule
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

namespace CallSite
variable {s v u : State} {b : Buffers} {q : Request} {base : Address}
  {fixed : Region → Prop} {c : CallSite}

def events (c : CallSite) (base sp : Address) : Trace :=
  [⟨base + BitVec.ofNat 64 c.offset,c.target base,sp,sp,[]⟩]

theorem observation (pc : AtCall base c v) :
    [instructionObservation (callAt c.offset c.delta) v] = c.events base v.sp := by
  change [InstructionObservation.mk v.pc (v.pc + BitVec.ofInt 64 (c.delta - c.offset))
    v.sp v.sp []] = _
  unfold AtCall at pc
  have shift : base + BitVec.ofNat 64 c.offset + BitVec.ofInt 64 (c.delta - c.offset) =
      c.target base := by unfold target;bv_omega
  rw [pc,shift]
  rfl

theorem adjust (entry : EntryData s b q fixed)
    (l : Launch s v (c.child base v) c base)
    (a : Coupled (ownership b (stack s) fixed) (c.child base v) u) :
    ∃ w, Coupled (ownership b (stack s) fixed) v w ∧ Launch s w u c base := by
  let w := {v with mem := u.mem}
  have bytes (p : Address) (hit : (ownership b (stack s) fixed).protected p) :
      w.mem.cells p = v.mem.cells p := by
    exact (a.cell _ hit).trans (congrArg (fun m : Arm64.Memory => m.cells p) l.memory)
  refine ⟨w,⟨rfl,rfl,rfl,fun _ => rfl,⟨rfl,rfl,rfl,rfl⟩,bytes⟩,l.atSite,
    entry.child_stack (a.stack.trans l.frame.level),a.pc.trans l.pc,(a.regs _).trans l.link,
    (a.regs _).trans l.first,(a.regs _).trans l.second,(a.regs _).trans l.third,
    a.stack.trans l.sp,rfl,a.status.trans l.status,⟨(l.fixed.trans a.fixed).x18,
      (l.fixed.trans a.fixed).vectors,(l.fixed.trans a.fixed).fpsr,(l.fixed.trans a.fixed).tls⟩,
    (a.regs _).trans l.saved0,
    (a.regs _).trans l.saved1,
    (a.regs _).trans l.saved2,
    (a.regs _).trans l.saved3,
    (a.regs _).trans l.saved4,
    (a.regs _).trans l.saved5,
    (a.regs _).trans l.saved6,
    (a.regs _).trans l.saved7,
    (a.regs _).trans l.saved8,
    (a.regs _).trans l.saved9⟩

theorem scheduled (pos : AtCall base c v) (entry : EntryData s b q fixed)
    (frame : v.sp = s.sp - 96#64)
    (ctx : IndexMark.Context base b (stack s) fixed v) (tick : Nat)
    : ∃ w u, Coupled (ownership b (stack s) fixed) v w ∧ Launch s w u c base ∧
      Allowed (ownership b (stack s) fixed) (c.events base (v.sp)) ∧
      LinkedSchedule (imageAt base) ctx.env tick v (c.events base v.sp) u := by
  have l := pos.launch entry frame
  have path := c.dispatch base v pos ctx.code ctx.live
  rw [observation pos] at path
  have safe : Allowed (ownership b (stack s) fixed) (c.events base v.sp) := by
    intro e hit
    obtain rfl := List.mem_singleton.mp hit
    exact IndexMark.straight ctx.held c.offset (by cases c <;> decide +kernel) _ _
  obtain ⟨u,run,proj,kept⟩ := schedule ctx.env tick path safe
  obtain ⟨w,a,d⟩ := adjust entry l (Coupled.of_projection proj kept)
  exact ⟨w,u,a,d,safe,run⟩

#print axioms scheduled
end CallSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
