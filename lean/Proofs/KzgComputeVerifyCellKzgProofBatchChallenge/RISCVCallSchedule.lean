import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVIndexSchedule
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (observations)
open Crypto.BlsG1Mul.Standard.RISCV64 (linkedCall)

namespace CallSite
variable {s v u : CPU} {b : Buffers} {q : Request} {base : Address}
  {fixed : Region → Prop} {c : CallSite}

def events (c : CallSite) (base _sp : Address) : Trace :=
  [[.fetch (base + BitVec.ofNat 64 c.offset) 4]]

theorem observation (pc : AtCall base c v) :
    observations [linkedCall c.delta c.offset] v = c.events base (v.reg 2#5) := by
  change [[Crypto.RISCV64.Access.fetch v.pc 4]] = _
  unfold AtCall at pc
  rw [pc]
  rfl

theorem adjust (entry : EntryData s b q fixed)
    (l : Launch s v (c.child v) c base)
    (a : Coupled (ownership b (stack s) fixed) (c.child v) u) :
    ∃ w, Coupled (ownership b (stack s) fixed) v w ∧ Launch s w u c base := by
  let w := {v with mem := u.mem}
  have bytes (p : Address) (hit : (ownership b (stack s) fixed).protected p) :
      w.mem.cells p = v.mem.cells p := by
    exact (a.cell _ hit).trans (congrArg (fun m : Arm64.Memory => m.cells p) l.memory)
  refine ⟨w,⟨rfl,fun _ => rfl,bytes⟩,l.atSite,
    entry.child_stack ((a.regs _).trans l.frame.level),a.pc.trans l.pc,(a.regs _).trans l.link,
    (a.regs _).trans l.first,(a.regs _).trans l.second,(a.regs _).trans l.third,
    (a.regs _).trans l.sp,rfl,(a.regs _).trans l.gp,(a.regs _).trans l.tp,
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
    (frame : v.reg 2#5 = s.reg 2#5 - 112#64)
    (ctx : IndexMark.Context base b (stack s) fixed v) (tick : Nat)
    : ∃ w u, Coupled (ownership b (stack s) fixed) v w ∧ Launch s w u c base ∧
      Allowed (ownership b (stack s) fixed) (c.events base (v.reg 2#5)) ∧
      ∃ last, SailWrapper ctx.env tick ctx.machine v (c.events base (v.reg 2#5)) last u ∧
        StateAgrees last u ∧ SystemRegistersAgree ctx.machine last := by
  have l := pos.launch entry frame
  have path := c.dispatch base v pos ctx.code ctx.exec
  rw [observation pos] at path
  have safe : Allowed (ownership b (stack s) fixed) (c.events base (v.reg 2#5)) := by
    intro e hit a ha
    obtain rfl := List.mem_singleton.mp hit
    obtain rfl := List.mem_singleton.mp ha
    have len : 582 ≤ byteLength riscvInstructions + 2 := by decide +kernel
    exact IndexMark.fetch (fun i hi => ctx.held i (Nat.lt_of_lt_of_le hi len)) c.offset 4
      (by cases c <;> decide +kernel)
  obtain ⟨m,u,run,state,system,agree⟩ :=
    schedule ctx.env tick ctx.code ctx.place ctx.held ctx.ram path safe ctx.board ctx.initial
  obtain ⟨w,a,d⟩ := adjust entry l (Coupled.of_agreement agree)
  exact ⟨w,u,a,d,safe,m,run,state,system⟩

#print axioms scheduled
end CallSite
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
