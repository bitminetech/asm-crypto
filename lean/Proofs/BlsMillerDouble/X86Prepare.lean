import Proofs.BlsMillerDouble.X86Arguments
import Proofs.BlsMillerDouble.X86Geometry

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 2400000
namespace Crypto.BlsMillerDouble.X86_64

open Crypto.BlsMiller (Stage Layout Operands Ports)
open X86
open Crypto.X86_64 (byteView)

/-- Compute the call and return PCs from the checked fragment, while
    discharging the slot bounds and destination separation at this site. -/
theorem prepare_call (adx : Bool) (base : Val) (cpu : Cpu) (s : Stage) (off site : Nat)
    {l : Layout} (kind : l.addition = false) (v : l.Valid)
    (ok : (schedule adx).grant off s site = true)
    (ptrs : Pointers l cpu) (pc : cpu.rip = base + BitVec.ofNat 64 off)
    (live : cpu.ms = none)
    (receiver : X86.canonical (calleeAddress adx base s) = true)
    (operands : Operands l s (byteView cpu.mem)) :
    let t := entered adx base s site (prepared s cpu)
    Ports l s ∧ Prepared l s cpu (prepared s cpu) ∧
      (prepared s cpu).rip = base + BitVec.ofNat 64 site ∧
      step (call adx s site) (prepared s cpu) = t ∧
      t.rip = calleeAddress adx base s ∧ t.regs.get .rsp = l.work - 8#64 ∧
      t.mem = cpu.mem.writeSize .q (l.work - 8#64) (resume base site) := by
  simp only [schedule, Bool.and_eq_true, beq_iff_eq] at ok
  have pair := ok.1.1.1
  have address : off + argumentBytes s = site := pair.2
  have ports := s.ports (l := l) (by rw [kind]; exact pair.1) v operands
  have args := argument_effect s cpu live ptrs
  have here : (prepared s cpu).rip = base + BitVec.ofNat 64 site := by
    rw [args.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add, address]
  refine ⟨ports, args, here, call_effect adx base s site _ here args.live receiver, rfl, ?_, ?_⟩
  · exact congrArg (fun a : Val => a - 8#64) args.pointers.sp
  · simp only [entered, args.pointers.sp, args.memory]

#print axioms prepare_call

end Crypto.BlsMillerDouble.X86_64
