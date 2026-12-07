import Proofs.P256PointLoad.X86Ordinary

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.Baseline (CallAccess KeepsBorrowed)
open Crypto.X86_64 (Event byteView platformState ReportedAccess savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)

set_option maxRecDepth 20000
set_option maxHeartbeats 10000000

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  live : out.ms = none
  frame : ∀ p, (borrowScope base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p
  functional : match reference (bytesAt (byteView c.cpu.mem) (inputAt c.cpu).base) with
    | none => out.regs.get .rax = 5#64
    | some expected => out.regs.get .rax = 0#64 ∧ output_bytes (byteView out.mem) (outputAt c.cpu).base = expected

theorem output_agreement {base : Val} (c : Invocation base) {s t : Mem}
    (same : KeepsBorrowed (borrowScope base c.cpu) s.read t.read) :
    output_bytes (byteView s) (outputAt c.cpu).base = output_bytes (byteView t) (outputAt c.cpu).base := by
  have point p (inside : (outputAt c.cpu).Contains p) := view_cells s t p (same p (.inr (.inl inside))).symm
  have x := read_limbs_on c.writeOutput.valid point 0 (by change 32 ≤ 96; decide)
  have y := read_limbs_on c.writeOutput.valid point 32 (by change 64 ≤ 96; decide)
  have z := read_limbs_on c.writeOutput.valid point 64 (by change 96 ≤ 96; decide)
  rw [BitVec.add_zero] at x
  simp only [output_bytes, x, y, z]

theorem realize {base : Val} (c : Invocation base) (env : c.Environment)
    {out : Cpu} {events : List Event} (run : LinkedReplay (family base) c.authority c.cpu events out)
    (result : OrdinaryReturn c out) :
    ∃ actual, LinkedSchedule (family base) c.authority env 0 c.cpu events actual ∧ Result c actual ∧
      ∀ e ∈ events, CallAccess (borrowScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨memory, executed, preserved⟩ :=
    run.scheduled env c.permissions (image_held c) 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at executed
  obtain ⟨_, ABI⟩ := result.frame
  have frame (p : Val) (shared : (borrowScope base c.cpu).shared p) : memory.read p = c.cpu.mem.read p :=
    (preserved p (.inl shared)).trans (run.keeps_unwritable p (fun write => c.separated p (c.permissions.write _ write) shared))
  refine ⟨_, executed, ⟨ABI.pc, ABI.stack, ABI.restored, run.keeps_platform, ABI.live, frame, ?_⟩,
    run.borrowed_accesses c.permissions⟩
  change match reference (bytesAt (byteView c.cpu.mem) (inputAt c.cpu).base) with
    | none => out.regs.get .rax = 5#64
    | some expected => out.regs.get .rax = 0#64 ∧ output_bytes (byteView memory) (outputAt c.cpu).base = expected
  rw [← output_agreement c preserved]
  exact result.functional

end Crypto.P256.PointLoad.X86_64
