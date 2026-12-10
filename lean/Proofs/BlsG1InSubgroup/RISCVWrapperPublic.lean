import Proofs.BlsG1InSubgroup.RISCVWrapperLoops

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU reg_put reg_advance pc_put pc_advance memory_advance)
open Crypto.AES128CTR.RISCV64 (Op observations)
open Crypto.Poly1305.RISCV64 (scalar execute)
open Crypto.BlsG1Double.RISCV64 (loop testCycle scan_loop)
open Crypto.RISCV64 (Addr)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

private theorem test_cycle_public {s t : CPU} (pc : s.pc = t.pc)
    (pointer : s.reg 29#5 = t.reg 29#5) :
    observations (testCycle.map .core) s = observations (testCycle.map .core) t := by
  simp [testCycle, Crypto.BlsG1Double.RISCV64.scalar, scalar, observations, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    reg_put,reg_advance,pc_put,pc_advance,pc,pointer]

private theorem compare_cycle_public {s t : CPU} (pc : s.pc = t.pc)
    (left : s.reg 29#5 = t.reg 29#5) (right : s.reg 30#5 = t.reg 30#5) :
    observations (compareCycle.map .core) s = observations (compareCycle.map .core) t := by
  simp [compareCycle,scalar,observations,Op.accesses,Op.step,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    reg_put,reg_advance,pc_put,pc_advance,memory_advance,pc,left,right]

theorem compare_loop_public {s t : CPU} (pc : s.pc = t.pc)
    (left : s.reg 29#5 = t.reg 29#5) (right : s.reg 30#5 = t.reg 30#5)
    (countS : s.reg 7#5 = 6#64) (countT : t.reg 7#5 = 6#64) (n : Nat) (fits : n ≤ 6) :
    loopObservations compareCycle s n = loopObservations compareCycle t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := compare_loop s countS n (by omega)
    have b := compare_loop t countT n (by omega)
    have same := compare_cycle_public (s := loop compareCycle n s) (t := loop compareCycle n t)
      (by rw [a.pc,b.pc,pc]) (by rw [a.first,b.first,left]) (by rw [a.second,b.second,right])
    exact congrArg₂ List.append (ih (by omega)) same

theorem test_loop_public {s t : CPU} (pc : s.pc = t.pc) (pointer : s.reg 29#5 = t.reg 29#5)
    (countS : s.reg 7#5 = 6#64) (countT : t.reg 7#5 = 6#64) (n : Nat) (fits : n ≤ 6) :
    loopObservations testCycle s n = loopObservations testCycle t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨a,apc⟩ := scan_loop s countS n (by omega)
    obtain ⟨b,bpc⟩ := scan_loop t countT n (by omega)
    have same := test_cycle_public (s := loop testCycle n s) (t := loop testCycle n t)
      (by rw [apc,bpc,pc]) (by rw [a.cursor,b.cursor,pointer])
    exact congrArg₂ List.append (ih (by omega)) same

theorem probe_public (probe : Probe) {s t : CPU} (pc : s.pc = t.pc)
    (source : probe.address s = probe.address t) :
    observations (probe.args.map .core) s ++ loopObservations testCycle (execute probe.args s) 6 =
      observations (probe.args.map .core) t ++ loopObservations testCycle (execute probe.args t) 6 := by
  have first : observations (probe.args.map .core) s = observations (probe.args.map .core) t := by
    cases probe <;>
      simp [Probe.args, scalar, observations, Op.accesses, Op.step, Crypto.Poly1305.RISCV64.Op.accesses,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.HMACSHA256.RISCV64.Op.accesses, pc]
  have a := probe.setup s
  have b := probe.setup t
  exact congrArg₂ List.append first
    (test_loop_public (a.pc.trans (congrArg (fun p : Addr => p + 8#64) pc |>.trans b.pc.symm))
      (a.cursor.trans (source.trans b.cursor.symm)) a.count b.count 6 (by decide))

#print axioms probe_public
#print axioms compare_loop_public
#print axioms test_loop_public

end Crypto.BlsG1InSubgroup.RISCV64
