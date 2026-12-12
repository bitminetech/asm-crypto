import Proofs.BlsG1InSubgroup.RISCVCompareX

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.RISCV64 (Addr CPU Access)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants)
open Crypto.AES128CTR.RISCV64 (DataGrants observations run_core)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded checkFragment fragment_replay)
open Crypto.BlsG1Double.RISCV64 (loop)

private theorem append_replay {chunks : List (Array UInt8)} {base : Addr} {s t u : CPU} {a b : List (List Access)}
    (left : Replay chunks base s a t) (right : Replay chunks base t b u) :
    Replay chunks base s (a ++ b) u := by
  induction left with
  | nil => exact right
  | step fetched grants _ ih => exact .step fetched grants (ih right)

def loopObservations (ops : List Op) (s : CPU) : Nat → List (List Access)
  | 0 => []
  | n + 1 => loopObservations ops s n ++ observations (ops.map .core) (loop ops n s)

theorem loop_replay {chunks : List (Array UInt8)} {base : Addr} {s : CPU} {offset : Nat} {ops : List Op}
    (checked : checkFragment chunks offset (ops.map .core) = true)
    (loaded : Loaded chunks base s.mem) (code : CodeGrants chunks base s)
    (position : ∀ n < 6, (loop ops n s).pc = base + BitVec.ofNat 64 offset)
    (memory : ∀ n < 6, (loop ops n s).mem = s.mem)
    (data : ∀ n < 6, DataGrants (ops.map .core) (loop ops n s))
    (n : Nat) (count : n ≤ 6) :
    Replay chunks base s (loopObservations ops s n) (loop ops n s) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    have h : n < 6 := by omega
    have next := fragment_replay checked (position n h)
      (show Loaded chunks base (loop ops n s).mem by rwa [memory n h])
      (show CodeGrants chunks base (loop ops n s) from
        ⟨code.1, by simpa only [memory n h] using code.2⟩) (data n h)
    have result : Crypto.P256.ModAdd.RISCV64.execute (ops.map .core) (loop ops n s) =
        loop ops (n+1) s := run_core _ _
    rw [result] at next
    exact append_replay (ih (by omega)) next

theorem Probe.replay_at {chunks : List (Array UInt8)} {base : Addr} {s : CPU} (p : Probe)
    (start : Nat)
    (first : checkFragment chunks start (p.args.map .core) = true)
    (body : checkFragment chunks (start + 8) (Crypto.BlsG1Double.RISCV64.testCycle.map .core) = true)
    (pc : s.pc = base + BitVec.ofNat 64 start)
    (image : Loaded chunks base s.mem) (code : CodeGrants chunks base s)
    (setupData : DataGrants (p.args.map .core) s)
    (scanData : ∀ n < 6,
      DataGrants (Crypto.BlsG1Double.RISCV64.testCycle.map .core)
        (loop Crypto.BlsG1Double.RISCV64.testCycle n (execute p.args s))) :
    Replay chunks base s
      (observations (p.args.map .core) s ++
        loopObservations Crypto.BlsG1Double.RISCV64.testCycle (execute p.args s) 6) (p.scanned s) := by
  have before := fragment_replay first pc image code setupData
  have run : Crypto.P256.ModAdd.RISCV64.execute (p.args.map .core) s = execute p.args s := run_core _ _
  rw [run] at before
  let ready := execute p.args s
  have readyFacts := p.setup s
  have readyPC : ready.pc = base + BitVec.ofNat 64 (start + 8) := by
    rw [show ready.pc = _ from readyFacts.pc, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have readyImage : Loaded chunks base ready.mem := by
    rwa [show ready.mem = _ from readyFacts.memory]
  have readyCode : CodeGrants chunks base ready := by
    exact ⟨code.1, by simpa only [show ready.mem = _ from readyFacts.memory] using code.2⟩
  have prior n (hn : n < 6) := Crypto.BlsG1Double.RISCV64.scan_loop ready readyFacts.count n (by omega)
  have scanning := loop_replay body readyImage readyCode (fun n hn =>
    (prior n hn).2.trans ((if_neg (show n ≠ 6 by omega)).trans readyPC))
    (fun n hn => (prior n hn).1.memory) scanData 6 (by decide)
  exact append_replay before scanning

theorem Probe.replay {base : Addr} {s : CPU} (p : Probe)
    (pc : s.pc = base + BitVec.ofNat 64 p.start)
    (image : Loaded riscvInstructions base s.mem) (code : CodeGrants riscvInstructions base s)
    (setupData : DataGrants (p.args.map .core) s)
    (scanData : ∀ n < 6,
      DataGrants (Crypto.BlsG1Double.RISCV64.testCycle.map .core)
        (loop Crypto.BlsG1Double.RISCV64.testCycle n (execute p.args s))) :
    Replay riscvInstructions base s
      (observations (p.args.map .core) s ++
        loopObservations Crypto.BlsG1Double.RISCV64.testCycle (execute p.args s) 6) (p.scanned s) :=
  p.replay_at p.start p.checked.1 p.checked.2 pc image code setupData scanData

theorem compare_replay {base : Addr} {s : CPU}
    (pc : s.pc = base + 192#64) (counter : s.reg 7#5 = 6#64)
    (image : Loaded riscvInstructions base s.mem) (code : CodeGrants riscvInstructions base s)
    (data : ∀ n < 6, DataGrants (compareCycle.map .core) (loop compareCycle n s)) :
    Replay riscvInstructions base s (loopObservations compareCycle s 6) (loop compareCycle 6 s) := by
  exact loop_replay compare_checked.2 image code
    (fun n hn => (compare_loop s counter n (by omega)).pc.trans ((if_neg (show n ≠ 6 by omega)).trans pc))
    (fun n hn => (compare_loop s counter n (by omega)).mem) data 6 (by decide)

#print axioms Probe.replay
#print axioms compare_replay
#print axioms loop_replay

end Crypto.BlsG1InSubgroup.RISCV64
