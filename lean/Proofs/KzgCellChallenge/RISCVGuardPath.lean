import Proofs.KzgCellChallenge.RISCVGuardSail
import Proofs.Poly1305.RISCV64BlocksGrants
import Proofs.KzgChallenge.RISCVScheduleSegment

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

namespace Crypto.Kzg.CellChallenge.RISCV64.Qualified
open Crypto.Kzg.CellChallenge.Profiles
open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.Poly1305.RISCV64 (Op execute Replay loaded CodeGrants dataEvents checkFragment
  data_grants_of_events fragment_replay observations)

abbrev prefixBytes := guardChunks linux_riscv64_runner

theorem prefix_identity (image : Image) : guardChunks (delivery image) = prefixBytes := by
  cases image <;> decide +kernel

theorem prefix_sites : checkFragment prefixBytes 0 checkOps = true ∧
    checkFragment prefixBytes 50 shortOps = true := by decide +kernel

structure Loads (s : CPU) : Prop where
  commitments : (Access.read (s.reg 10#5) .double).permitted s.mem = true
  entries : (Access.read (s.reg 10#5 + 16#64) .double).permitted s.mem = true
  capacity : (Access.read (s.reg 11#5) .double).permitted s.mem = true

theorem prefix_data (s : CPU) : dataEvents checkOps s =
    [.read (s.reg 10#5) .double, .read (s.reg 10#5 + 16#64) .double,
     .read (s.reg 11#5) .double] := by
  simp (config := {decide := true}) [dataEvents, checkOps, scalar, liftInstruction, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.load, CPU.advance, CPU.put,
    CPU.write, CPU.reg, Vector.getElem_set]

theorem prefix_run {s : CPU} {b : Addr} (pc : s.pc = b)
    (code : loaded prefixBytes b s) (grants : CodeGrants prefixBytes b s) (reads : Loads s) :
    Replay prefixBytes b s checkOps (observations checkOps s) (execute checkOps s) := by
  have h := data_grants_of_events checkOps s (by
    rw [prefix_data]
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · exact reads.commitments
    · exact reads.entries
    · exact reads.capacity)
  obtain ⟨trace, path⟩ := fragment_replay prefix_sites.1 (by simpa using pc) code grants h
  rwa [path.observations_eq] at path

theorem reject_run {s : CPU} {b : Addr} (pc : s.pc = b)
    (code : loaded prefixBytes b s) (grants : CodeGrants prefixBytes b s) (reads : Loads s)
    (small : (s.mem.read64 (s.reg 11#5)).toNat < (required s).toNat) :
    Replay prefixBytes b s (checkOps ++ shortOps)
      (observations checkOps s ++ observations shortOps (execute checkOps s))
      (execute shortOps (execute checkOps s)) := by
  have h := guard_effect s
  have next : (execute checkOps s).pc = b + 50#64 := by
    rw [h.pc, if_neg (Nat.not_le.mpr small), pc]
  have load : loaded prefixBytes b (execute checkOps s) := by
    unfold loaded; rw [h.memory]; exact code
  have ok : CodeGrants prefixBytes b (execute checkOps s) :=
    ⟨grants.align, by rw [h.memory]; exact grants.executable⟩
  obtain ⟨trace, endPath⟩ := fragment_replay prefix_sites.2 next load ok ⟨rfl, rfl, trivial⟩
  rw [endPath.observations_eq] at endPath
  exact (prefix_run pc code grants reads).append endPath

#print axioms reject_run
end Crypto.Kzg.CellChallenge.RISCV64.Qualified
