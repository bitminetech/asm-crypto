import Proofs.BlsSkToPk.RISCVParser

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Loaded Replay fragment_replay)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.BlsSkToPk.Image (riscvInstructions)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

def decided (s : CPU) := execute gate (parsedState s)
def destination (base : Addr) (ok : Bool) := base + if ok then 42#64 else 132#64

structure Selected (s u : CPU) : Prop where
  pc : u.pc = destination s.pc (accepted (key s))
  result : u.reg 10#5 = status (key s)
  stack : u.reg 2#5 = (layoutAt s).low
  output : u.reg 18#5 = s.reg 11#5
  memory : Parsed (key s) (layoutAt s) (launched s).mem u.mem

theorem selection {s t u : CPU} (h : Decided s t) (b : Branch t u) : Selected s u := by
  have regs (i : BitVec 5) : u.reg i = t.reg i := by simp only [CPU.reg,b.regs]
  refine ⟨?_,(regs _).trans h.result,(regs _).trans h.stack,(regs _).trans h.output,by rw [b.mem];exact h.memory⟩
  rw [b.pc,h.pc,show t.reg 10 = _ from h.result,accepted_status]
  generalize accepted (key s) = ok
  cases ok <;> simp [destination,BitVec.add_assoc]

theorem gate_segment {s t : CPU} (h : Decided s t)
    (code : Loaded (imagesAt s) t.mem) (rights : CodeGrants riscvInstructions s.pc t) :
    Replay (imagesAt s) t [[.fetch (s.pc+40#64) 2]] (execute gate t) := by
  have data : DataGrants gate t := by rw [gate_bytes]; exact ⟨rfl,trivial⟩
  have run := fragment_replay (fragments s).2.2.1 h.pc code rights data
  have trace : observations gate t = [[.fetch (s.pc+40#64) 2]] := by rw [← h.pc,gate_bytes]; rfl
  rwa [trace] at run

theorem gate_path {s : CPU} {e} (p : ParseRun s e) (code : Loaded (imagesAt s) s.mem)
    (rights : CodeGrants riscvInstructions s.pc s) :
    Replay (imagesAt s) s (e ++ [[.fetch (s.pc+40#64) 2]]) (decided s) ∧ Selected s (decided s) := by
  have keep : CodeGrants riscvInstructions s.pc (parsedState s) := by
    refine ⟨rights.align,?_⟩
    simpa only [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm p.run.keeps_permissions]
      using rights.executable
  exact ⟨p.run.append (gate_segment p.value (p.run.keeps_code code) keep),selection p.value (branch _)⟩

end Crypto.BlsSkToPk.RISCV64
