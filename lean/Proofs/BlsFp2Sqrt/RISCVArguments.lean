import Proofs.BlsFp2Sqrt.RISCVStart

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_zero reg_put reg_advance pc_put pc_advance memory_put memory_advance)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay checkFragment fragment_replay)
open Crypto.Poly1305.RISCV64 (scalar)

abbrev Site := Fin 12

def site (i : Site) : CallSite := sites[i.val]'(by change i.val < 12; exact i.isLt)

def Pointer.address (s : CPU) : Pointer → Addr
  | .input k => s.reg 18 + BitVec.ofNat 64 (48 * k.val)
  | .work k => s.reg 2 + BitVec.ofNat 64 (48 * k.val)
  | .sqrtExponent => s.reg 21

def target (i : Site) (base : Addr) : Addr := base + BitVec.ofInt 64 (site i).routine.delta
def resume (i : Site) (base : Addr) : Addr := base + BitVec.ofNat 64 ((site i).offset + 4)

def third (i : Site) (base : Addr) (s : CPU) : Addr :=
  if (site i).half then (halfArea base).base
  else ((site i).thirdArg.map (Pointer.address s)).getD (s.reg 12)

def arguments (i : Site) (s : CPU) : CPU := runDecoded (site i).prepare s

structure Prepared (i : Site) (base : Addr) (s out : CPU) : Prop where
  arg0 : out.reg 10 = (site i).firstArg.address s
  arg1 : out.reg 11 = (site i).secondArg.address s
  arg2 : out.reg 12 = third i base s
  remains : ∀ r, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → out.reg r = s.reg r
  pc : out.pc = base + BitVec.ofNat 64 (site i).offset
  memory : out.mem = s.mem

private theorem step_move (s : CPU) (a b : Reg) :
    (move a b).step s = (s.advance 2).put a (s.reg b) := by
  change (s.advance 2).put a (s.reg 0 + s.reg b) = _
  rw [reg_zero]
  exact congrArg ((s.advance 2).put a) (BitVec.zero_add (s.reg b))

private theorem step_immediate (s : CPU) (a b : Reg) (k : Addr) (n : Nat) :
    (Op.core (scalar (.addi a b k) n)).step s = (s.advance n).put a (s.reg b + k) := rfl

private theorem step_upper (s : CPU) (a : Reg) (k : Addr) :
    (Op.core (scalar (.auipc a k) 4)).step s = (s.advance 4).put a (s.pc + k) := rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3000000 in
theorem prepare_effect (i : Site) (s : CPU) (base : Addr)
    (pc : s.pc = base + BitVec.ofNat 64 (site i).start) :
    Prepared i base s (arguments i s) := by
  fin_cases i <;> constructor
  all_goals
    first | intro r h10 h11 h12; skip | skip
    simp (config := {decide := true}) [arguments, site, sites, CallSite.start, CallSite.prepare,
      Pointer.arg, Pointer.address, third, runDecoded, step_move, step_immediate, step_upper,
      reg_put, reg_advance, pc_put, pc_advance, memory_put, memory_advance, pc, BitVec.add_assoc,
      halfArea, *]
  all_goals first | rfl | by_cases h : r = 0#5 <;> simp [h, *]
  all_goals exact (reg_zero s).symm

theorem call_effect (i : Site) (s : CPU) (base : Addr)
    (pc : s.pc = base + BitVec.ofNat 64 (site i).offset) :
    (site i).call.step s = { s.put 1 (resume i base) with pc := target i base } := by
  change { s.put 1 (s.pc + 4#64) with
    pc := s.pc + BitVec.ofInt 64 ((site i).routine.delta - (site i).offset) } = _
  rw [pc, target, resume, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_assoc]
  fin_cases i <;> rfl

set_option maxRecDepth 18000 in
theorem checked_call (i : Site) :
    checkFragment riscvInstructions (site i).start ((site i).prepare ++ [(site i).call]) = true := by
  fin_cases i <;> decide +kernel

theorem call_grants (i : Site) (s : CPU) :
    DataGrants ((site i).prepare ++ [(site i).call]) s := by
  fin_cases i <;> first | exact ⟨rfl, rfl, rfl, rfl, trivial⟩ | exact ⟨rfl, rfl, rfl, trivial⟩ |
    exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩

theorem call_run {base : Addr} (c : Invocation base) {s : CPU} (mapping : Mapped base s) (i : Site)
    (pc : s.pc = base + BitVec.ofNat 64 (site i).start) :
    Replay riscvInstructions base s (observations ((site i).prepare ++ [(site i).call]) s)
      ((site i).call.step (arguments i s)) := by
  have run := fragment_replay (checked_call i) pc (mapping.encoded .wrapper)
    (mapping.grants c .wrapper) (call_grants i s)
  change Replay riscvInstructions base s _ (runDecoded ((site i).prepare ++ [(site i).call]) s) at run
  rw [Crypto.AES128CTR.RISCV64.run_append] at run
  exact run

end Crypto.BlsFp2Sqrt.RISCV64
