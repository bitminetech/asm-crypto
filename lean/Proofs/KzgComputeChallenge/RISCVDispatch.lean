import Proofs.KzgComputeChallenge.RISCVParser
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

namespace Crypto.Kzg.ComputeChallenge.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.RISCV64 (reg_put reg_advance pc_advance pc_put)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (runCode run_append near_call_reg)

private theorem regs_parse {base : Addr} {s u : CPU} {n : Nat}
    (stack : u.reg 2#5 = localStack s)
    (r0 : u.reg 9#5 = (buffers s n).input.base)
    (comm : u.reg 18#5 = (buffers s n).commit.base)
    (r1 : u.reg 19#5 = (buffers s n).scratch.base)
    (r2 : u.reg 20#5 = (buffers s n).output.base)
    : let v := parseReady base u
      v.reg 2#5 = localStack s ∧
      v.reg 10#5 = (buffers s n).input.base ∧
      v.reg 11#5 = countAddress base ∧
      v.reg 12#5 = (buffers s n).poly.base ∧
      v.reg 9#5 = (buffers s n).input.base ∧
      v.reg 18#5 = (buffers s n).commit.base ∧
      v.reg 20#5 = (buffers s n).output.base ∧
      v.reg 21#5 = (buffers s n).poly.base := by
  simp (config := {decide := true}) [parseReady,reg_advance,reg_put,stack,r0,comm,r1,r2,countAddress]
  all_goals try simp only [buffers,Buffers.input,Buffers.poly,Buffers.scratch,regionSlice,BitVec.add_assoc,true_and]
  all_goals rfl

private theorem preserve_parse (v : CPU) (i : Crypto.RISCV64.Reg) (d : i ≠ 1#5) :
    (parseCall.step v).reg i = v.reg i := by
  unfold parseCall
  rw [near_call_reg,reg_put,if_neg d]
  split
  · subst i
    exact (Crypto.RISCV64.reg_zero _).symm
  · rfl

theorem send_parse {base : Addr} {s u : CPU} {n : Nat}
    (pc : u.pc = base + 48#64)
    (stack : u.reg 2#5 = localStack s)
    (r0 : u.reg 9#5 = (buffers s n).input.base)
    (comm : u.reg 18#5 = (buffers s n).commit.base)
    (r1 : u.reg 19#5 = (buffers s n).scratch.base)
    (r2 : u.reg 20#5 = (buffers s n).output.base)
    : let v := runCode (prepareParse ++ [parseCall]) u
      ParseArgs base s v n ∧
      v.mem = u.mem ∧ v.reg 1#5 = base + 68#64 ∧
      v.reg 9#5 = (buffers s n).input.base ∧
      v.reg 18#5 = (buffers s n).commit.base ∧
      v.reg 20#5 = (buffers s n).output.base ∧
      v.reg 21#5 = (buffers s n).poly.base := by
  dsimp only
  rw [run_append,prepare_parse_effect base u pc]
  have site : (parseReady base u).pc = base + BitVec.ofNat 64 riscvParseCall := by
    change u.pc + 16#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have edge := parse_edge (base := base) (s := parseReady base u) site
  obtain ⟨q2,q10,q11,q12,q9,q18,q20,q21⟩ := regs_parse (base := base) (s := s) (n := n) stack r0 comm r1 r2
  simp only [runCode,List.foldl_cons,List.foldl_nil]
  exact ⟨⟨edge.1,
    (preserve_parse (parseReady base u) 2#5 (by decide)).trans q2,
    (preserve_parse (parseReady base u) 10#5 (by decide)).trans q10,
    (preserve_parse (parseReady base u) 11#5 (by decide)).trans q11,
    (preserve_parse (parseReady base u) 12#5 (by decide)).trans q12⟩,edge.2.2,edge.2.1,
    (preserve_parse (parseReady base u) 9#5 (by decide)).trans q9,
    (preserve_parse (parseReady base u) 18#5 (by decide)).trans q18,
    (preserve_parse (parseReady base u) 20#5 (by decide)).trans q20,
    (preserve_parse (parseReady base u) 21#5 (by decide)).trans q21⟩

end Crypto.Kzg.ComputeChallenge.RISCV64
