import Proofs.KzgTrustedSetupOfBytes.RISCVMoves
import Proofs.KzgTrustedSetupOfBytes.Series

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.BlsXmd.RISCV64 (ld li)
def setupPC : Series → Nat
  | .lagrange => 70
  | .monomial => 136
  | .second => 186

def loopPC : Series → Nat
  | .lagrange => 78
  | .monomial => 152
  | .second => 202

def callPC : Series → Nat
  | .lagrange => 122
  | .monomial => 172
  | .second => 222

def returnPC : Series → Nat
  | .lagrange => 126
  | .monomial => 176
  | .second => 226

def bumpPC : Series → Nat
  | .lagrange => 128
  | .monomial => 178
  | .second => 228

def nextPC : Series → Nat
  | .lagrange => 136
  | .monomial => 186
  | .second => 238

def sourceReg : Series → Crypto.RISCV64.Reg
  | .lagrange => 9
  | .monomial => 18
  | .second => 19


def setupOps (c : Series) : List Op :=
  [ld 21 (sourceReg c) 8,ins (.add 21 21 (sourceReg c)) 2] ++
  (match c with
   | .lagrange => []
   | _ => [lift (.lui 5 (BitVec.ofNat 64 c.bias)),ins (.add 23 20 5)]) ++ [li 22 0]

theorem setup_checked (c : Series) :
    checkFragment (setupPC c) ((setupOps c).map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  cases c <;> decide +kernel

def header (c : Series) (s : CPU) := s.reg (sourceReg c)

def setup (c : Series) (s : CPU) :=
  let d := s.mem.read64 (header c s + 8#64)
  let u := (s.put 21 d).put 21 (d + header c s)
  let t := match c with
    | .lagrange => u
    | _ => (u.put 5 (BitVec.ofNat 64 c.bias)).put 23 (s.reg 20 + BitVec.ofNat 64 c.bias)
  {t.put 22 0 with pc := s.pc + BitVec.ofNat 64 (loopPC c - setupPC c)}

theorem setup_effect (c : Series) (s : CPU) : execute (setupOps c) s = setup c s := by
  cases c <;> simp (config := {decide := true}) [execute,setupOps,setup,header,sourceReg,loopPC,
    setupPC,Series.bias,ld,ins,li,lift,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,Crypto.RISCV64.Width.load]
  all_goals simp [CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc]

def setupLog (c : Series) (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (header c s+8) .double],[.fetch (s.pc+4) 2]] ++
    match c with
    | .lagrange => [[.fetch (s.pc+6) 2]]
    | _ => [[.fetch (s.pc+6) 4],[.fetch (s.pc+10) 4],[.fetch (s.pc+14) 2]]

theorem setup_events (c : Series) (s : CPU) :
    observations (setupOps c) s = setupLog c s := by
  cases c <;> simp (config := {decide := true}) [observations,setupOps,setupLog,header,sourceReg,ld,li,ins,lift,
    Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

theorem setup_linked {base : Addr} (c : Series) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (setupPC c)) (image : CodeLoadedAt base s)
    (code : CodeGrants riscvInstructions base s)
    (h : (Access.read (header c s+8) .double).permitted s.mem = true) :
    Replay base s (setupLog c s) (setup c s) := by
  let ops := (setupOps c).map Crypto.AES128CTR.RISCV64.Op.core
  have trace : Crypto.AES128CTR.RISCV64.observations ops s = setupLog c s := by
    rw [← setup_events]
    cases c <;> rfl
  have data : Crypto.AES128CTR.RISCV64.DataGrants ops s := by
    apply data_from_rows
    intro row here a hit
    rw [trace] at here
    cases c <;> simp only [setupLog,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at here
    · rcases here with (rfl | rfl) | rfl <;> simp at hit
      exact hit.symm ▸ h
    all_goals
      rcases here with (rfl | rfl) | (rfl | rfl | rfl) <;> simp at hit
      exact hit.symm ▸ h
  have path := fragment_replay (setup_checked c) pc image code data
  have exec : Crypto.AES128CTR.RISCV64.runDecoded ops s = setup c s := by
    change Crypto.BlsFp2Sgn0.RISCV64.execute ((setupOps c).map Crypto.AES128CTR.RISCV64.Op.core) s = _
    rw [Crypto.BlsFp2Sgn0.RISCV64.lift_execute,setup_effect]
  rw [exec,trace] at path
  exact path

#print axioms setup_checked
#print axioms setup_effect
#print axioms setup_events
#print axioms setup_linked

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper
