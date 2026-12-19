import Proofs.KzgTrustedSetupOfBytes.RISCVCode
import Proofs.BlsXmd.RISCVProgram
import Proofs.Poly1305.RISCV64TraceFlow

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64

open Crypto.RISCV64 (CPU Addr Access Instruction Width)
open Crypto.Poly1305.RISCV64 (Op execute observations)
open Crypto.BlsXmd.RISCV64 (li ld ins br lift)


def firstOps : List Op :=
  [ld 5 9 16, lift (.lui 6 196608), br .ne 5 6 226]

theorem first_shape : (code.drop 18).take 3 = firstOps.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def firstCount (s : CPU) := s.mem.read64 (s.reg 9+16)
def firstTest (s : CPU) :=
  let t := (s.put 5 (firstCount s)).put 6 196608
  {t with pc := s.pc + if firstCount s = 196608#64 then 12#64 else 234#64}

theorem first_effect (s : CPU) : execute firstOps s = firstTest s := by
  simp (config := {decide := true}) [execute,firstOps,firstTest,firstCount,ld,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

def firstLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 9+16) .double],[.fetch (s.pc+4) 4],[.fetch (s.pc+8) 4]]

theorem first_events (s : CPU) : observations firstOps s = firstLog s := by
  simp (config := {decide := true}) [observations,firstOps,firstLog,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

def middleOps : List Op :=
  [ld 5 18 16, br .ne 5 6 218]

theorem middle_shape : (code.drop 21).take 2 = middleOps.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def middleCount (s : CPU) := s.mem.read64 (s.reg 18+16)
def middleTest (s : CPU) :=
  let t := (s.put 5 (middleCount s))
  {t with pc := s.pc + if middleCount s = s.reg 6 then 8#64 else 222#64}

theorem middle_effect (s : CPU) : execute middleOps s = middleTest s := by
  simp (config := {decide := true}) [execute,middleOps,middleTest,middleCount,ld,br,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

def middleLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 18+16) .double],[.fetch (s.pc+4) 4]]

theorem middle_events (s : CPU) : observations middleOps s = middleLog s := by
  simp (config := {decide := true}) [observations,middleOps,middleLog,ld,br,ins,lift,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step]

def lastOps : List Op :=
  [ld 5 19 16, li 6 8192 2, Crypto.BlsXmd.RISCV64.add 6 6 (-1952), br .ne 5 6 204]

theorem last_shape : (code.drop 23).take 4 = lastOps.map Crypto.AES128CTR.RISCV64.Op.core := by
  decide +kernel

def lastCount (s : CPU) := s.mem.read64 (s.reg 19+16)
def lastTest (s : CPU) :=
  let t := (s.put 5 (lastCount s)).put 6 8192 |>.put 6 6240
  {t with pc := s.pc + if lastCount s = 6240#64 then 14#64 else 214#64}

theorem last_effect (s : CPU) : execute lastOps s = lastTest s := by
  simp (config := {decide := true}) [execute,lastOps,lastTest,lastCount,ld,br,ins,lift,li,Crypto.BlsXmd.RISCV64.add,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Width.load,BitVec.add_assoc,Crypto.RISCV64.Branch.taken]
  all_goals split <;> simp [CPU.advance,CPU.put,BitVec.add_assoc]

def lastLog (s : CPU) : List (List Access) :=
  [[.fetch s.pc 4,.read (s.reg 19+16) .double],[.fetch (s.pc+4) 2],[.fetch (s.pc+6) 4],[.fetch (s.pc+10) 4]]

theorem last_events (s : CPU) : observations lastOps s = lastLog s := by
  simp (config := {decide := true}) [observations,lastOps,lastLog,ld,br,ins,lift,li,Crypto.BlsXmd.RISCV64.add,Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms first_shape
#print axioms first_effect
#print axioms first_events
#print axioms middle_shape
#print axioms middle_effect
#print axioms middle_events
#print axioms last_shape
#print axioms last_effect
#print axioms last_events

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64
