import Proofs.KzgTrustedSetupOfBytes.RISCVArgs

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.BlsXmd.RISCV64 (mov ins lift)
open Crypto.Poly1305.RISCV64 (CodeGrants Op execute observations)
open Crypto.KzgTrustedSetupOfBytes.Image

open Crypto.BlsXmd.RISCV64 (ld li)
open Crypto.KzgBitReversal (Index reversed reverseWordLoop appendBit)

open Crypto.AES128CTR.RISCV64 (DataGrants)
def reverseStart : List Op := [mov 12 22,li 13 12,li 14 0]
def reverseCheck : List Op := [ins (.branch .eq 13 0 18) 2]
def reverseBody : List Op :=
  [ins (.slli 14 14 1) 2,ins (.andi 6 12 1),ins (.or 14 14 6),ins (.srli 12 12 1) 2,
    ins (.addi 13 13 (-1#64)) 2,ins (.jump (-16#64)) 2]

theorem reverse_checked :
    checkFragment 78 (reverseStart.map Crypto.AES128CTR.RISCV64.Op.core) = true ∧
    checkFragment 84 (reverseCheck.map Crypto.AES128CTR.RISCV64.Op.core) = true ∧
    checkFragment 86 (reverseBody.map Crypto.AES128CTR.RISCV64.Op.core) = true := by
  decide +kernel

def revStart (s : CPU) :=
  {((s.put 12 (s.reg 22)).put 13 12).put 14 0 with pc := s.pc+6}

def revCheck (s : CPU) :=
  {s with pc := s.pc + if s.reg 13 = 0 then 18#64 else 2#64}

def revBody (s : CPU) :=
  let t := (s.put 14 (s.reg 14 <<< (1 : Nat))).put 6 (s.reg 12 &&& 1)
  let u := (t.put 14 (appendBit (s.reg 12) (s.reg 14))).put 12 (s.reg 12 >>> (1 : Nat))
  {u.put 13 (s.reg 13 - 1) with pc := s.pc - 2}

theorem rev_start (s : CPU) : execute reverseStart s = revStart s := by
  simp (config := {decide := true}) [execute,reverseStart,revStart,mov,ins,lift,li,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step]
  simp [CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc]

theorem rev_check (s : CPU) : execute reverseCheck s = revCheck s := by
  by_cases h : s.regs[13] = 0#64
  all_goals simp (config := {decide := true}) [execute,reverseCheck,revCheck,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step,Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,h]

theorem rev_body (s : CPU) : execute reverseBody s = revBody s := by
  simp (config := {decide := true}) [execute,reverseBody,revBody,ins,lift,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,appendBit]
  simp [CPU.reg,CPU.advance,CPU.put,BitVec.add_assoc,BitVec.sub_eq_add_neg]

def startLog (pc : Addr) : List (List Access) :=
  [[.fetch pc 2],[.fetch (pc+2) 2],[.fetch (pc+4) 2]]
def checkLog (pc : Addr) : List (List Access) := [[.fetch pc 2]]
def bodyLog (pc : Addr) : List (List Access) :=
  [[.fetch pc 2],[.fetch (pc+2) 4],[.fetch (pc+6) 4],[.fetch (pc+10) 2],
   [.fetch (pc+12) 2],[.fetch (pc+14) 2]]

theorem reverse_events (s : CPU) :
    observations reverseStart s = startLog s.pc ∧
    observations reverseCheck s = checkLog s.pc ∧ observations reverseBody s = bodyLog s.pc := by
  simp (config := {decide := true}) [observations,reverseStart,reverseCheck,reverseBody,startLog,checkLog,
    bodyLog,mov,li,ins,lift,Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Instruction.step,BitVec.add_assoc]

#print axioms reverse_checked
#print axioms rev_start
#print axioms rev_check
#print axioms rev_body
#print axioms reverse_events

end Crypto.Kzg.TrustedSetupOfBytes.RISCV64.Wrapper
