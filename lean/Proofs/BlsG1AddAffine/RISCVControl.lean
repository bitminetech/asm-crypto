import Proofs.BlsG1AddAffine.RISCVDoubling

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_zero reg_put reg_advance pc_advance pc_put)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.AES128CTR.RISCV64 (observations DataGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFpNeg (modulus)

def doubleCode : List Op := [scalar (.add 10 0 18) 2,scalar (.add 11 0 9) 2,linkedCall riscvDoubleDelta 0x11e]

private theorem double_code_checked : checkFragment riscvInstructions 0x11a (aesOps doubleCode) = true := by
  decide +kernel

private theorem double_state (s : CPU) :
    execute doubleCode s =
      {((s.put 10#5 (s.reg 18#5)).put 11#5 (s.reg 9#5)).put 1#5 (s.pc+8#64) with
        pc := s.pc + BitVec.ofInt 64 (riscvDoubleDelta-0x11a)} := by
  simp [doubleCode,linkedCall,execute,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.advance,reg_put,reg_advance,pc_advance,pc_put,show s.reg 0#5 = 0#64 from reg_zero s,BitVec.add_assoc]
  exact ⟨by decide +kernel,rfl⟩

private theorem with_pc_reg (s : CPU) (p : Addr) (r : Reg) :
    ({s with pc := p} : CPU).reg r = s.reg r := rfl

theorem enter_double {base : Addr} (c : Invocation base) {s : CPU}
    (ready : AtWrapper c.cpu s 0x11a)
    (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true)
    (canonical : ∀ i, inputValue (layout c.cpu) s.mem false i < modulus) :
    let arrived := execute doubleCode s
    Path c.cpu s (observations (aesOps doubleCode) s) arrived ∧ AtDouble c arrived ∧ arrived.mem = s.mem := by
  let arrived := execute doubleCode s
  have run := fragment_path ready.placed ready.pc double_code_checked
    (DataGrants.no_memory _ _ (by decide +kernel))
  have equation : arrived =
      {((s.put 10#5 (s.reg 18#5)).put 11#5 (s.reg 9#5)).put 1#5 (s.pc+8#64) with
        pc := s.pc + BitVec.ofInt 64 (riscvDoubleDelta-0x11a)} := double_state s
  have mem : arrived.mem = s.mem := by
    rw [equation]
    rfl
  change Path c.cpu s _ arrived ∧ AtDouble c arrived ∧ _
  refine ⟨run,⟨?_,?_,?_,?_,?_,?_,?_,?_,run.keeps_placed ready.placed,pools_kept c run ready.scope ready.pool,
    ?_,?_,?_⟩,mem⟩
  · rw [equation]
    change s.pc + _ = Image.double.addr c.cpu
    rw [ready.pc,BitVec.add_assoc]
    rfl
  · change arrived.reg 18#5 = _
    rw [equation,with_pc_reg]
    simpa (config := {decide := true}) only [reg_put] using ready.first
  · change arrived.reg 19#5 = _
    rw [equation,with_pc_reg]
    simpa (config := {decide := true}) only [reg_put] using ready.second
  · change arrived.reg 9#5 = _
    rw [equation,with_pc_reg]
    simpa (config := {decide := true}) only [reg_put] using ready.output
  · change arrived.reg 2#5 = _
    rw [equation,with_pc_reg]
    simpa (config := {decide := true}) only [reg_put] using ready.stack
  · change arrived.reg 11#5 = _
    rw [equation,with_pc_reg]
    simpa (config := {decide := true}) only [reg_put] using ready.output
  · change arrived.reg 10#5 = _
    rw [equation,with_pc_reg]
    simpa (config := {decide := true}) only [reg_put] using ready.first
  · change arrived.reg 1#5 = _
    rw [equation,with_pc_reg]
    simp (config := {decide := true}) only [reg_put]
    rw [ready.pc,BitVec.add_assoc]
    rfl
  · rw [mem]
    exact ready.windows
  · rw [mem]
    exact incoming
  · rw [mem]
    exact canonical

def jumpExit (site : Nat) : Op :=
  scalar (.jump (BitVec.ofInt 64 ((0x270 : Int)-site))) 2

theorem jump_sites :
    checkFragment riscvInstructions 0x96 (aesOps [jumpExit 0x96]) = true ∧
    checkFragment riscvInstructions 0x122 (aesOps [jumpExit 0x122]) = true ∧
    checkFragment riscvInstructions 0x17c (aesOps [jumpExit 0x17c]) = true := by decide +kernel

theorem jump_path {i s : CPU} {site : Nat} (placed : Placed i s) (pc : s.pc = i.pc+BitVec.ofNat 64 site)
    (checked : checkFragment riscvInstructions site (aesOps [jumpExit site]) = true) :
    let out := {s with pc := i.pc+0x270#64}
    Path i s (observations (aesOps [jumpExit site]) s) out := by
  have run := fragment_path placed pc checked (DataGrants.no_memory _ _ rfl)
  have endpoint : execute [jumpExit site] s = {s with pc := i.pc+0x270#64} := by
    change {s with pc := s.pc+BitVec.ofInt 64 ((0x270 : Int)-site)} = _
    congr 1
    rw [pc,BitVec.add_assoc,← BitVec.ofInt_natCast,← BitVec.ofInt_add]
    have eq : (site : Int) + (0x270 - site) = 0x270 := by omega
    rw [eq]
    rfl
  rwa [endpoint] at run

end Crypto.BlsG1AddAffine.RISCV64
