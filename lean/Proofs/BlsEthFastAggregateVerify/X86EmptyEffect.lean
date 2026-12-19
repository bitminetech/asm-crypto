import Proofs.BlsEthFastAggregateVerify.X86EmptyReplay

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 20000000

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Empty

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read byteView_read64)


open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes tailValue)
open EthLib.Cryptography.Bls.Signatures (G2_POINT_AT_INFINITY)

def first (s : Cpu) := (byteView s.mem).read8 (s.regs.get .rdx)
def branch (s : Cpu) := execute header s
def tested (s : Cpu) := execute testTail (execute tailScan s)
def selected (s : Cpu) := if first s = 192#8 then tested (branch s) else branch s

private theorem zf_byte (x : BitVec 8) (fl : Flags) :
    (Flags.sub .b (x.zeroExtend 64) 192#64 fl).zf = decide (x = 192#8) := by
  simp only [Flags.sub,Flags.fromResult,Flags.subResult,Value.isZero,Value.trunc,Size.mask]
  revert x
  decide +kernel

structure Prefix (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if first s = 192#8 then 5#64 else 69#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none
  zf : t.flags.zf = decide (first s = 192#8)

theorem pre (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+69#64) = true) :
    Prefix s (branch s) := by
  let mid := {s with flags := Flags.sub .b ((first s).zeroExtend 64) 192#64 s.flags, rip := s.rip+3#64}
  have cmp : step ⟨.bin .cmp .b (.mem {base := some .rdx}) (.imm 0xc0),3⟩ s = mid := by
    rw [step_cmp_mem_imm _ _ _ live rfl]
    simp [mid,first,Ea.addr,Ea.offset,Value.trunc,Size.mask,Mem.readSize,Size.bytes,Mem.readN,BitVec.zeroExtend]
  change Prefix s (step ⟨.jcc .ne 64#64,2⟩ (step _ s))
  rw [cmp,step_jcc _ _ (show mid.ms = none from live) (fun _ => by
    change canonical (s.rip + 3#64 + 2#64 + 64#64) = true
    simpa only [BitVec.add_assoc,BitVec.reduceAdd] using can)]
  constructor <;> simp [mid,Cc.eval,zf_byte,BitVec.add_assoc,live]
  all_goals split <;> simp_all

structure Result (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 69#64
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .r8 = s.regs.get .r8
  memory : t.mem = s.mem
  live : t.ms = none
  zf : t.flags.zf = true ↔ readMemoryBytes (byteView s.mem) (s.regs.get .rdx) = G2_POINT_AT_INFINITY

theorem test_effect (s : Cpu) (live : s.ms = none) :
    let t := execute testTail s
    t.rip = s.rip + 3#64 ∧ t.regs = s.regs ∧ t.mem = s.mem ∧ t.ms = none ∧
      (t.flags.zf = true ↔ s.regs.get .rax = 0) := by
  simp only [testTail,execute,List.foldl_cons,List.foldl_nil]
  rw [step_test_reg_reg .q .rax .rax live]
  simp [Flags.logic,Flags.fromResult,Value.isZero,Cpu.getReg,Value.trunc_q,live]

theorem result (s : Cpu) (live : s.ms = none) (can : canonical (s.rip+69#64) = true) :
    Result s (selected s) := by
  have h := pre s live can
  by_cases same : first s = 192#8
  · rw [selected,if_pos same,tested]
    have r := scan_tail (branch s) h.live
    obtain ⟨pc,regs,mem,ok,zf⟩ := test_effect _ r.live
    refine ⟨?_,?_,?_,mem.trans (r.memory.trans h.memory),ok,?_⟩
    · rw [pc,r.pc,h.pc,if_pos same,BitVec.add_assoc,BitVec.add_assoc]
      rfl
    · rw [regs,r.stack,h.registers]
    · rw [regs,r.output,h.registers]
    · rw [zf,r.value,h.memory,h.registers,signature_iff]
      exact ⟨fun e => ⟨same,e⟩,fun e => e.2⟩
  · rw [selected,if_neg same]
    refine ⟨by rw [h.pc,if_neg same],by rw [h.registers],by rw [h.registers],h.memory,h.live,?_⟩
    rw [h.zf,signature_iff]
    simp only [same, decide_false, Bool.false_eq_true]
    exact ⟨False.elim,fun e => same e.1⟩

#print axioms pre
#print axioms test_effect
#print axioms result

end Crypto.BlsEthFastAggregateVerify.X86_64.Empty
