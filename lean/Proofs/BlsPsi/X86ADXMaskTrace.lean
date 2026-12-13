import Proofs.BlsPsi.X86ADXHead

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.BlsPsi2.X86_64 (scanTest)
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)

def tested (s : Cpu) : Cpu := step scanTest s
def marked (s : Cpu) : Cpu := step setFinite (tested s)

private theorem test_state (s : Cpu) (live : s.ms = none) :
    tested s = {s with
      rip := s.rip+3#64
      flags := Flags.logic .q (s.regs.get .rax) (s.oracle.bits s.oracle.cursor) s.flags
      oracle := s.oracle.draw.2} := by
  simp [tested,scanTest,step,Cpu.stopped,live,Op.lockIllegal,Operand.isMem,Operand.locked,
    wellFormed2,Cpu.readOperand,Cpu.getReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Value.trunc_q,Oracle.draw]

theorem marked_state (s : Cpu) (live : s.ms = none) :
    marked s = (((tested s).setReg .b .r13
      (if Cc.ne.eval (tested s).flags then 1 else 0)).setRip ((tested s).rip+4#64)) :=
  step_setcc_reg .ne .r13 ((congrArg Cpu.ms (test_state s live)).trans live)

private theorem negated (s : Cpu) (live : s.ms = none) :
    step negateMask s = {s with
      rip := s.rip+3#64
      regs := s.regs.set .r13 (-s.regs.get .r13)
      flags := Flags.neg .q (s.regs.get .r13) s.flags} := by
  simp [negateMask,step_neg_reg,Live,live,Operand.locked,Cpu.readOperand,Cpu.getReg,
    Cpu.writeOperand,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,Flags.subResult,BitVec.zero_sub,
    Value.trunc_q,Value.writeView_q]

structure Masked (s t : Cpu) : Prop where
  pc : t.rip = s.rip+10#64
  mem : t.mem = s.mem
  live : t.ms = none
  unchanged : ∀ r, r ≠ .r13 → t.regs.get r = s.regs.get r

theorem mask_state (s : Cpu) (live : s.ms = none) : Masked s (execute maskCode s) := by
  have after := marked_state s live
  have prior := test_state s live
  have active : (marked s).ms = none := (congrArg Cpu.ms after).trans ((congrArg Cpu.ms prior).trans live)
  change Masked s (step negateMask (marked s))
  rw [negated _ active,after,prior]
  refine ⟨?_,rfl,live,?_⟩
  · change s.rip+3#64+4#64+3#64 = _
    simp only [BitVec.add_assoc]
    rfl
  · intro r other
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm other)]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm other)

def maskEvents (pc : Val) : List Event := [(pc,scanTest,[]),(pc+3#64,setFinite,[]),(pc+7#64,negateMask,[])]

set_option maxRecDepth 14000 in
theorem mask_replay {base : Val} {a : Authority} {s : Cpu} (pc : s.rip = base+119#64)
    (code : loaded x86ADXInstructions base s) (entry : CodeAuthority x86ADXInstructions base a)
    (live : s.ms = none) :
    LinkedReplay (wrapper base) a s (maskEvents s.rip) (execute maskCode s) := by
  have test := test_state s live
  have mark := marked_state s live
  have testPC : (tested s).rip = s.rip+3#64 := congrArg Cpu.rip test
  have testLive := (congrArg Cpu.ms test).trans live
  have markLive := (congrArg Cpu.ms mark).trans testLive
  have markPC : (marked s).rip = s.rip+7#64 := by
    rw [mark]
    change (tested s).rip+4#64 = _
    rw [testPC,BitVec.add_assoc]
    rfl
  have next : (tested s).rip = base+122#64 := by rw [testPC,pc,BitVec.add_assoc]; rfl
  have last : (marked s).rip = base+126#64 := by rw [markPC,pc,BitVec.add_assoc]; rfl
  refine replay_packet mask_exact code entry ?_
  refine ⟨[],[(s.rip+3#64,setFinite,[]),(s.rip+7#64,negateMask,[])],pc,live,rfl,
    ⟨packet_fetched_bytes pc entry (by decide +kernel),by simp⟩,rfl,?_⟩
  refine ⟨[],[(s.rip+7#64,negateMask,[])],next,testLive,rfl,
    ⟨packet_fetched_bytes next entry (by decide +kernel),by simp⟩,?_,?_⟩
  · change [(s.rip+3#64,setFinite,[]),(s.rip+7#64,negateMask,[])] =
      [((tested s).rip,setFinite,[]),(s.rip+7#64,negateMask,[])]
    rw [testPC]
  refine ⟨[],[],last,markLive,rfl,⟨packet_fetched_bytes last entry (by decide +kernel),by simp⟩,
    by change [(s.rip+7#64,negateMask,[])] = [((marked s).rip,negateMask,[])]; rw [markPC],rfl,rfl⟩

end Crypto.BlsPsi.X86_64.ADX
