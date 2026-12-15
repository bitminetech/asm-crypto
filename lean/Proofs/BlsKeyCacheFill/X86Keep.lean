import Proofs.BlsKeyCacheFill.X86Args

import Proofs.BlsKeyCacheFill.Writeback

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 850000

namespace Crypto.BlsKeyCacheFill.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (leaWord lea_word_effect)

structure Steady (s t : Cpu) : Prop where
  stack : t.regs.get .rsp = s.regs.get .rsp
  keys : t.regs.get .rbx = s.regs.get .rbx
  index : t.regs.get .rbp = s.regs.get .rbp
  bound : t.regs.get .r13 = s.regs.get .r13
  cache : t.regs.get .r12 = s.regs.get .r12
  key : t.regs.get .r14 = s.regs.get .r14
  entry : t.regs.get .r15 = s.regs.get .r15
  live : t.ms = s.ms

theorem Steady.trans {s t u : Cpu} (a : Steady s t) (b : Steady t u) : Steady s u :=
  ⟨b.stack.trans a.stack,
    b.keys.trans a.keys,
    b.index.trans a.index,
    b.bound.trans a.bound,
    b.cache.trans a.cache,
    b.key.trans a.key,
    b.entry.trans a.entry,
    b.live.trans a.live⟩

structure Branch (s t : Cpu) : Prop where
  pc : t.rip = s.rip + if s.regs.get .r8 = 0#64 then 9#64 else 194#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem
  live : t.ms = none

def keyTested (s : Cpu) : Cpu :=
  {s with flags := Flags.logic .q (s.regs.get .r8) s.oracle.draw.1 s.flags
          oracle := s.oracle.draw.2
          rip := s.rip + 3#64}

theorem key_test (s : Cpu) (live : s.ms = none) :
    step ⟨.bin .test .q (.reg .r8) (.reg .r8),3⟩ s = keyTested s := by
  simp [keyTested, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Operand.locked, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit,Value.trunc]
  congr 1
  bv_kernel

theorem branch (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 194#64) = true) :
    Branch s (execute gate s) := by
  have pc : (keyTested s).rip + 6#64 + 185 = s.rip + 194#64 := by
    simp only [keyTested,BitVec.add_assoc]; rfl
  simp only [gate,execute,List.foldl_cons,List.foldl_nil,key_test _ live]
  rw [step_jcc _ _ (show (keyTested s).ms = none from live) (by intro _; rwa [pc])]
  have condition : Cc.ne.eval (keyTested s).flags = !(s.regs.get .r8 == 0#64) := by
    simp [keyTested,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask]
    bv_kernel
  rw [condition]
  refine ⟨?_,rfl,rfl,live⟩
  change (if !(s.regs.get .r8 == 0#64) then (keyTested s).rip + 6#64 + 185
    else (keyTested s).rip + 6#64) = _
  rw [pc]
  by_cases h : s.regs.get .r8 = 0#64 <;> simp [h,keyTested,BitVec.add_assoc]


theorem key_head (s : Cpu) (live : s.ms = none) :
    let t := execute keyHead s
    Steady s t ∧ t.mem = s.mem ∧ t.rip = s.rip+10#64 ∧ src t = s.regs.get .r14 ∧
      dst t = s.regs.get .r15 + 8#64 ∧ t.regs.get .r8 = s.regs.get .rax := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [keyHead,Crypto.Poly1305.X86_64.move_effect,
      execute,lea_word_effect,live,Regs.get_set_same,Regs.get_set_ne]
  all_goals simp (config := {decide := true}) [keyHead,src,dst,Crypto.Poly1305.X86_64.move_effect,
      execute,lea_word_effect,live,Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc]

theorem point_head (s : Cpu) (live : s.ms = none) :
    let t := execute pointHead s
    Steady s t ∧ t.mem = s.mem ∧ t.rip = s.rip+8#64 ∧ src t = s.regs.get .rsp ∧
      dst t = s.regs.get .r15 + 56#64 ∧ t.regs.get .r8 = s.regs.get .r8 := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [pointHead,Crypto.Poly1305.X86_64.move_effect,
      execute,lea_word_effect,live,Regs.get_set_same,Regs.get_set_ne]
  all_goals simp (config := {decide := true}) [pointHead,src,dst,Crypto.Poly1305.X86_64.move_effect,
      execute,lea_word_effect,live,Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc]

theorem tag_effect (s : Cpu) (v : Val) (live : s.ms = none) :
    execute (storeStatus v) s =
      {s with mem := s.mem.writeSize .q (s.regs.get .r15) v, rip := s.rip+7#64} := by
  simp only [execute,storeStatus,List.foldl_cons,List.foldl_nil]
  simp [step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,wellFormed2,Operand.isMem,
    Cpu.readOperand,Cpu.writeOperand,Cpu.writeMem,Cpu.setRip,fromReg,Ea.offset,Ea.addr,Value.trunc_q]

theorem iterate_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip-425#64) = true) :
    execute iterate s =
      {s with regs := s.regs.set .rbp (s.regs.get .rbp+1#64), rip := s.rip-425#64, flags := Flags.inc .q (s.regs.get .rbp) s.flags} := by
  rw [store_bytes.2.2.2]
  have inc : step ⟨.un .inc .q (.reg .rbp),3⟩ s =
      {s with regs := s.regs.set .rbp (s.regs.get .rbp+1#64), rip := s.rip+3#64, flags := Flags.inc .q (s.regs.get .rbp) s.flags} := by
    rw [step_inc_reg _ _ live]
    simp [Cpu.getReg,Flags.addResult,Value.trunc_q,Value.writeView_q]
  simp only [execute,List.foldl_cons,List.foldl_nil,inc]
  rw [step_jmp_rel _ (by exact live) (by
    change canonical (s.rip+3#64+5#64+(-433#64)) = true
    simpa [BitVec.sub_eq_add_neg,BitVec.add_assoc] using target)]
  simp [BitVec.sub_eq_add_neg,BitVec.add_assoc]

end Crypto.BlsKeyCacheFill.X86_64
