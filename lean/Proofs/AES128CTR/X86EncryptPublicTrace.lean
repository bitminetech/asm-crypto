import Proofs.AES128CTR.X86EncryptReplay
import Proofs.AES128CTR.X86FrameTrace

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (returnCode)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state)

def encrypt4PublicRegisters : List GPR := [.rsp, .rdi, .rsi]

private theorem encrypt_public_bitslice (base : Val) {s t : Cpu} (same : PublicRegisters bitslicePublicRegisters s t)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = encryptBitslicePC base)
    {inverse : Bool} (a : EncryptBitsliceAccess base s inverse) (b : EncryptBitsliceAccess base t inverse) : bitsliceEvents s = bitsliceEvents t :=
  bitslice_leaf_public_trace base same liveS liveT pc a.branches
    (bitslice_entered_literals base s liveS pc a.literals a.workspace)
    (bitslice_entered_literals base t liveT (same.pc.symm.trans pc) b.literals b.workspace)
    (by rw [bitslice_entered_direction s liveS a.workspace, bitslice_entered_direction t liveT b.workspace, a.direction, b.direction])

private structure EncryptEntryLayout (base : Val) (s opened : Cpu) : Prop where
  live : opened.ms = none
  pc : opened.rip = encryptPC base 0xe
  stack : opened.regs.get .rsp = encrypt4WorkTop s
  key : opened.regs.get .rdi = s.regs.get .rdi
  buffer : opened.regs.get .rsi = encrypt4Buffer s

set_option maxRecDepth 8192 in
private theorem encrypt_entry_layout (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = encryptPC base 0) :
    EncryptEntryLayout base s (encrypt4Enter s) := by
  have opened : encrypt4Enter s = _ := caller_enter_execution s 8#64 4 live
  obtain ⟨running, cursor, regs, _⟩ := entered_caller_state s 8#64 4
  refine ⟨(congrArg Cpu.ms opened).trans (running.trans live), ?_, ?_, ?_, ?_⟩
  · rw [opened, cursor, pc, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  · rw [opened, regs, Regs.get_set_same]; rfl
  · rw [opened, regs, Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ GPR.rdi)]
  · rw [opened, regs, Regs.get_set_ne _ _ _ _ (by decide : .rsp ≠ GPR.rsi)]
    rfl

private structure EncryptForwardLayout (base : Val) (s packed : Cpu) : Prop where
  live : packed.ms = none
  pc : packed.rip = encryptPC base 0x23
  key : packed.regs.get .rbx = s.regs.get .rdi
  buffer : packed.regs.get .rbp = encrypt4Buffer s

private theorem encrypt_forward_layout (base : Val) (s : Cpu) (opened : EncryptEntryLayout base s (encrypt4Enter s))
    (access : Encrypt4PrepareAccess base s) : EncryptForwardLayout base s (encrypt4Forward s) := by
  let ready := encryptForwardEntry (encrypt4Enter s)
  obtain ⟨call, key, data, _, _⟩ := encrypt_forward_call_effect base (encrypt4Enter s) opened.pc opened.live access.transpose
  have ret : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by rw [show _ = _ from call.link]; exact access.afterForward
  obtain ⟨_, cursor, _, _, _, _, _, live, keep, _⟩ := bitslice_leaf_effect ready base call.live call.pc
    access.bitslice.branches access.bitslice.literals access.bitslice.workspace ret
  exact ⟨live, cursor.trans call.link, (keep .rbx (Or.inl rfl)).trans (key.trans opened.key),
    (keep .rbp (Or.inr rfl)).trans (data.trans opened.buffer)⟩

set_option maxRecDepth 8192 in
private theorem encrypt_forward_public (base : Val) {s t : Cpu} (same : PublicRegisters encrypt4PublicRegisters s t)
    (left : EncryptEntryLayout base s (encrypt4Enter s)) (right : EncryptEntryLayout base t (encrypt4Enter t))
    (liveS : s.ms = none) (liveT : t.ms = none) (a : Encrypt4PrepareAccess base s) (b : Encrypt4PrepareAccess base t) :
    encryptForwardEvents s = encryptForwardEvents t := by
  have sp := same.values .rsp (by simp [encrypt4PublicRegisters])
  have input : encrypt4Buffer s = encrypt4Buffer t := same.values .rsi (by simp [encrypt4PublicRegisters])
  have head := caller_enter_public 8#64 4 same.pc sp liveS liveT
  have work : encrypt4WorkTop s = encrypt4WorkTop t := by
    simp only [encrypt4WorkTop, Crypto.Poly1305.X86_64.callerStack, sp]
  have stack := left.stack.trans (work.trans right.stack.symm)
  obtain ⟨_, _, _, _, regsS, _, goS, _⟩ := forward_bitslice_arguments (encrypt4Enter s) left.live
  obtain ⟨_, _, _, _, regsT, _, goT, _⟩ := forward_bitslice_arguments (encrypt4Enter t) right.live
  have args := direct_call_public (args := forwardBitsliceArgs) 0x6d#64 (left.pc.trans right.pc.symm) (by decide +kernel)
    goS goT ((regsS .rsp (by decide) (by decide) (by decide) (by decide)).trans
      (stack.trans (regsT .rsp (by decide) (by decide) (by decide) (by decide)).symm))
  obtain ⟨callS, _, _, ptrS, modeS⟩ := encrypt_forward_call_effect base (encrypt4Enter s) left.pc left.live a.transpose
  obtain ⟨callT, _, _, ptrT, modeT⟩ := encrypt_forward_call_effect base (encrypt4Enter t) right.pc right.live b.transpose
  have publicCall : PublicRegisters bitslicePublicRegisters (encryptForwardEntry (encrypt4Enter s)) (encryptForwardEntry (encrypt4Enter t)) := by
    refine ⟨callS.pc.trans callT.pc.symm, ?_⟩
    intro r member
    simp only [bitslicePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact callS.stack.trans ((congrArg (· - 8#64) stack).trans callT.stack.symm)
    · exact ptrS.trans (left.buffer.trans (input.trans (right.buffer.symm.trans ptrT.symm)))
    · exact modeS.trans modeT.symm
  exact congrArg₂ List.append (congrArg₂ List.append head args)
    (encrypt_public_bitslice base publicCall callS.live callT.live callS.pc a.bitslice b.bitslice)

set_option maxRecDepth 8192 in
private theorem encrypt_prepare_public (base : Val) {s t : Cpu} (same : PublicRegisters encrypt4PublicRegisters s t)
    (pc : s.rip = encryptPC base 0) (liveS : s.ms = none) (liveT : t.ms = none)
    (a : Encrypt4PrepareAccess base s) (b : Encrypt4PrepareAccess base t) :
    encryptPrepareEvents s = encryptPrepareEvents t := by
  have left := encrypt_entry_layout base s liveS pc
  have right := encrypt_entry_layout base t liveT (same.pc.symm.trans pc)
  have front := encrypt_forward_public base same left right liveS liveT a b
  have packedS := encrypt_forward_layout base s left a
  have packedT := encrypt_forward_layout base t right b
  have reset : observations [mixResetIndex] (encrypt4Forward s) = observations [mixResetIndex] (encrypt4Forward t) := by
    change [((encrypt4Forward s).rip, mixResetIndex, [])] = [((encrypt4Forward t).rip, mixResetIndex, [])]
    rw [packedS.pc, packedT.pc]
  obtain ⟨regsS, _, goS, locS⟩ := mix_reset_effect (encrypt4Forward s) packedS.live
  obtain ⟨regsT, _, goT, locT⟩ := mix_reset_effect (encrypt4Forward t) packedT.live
  have posS : (encrypt4FirstKey s).rip = encryptPC base 0x25 := by
    rw [show (encrypt4FirstKey s).rip = _ from locS, packedS.pc, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have posT : (encrypt4FirstKey t).rip = encryptPC base 0x25 := by
    rw [show (encrypt4FirstKey t).rip = _ from locT, packedT.pc, encryptPC, encryptPC, BitVec.add_assoc]
    rfl
  have zeroS : (encrypt4FirstKey s).regs.get .rcx = 0#64 := by
    rw [show (encrypt4FirstKey s).regs = _ from regsS, Regs.get_set_same]
  have zeroT : (encrypt4FirstKey t).regs.get .rcx = 0#64 := by
    rw [show (encrypt4FirstKey t).regs = _ from regsT, Regs.get_set_same]
  have ready : PublicRegisters [.rbp, .rbx, .rcx] (encrypt4FirstKey s) (encrypt4FirstKey t) := by
    refine ⟨posS.trans posT.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · rw [show (encrypt4FirstKey s).regs = _ from regsS, show (encrypt4FirstKey t).regs = _ from regsT,
        Regs.get_set_ne _ _ _ _ (by decide : .rcx ≠ GPR.rbp), Regs.get_set_ne _ _ _ _ (by decide : .rcx ≠ GPR.rbp),
        packedS.buffer, packedT.buffer, encrypt4Buffer, encrypt4Buffer]
      exact same.values .rsi (by simp [encrypt4PublicRegisters])
    · rw [show (encrypt4FirstKey s).regs = _ from regsS, show (encrypt4FirstKey t).regs = _ from regsT,
        Regs.get_set_ne _ _ _ _ (by decide : .rcx ≠ GPR.rbx), Regs.get_set_ne _ _ _ _ (by decide : .rcx ≠ GPR.rbx),
        packedS.key, packedT.key]
      exact same.values .rdi (by simp [encrypt4PublicRegisters])
    · exact zeroS.trans zeroT.symm
  have firstKey := first_key_loop_public base 8 (by decide) ready goS goT posS zeroS a.initialLoop a.firstKey b.firstKey
  have finishS := first_key_progress base (encrypt4FirstKey s) 8 (by decide) goS posS zeroS a.initialLoop a.firstKey
  have finishT := first_key_progress base (encrypt4FirstKey t) 8 (by decide) goT posT zeroT b.initialLoop b.firstKey
  have start : observations [startRound] (runFirstKey (encrypt4FirstKey s) 8) =
      observations [startRound] (runFirstKey (encrypt4FirstKey t) 8) := by
    change [((runFirstKey (encrypt4FirstKey s) 8).rip, startRound, [])] =
      [((runFirstKey (encrypt4FirstKey t) 8).rip, startRound, [])]
    rw [finishS.pc, finishT.pc]
  exact congrArg₂ List.append (congrArg₂ List.append (congrArg₂ List.append front reset) firstKey) start

set_option maxRecDepth 8192 in
private theorem encrypt_rounds_public (base : Val) {s t : Cpu}
    (same : PublicRegisters encryptRoundPublicRegisters s t) (count : Nat) (bound : count ≤ 10)
    (pc : s.rip = encryptPC base 0x3b) (first : s.regs.get .r12 = 1#64) (liveS : s.ms = none) (liveT : t.ms = none)
    (targets : EncryptRoundTargets base)
    (accessS : ∀ r : Fin 10, EncryptRoundAccess base (runEncryptRounds s r.val))
    (accessT : ∀ r : Fin 10, EncryptRoundAccess base (runEncryptRounds t r.val))
    (apartS : EncryptScheduleOutside s) (apartT : EncryptScheduleOutside t) :
    encryptRoundsEvents s count = encryptRoundsEvents t count := by
  have pcT := same.pc.symm.trans pc
  have firstT := (same.values .r12 (by simp [encryptRoundPublicRegisters])).symm.trans first
  induction count with
  | zero => rfl
  | succ n ih =>
    have small : n ≤ 10 := by omega
    let round : Fin 10 := ⟨n, by omega⟩
    obtain ⟨_, keptS, stackS, idxS, activeS, locS, _⟩ :=
      encrypt_rounds_effect base s first pc liveS targets accessS apartS n small
    obtain ⟨_, keptT, stackT, idxT, activeT, locT, _⟩ :=
      encrypt_rounds_effect base t firstT pcT liveT targets accessT apartT n small
    have paired : PublicRegisters encryptRoundPublicRegisters (runEncryptRounds s n) (runEncryptRounds t n) := by
      refine ⟨locS.trans locT.symm, ?_⟩
      intro r member
      have value := same.values r member
      simp only [encryptRoundPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · exact stackS.trans (value.trans stackT.symm)
      · rw [keptS .rbp (Or.inr (Or.inl rfl)), keptT .rbp (Or.inr (Or.inl rfl))]; exact value
      · rw [keptS .rbx (Or.inl rfl), keptT .rbx (Or.inl rfl)]; exact value
      · exact idxS.trans idxT.symm
    have cursor : (runEncryptRounds s n).rip = encryptPC base 0x3b := by rw [locS, if_pos (by omega : n < 10)]
    exact congrArg₂ List.append (ih small)
      (encrypt_round_public_trace base paired cursor activeS activeT targets (accessS round) (accessT round))

private theorem encrypt_inverse_public (base : Val) {s t : Cpu} (same : PublicRegisters [.rsp, .rbp] s t)
    (pc : s.rip = encryptPC base 0x67) (liveS : s.ms = none) (liveT : t.ms = none)
    (a : EncryptBitsliceAccess base (encryptInverseEntry s) true) (b : EncryptBitsliceAccess base (encryptInverseEntry t) true)
    (target : canonical (encryptBitslicePC base) = true) :
    encryptInverseEvents s = encryptInverseEvents t := by
  obtain ⟨_, _, stackS, _, goS, _⟩ := inverse_bitslice_arguments s liveS
  obtain ⟨_, _, stackT, _, goT, _⟩ := inverse_bitslice_arguments t liveT
  have stack := same.values .rsp (by simp)
  have front := direct_call_public (args := inverseBitsliceArgs) 0x1a#64 same.pc (by decide +kernel) goS goT
    (stackS.trans (stack.trans stackT.symm))
  obtain ⟨callS, ptrS, modeS⟩ := encrypt_inverse_call_effect base s pc liveS target
  obtain ⟨callT, ptrT, modeT⟩ := encrypt_inverse_call_effect base t (same.pc.symm.trans pc) liveT target
  have ready : PublicRegisters bitslicePublicRegisters (encryptInverseEntry s) (encryptInverseEntry t) := by
    refine ⟨callS.pc.trans callT.pc.symm, ?_⟩
    intro r member
    simp only [bitslicePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact callS.stack.trans ((congrArg (· - 8#64) stack).trans callT.stack.symm)
    · exact ptrS.trans ((same.values .rbp (by simp)).trans ptrT.symm)
    · exact modeS.trans modeT.symm
  exact congrArg₂ List.append front (encrypt_public_bitslice base ready callS.live callT.live callS.pc a b)

private theorem inverse_return_layout (base : Val) (s : Cpu) (pc : s.rip = encryptPC base 0x67) (live : s.ms = none)
    (a : EncryptBitsliceAccess base (encryptInverseEntry s) true)
    (target : canonical (encryptBitslicePC base) = true) (ret : canonical (encryptPC base 0x76) = true) :
    let out := executeBitslice (encryptInverseEntry s)
    out.rip = encryptPC base 0x76 ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none := by
  obtain ⟨call, _, _⟩ := encrypt_inverse_call_effect base s pc live target
  have back : canonical ((encryptInverseEntry s).mem.readSize .q ((encryptInverseEntry s).regs.get .rsp)) = true := by
    rw [call.link]; exact ret
  obtain ⟨_, cursor, stack, _, _, _, _, active, _⟩ :=
    bitslice_leaf_effect (encryptInverseEntry s) base call.live call.pc a.branches a.literals a.workspace back
  refine ⟨cursor.trans call.link, ?_, active⟩
  rw [stack, call.stack, encryptCallStack, BitVec.sub_add_cancel]

set_option maxRecDepth 8192 in
theorem encrypt4_public_trace (base : Val) {s t : Cpu} (same : PublicRegisters encrypt4PublicRegisters s t)
    (pc : s.rip = encryptPC base 0) (liveS : s.ms = none) (liveT : t.ms = none)
    (a : Encrypt4Access base s) (b : Encrypt4Access base t) : encrypt4Events s = encrypt4Events t := by
  have head := encrypt_prepare_public base same pc liveS liveT a.prepare b.prepare
  obtain ⟨_, _, keysS, dataS, spS, idxS, atS, runS, _⟩ := encrypt4_prepare_effect base s liveS pc a.prepare
  obtain ⟨_, _, keysT, dataT, spT, idxT, atT, runT, _⟩ := encrypt4_prepare_effect base t liveT (same.pc.symm.trans pc) b.prepare
  have stack : encrypt4WorkTop s = encrypt4WorkTop t := by
    simp only [encrypt4WorkTop, Crypto.Poly1305.X86_64.callerStack, same.values .rsp (by simp [encrypt4PublicRegisters])]
  have data : encrypt4Buffer s = encrypt4Buffer t := same.values .rsi (by simp [encrypt4PublicRegisters])
  have keys := same.values .rdi (by simp [encrypt4PublicRegisters])
  have prepared : PublicRegisters encryptRoundPublicRegisters (encrypt4AtRounds s) (encrypt4AtRounds t) := by
    refine ⟨atS.trans atT.symm, ?_⟩
    intro r member
    simp only [encryptRoundPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact spS.trans (stack.trans spT.symm)
    · exact dataS.trans (data.trans dataT.symm)
    · exact keysS.trans (keys.trans keysT.symm)
    · exact idxS.trans idxT.symm
  have separate (u : Cpu) (access : Encrypt4PrepareAccess base u) (key : (encrypt4AtRounds u).regs.get .rbx = u.regs.get .rdi)
      (ptr : (encrypt4AtRounds u).regs.get .rbp = encrypt4Buffer u)
      (sp : (encrypt4AtRounds u).regs.get .rsp = encrypt4WorkTop u) : EncryptScheduleOutside (encrypt4AtRounds u) := by
    intro r i j
    have limits := (access.scheduleOutside r i j).1
    unfold encryptScheduleAddress
    rw [key]
    exact ⟨by rw [ptr]; exact limits.buffer, by rw [sp]; exact limits.stack⟩
  have apartS := separate s a.prepare keysS dataS spS
  have apartT := separate t b.prepare keysT dataT spT
  have rounds := encrypt_rounds_public base prepared 10 (by decide) atS idxS runS runT a.targets a.round b.round apartS apartT
  obtain ⟨_, keepS, roundSPs, _, roundS, roundPCs, _⟩ :=
    encrypt_rounds_effect base _ idxS atS runS a.targets a.round apartS 10 (by decide)
  obtain ⟨_, keepT, roundSPt, _, roundT, roundPCt, _⟩ :=
    encrypt_rounds_effect base _ idxT atT runT a.targets b.round apartT 10 (by decide)
  have roundSP : (encrypt4Rounds s).regs.get .rsp = (encrypt4Rounds t).regs.get .rsp :=
    roundSPs.trans (spS.trans (stack.trans (spT.symm.trans roundSPt.symm)))
  have inverseInput : PublicRegisters [.rsp, .rbp] (encrypt4Rounds s) (encrypt4Rounds t) := by
    refine ⟨roundPCs.trans roundPCt.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact roundSP
    · exact (keepS .rbp (Or.inr (Or.inl rfl))).trans (dataS.trans (data.trans
        (dataT.symm.trans (keepT .rbp (Or.inr (Or.inl rfl))).symm)))
  have tail := encrypt_inverse_public base inverseInput roundPCs roundS roundT a.inverse b.inverse a.prepare.transpose
  obtain ⟨closePCs, closeSPs, closeS⟩ := inverse_return_layout base (encrypt4Rounds s) roundPCs roundS a.inverse a.prepare.transpose a.afterInverse
  obtain ⟨closePCt, closeSPt, closeT⟩ := inverse_return_layout base (encrypt4Rounds t) roundPCt roundT b.inverse b.prepare.transpose b.afterInverse
  have finish : observations (returnCode 8#64 4) (encrypt4Inverse s) =
      observations (returnCode 8#64 4) (encrypt4Inverse t) :=
    caller_return_public 8#64 4 (closePCs.trans closePCt.symm) (closeSPs.trans (roundSP.trans closeSPt.symm)) closeS closeT
  exact congrArg₂ List.append (congrArg₂ List.append head (congrArg₂ List.append rounds tail)) finish

end Crypto.AES128CTR.X86_64
