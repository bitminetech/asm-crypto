import Proofs.AES128CTR.X86MixBeforeKey
import Proofs.AES128CTR.X86MixRowLoop

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def mixEntry (s : Cpu) : Cpu := execute mixEnterCode s
def mixRoundBody (s : Cpu) : Cpu := runTransfers (mixBeforeKey (mixEntry s)) true 8
def executeMix (s : Cpu) : Cpu := execute mixLeaveCode (mixRoundBody s)

structure MixLeafAccess (base : Val) (s : Cpu) : Prop where
  rows : ShiftRowsLiterals base s.mem
  rotations : RotationLiterals base s.mem
  targets : MixTargets base
  workspace : MixRowsMemory base (mixEntry s)
  keyOutside : ∀ (i j : Fin 8),
    OutsideMixWrites (mixEntry s) (laneAddress (s.regs.get .rsi) i + BitVec.ofNat 64 j.val)
  linkOutside : ∀ i : Fin 8,
    OutsideMixWrites (mixEntry s) (s.regs.get .rsp + BitVec.ofNat 64 i.val)

set_option maxRecDepth 8192 in
theorem mix_leaf_effect (base : Val) (s : Cpu) (access : MixLeafAccess base s)
    (pc : s.rip = mixPC base 3) (live : s.ms = none)
    (returnTarget : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let out := executeMix s
    readMixPlanes out .rdi = mixRound (readMixPlanes s .rdi) (readMixPlanes s .rsi) (mixColumnsEnabled s) ∧
    (∀ r, keepRowRegister r → r ≠ .rcx → r ≠ .rsp → out.regs.get r = s.regs.get r) ∧
    out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
    out.ms = none ∧ (∀ p, OutsideMixWrites (mixEntry s) p → out.mem.read p = s.mem.read p) ∧ out.regs.get .rax = 0#64 := by
  let start := mixEntry s
  let ready := mixBeforeKey start
  let body := mixRoundBody s
  obtain ⟨entryRegs, entryMem, entered, entryPC⟩ := mix_enter_effect s live
  have args (r : GPR) (cl : r ≠ .rcx) (sp : r ≠ .rsp) : start.regs.get r = s.regs.get r := by
    change (execute mixEnterCode s).regs.get r = _
    rw [entryRegs, Regs.get_set_ne _ _ _ _ cl.symm, Regs.get_set_ne _ _ _ _ sp.symm]
  have stack : start.regs.get .rsp = mixStack s := by
    change (execute mixEnterCode s).regs.get .rsp = _
    rw [entryRegs, Regs.get_set_ne _ _ _ _ (by decide : .rcx ≠ GPR.rsp), Regs.get_set_same]
  have count : start.regs.get .rcx = 0#64 := by
    change (execute mixEnterCode s).regs.get .rcx = _
    rw [entryRegs, Regs.get_set_same]
  have atRows : start.rip = mixPC base 9 := by
    change (execute mixEnterCode s).rip = _
    rw [entryPC, pc]
    exact mix_pc_add base 3 6
  have rows : ShiftRowsLiterals base start.mem := by
    rw [show start.mem = s.mem from entryMem]
    exact access.rows
  have rotations : RotationLiterals base start.mem := by
    rw [show start.mem = s.mem from entryMem]
    exact access.rotations
  obtain ⟨initial, prep, zero, keyPC⟩ := mix_before_key_effect base start entered atRows count rows rotations access.targets access.workspace
  have keep (r : GPR) (stable : keepRowRegister r) (cl : r ≠ .rcx) (sp : r ≠ .rsp) :
      ready.regs.get r = s.regs.get r := (prep.regs r stable cl).trans (args r cl sp)
  have dataArg := keep .rdi (by decide) (by decide) (by decide)
  have keyArg := keep .rsi (by decide) (by decide) (by decide)
  have apart : TransferSeparation ready true := by
    unfold TransferSeparation
    change ∀ i j k : Fin 8, 8 ≤ (laneAddress (ready.regs.get .rsi) i + BitVec.ofNat 64 k.val -
      laneAddress (ready.regs.get .rdi) j).toNat
    rw [dataArg, keyArg]
    intro i j k
    have delta := (access.keyOutside i k).data
    rw [show (mixEntry s).regs.get .rdi = s.regs.get .rdi from args .rdi (by decide) (by decide)] at delta
    have inch := j.isLt
    exact Crypto.ARM64.Imported.region_store_delta _ _ _ _ _ (by omega) delta
  have words : readMixPlanes ready .rsi = readMixPlanes s .rsi := by
    unfold readMixPlanes
    rw [keyArg]
    funext i
    apply Mem.readN_congr _ _ _ 8
    intro j bound
    exact (prep.stable _ (access.keyOutside i ⟨j, bound⟩)).trans (congrArg (fun m : Mem => m.read _) entryMem)
  have startData : readMixPlanes start .rdi = readMixPlanes s .rdi := by
    unfold readMixPlanes
    rw [args .rdi (by decide) (by decide), show start.mem = _ from entryMem]
  have mode : mixColumnsEnabled start = mixColumnsEnabled s := by
    unfold mixColumnsEnabled
    rw [args .rdx (by decide) (by decide)]
  have round := transfer_progress base ready true 8 (by decide) prep.live zero keyPC access.targets.keyLoop apart
  have bodyStack : body.regs.get .rsp = mixStack s :=
    (round.regs .rsp (by decide) (by decide)).trans ((prep.regs .rsp (by decide) (by decide)).trans stack)
  have bodyFrame (p : Val) (outside : OutsideMixWrites start p) : body.mem.read p = s.mem.read p := by
    have distance : 64 ≤ (p - ready.regs.get .rdi).toNat := by
      rw [prep.regs .rdi (by decide) (by decide)]
      exact outside.data
    exact (round.frame p distance).trans ((prep.stable p outside).trans (congrArg (fun m : Mem => m.read p) entryMem))
  have saved : body.mem.readSize .q (body.regs.get .rsp + 72#64) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [bodyStack, mixStack, BitVec.sub_add_cancel]
    apply Mem.readN_congr _ _ _ 8
    intro i bound
    exact bodyFrame _ (access.linkOutside ⟨i, bound⟩)
  have ok : canonical (body.mem.readSize .q (body.regs.get .rsp + 72#64)) = true := by rwa [saved]
  obtain ⟨afterStack, afterRegs, afterPC, afterMem, afterLive, zeroStatus⟩ := mix_leave_effect body round.live ok
  have afterArg : (execute mixLeaveCode body).regs.get .rdi = body.regs.get .rdi := afterRegs .rdi (by decide) (by decide)
  unfold executeMix
  refine ⟨?_, ?_, afterPC.trans saved, ?_, afterLive, ?_, zeroStatus⟩
  · have dataPreserved : readMixPlanes (execute mixLeaveCode body) .rdi = readMixPlanes body .rdi := by
      unfold readMixPlanes
      rw [afterArg, afterMem]
    rw [dataPreserved]
    funext i
    change readMixPlanes (runTransfers ready true 8) .rdi i = _
    rw [round.data i, if_pos i.isLt, initial]
    simp only [transferSourceRegister, if_true]
    rw [words, startData, mode]
    rfl
  · intro r stable cl sp
    exact (afterRegs r sp stable.1).trans ((round.regs r stable.1 cl).trans (keep r stable cl sp))
  · change (execute mixLeaveCode body).regs.get .rsp = _
    rw [afterStack, bodyStack, mixStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · intro p outside
    change (execute mixLeaveCode body).mem.read p = _
    rw [afterMem]
    exact bodyFrame p outside

end Crypto.AES128CTR.X86_64
