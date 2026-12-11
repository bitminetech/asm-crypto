import Proofs.SHA512Update.X86Refill
import Proofs.SHA512Blocks.X86UpdateDispatch

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.SHA512Blocks.X86_64.Caller
  (storeCount pointCount shortArgs shortCall singleton_count_prepared preserves_countWord RepairedUpdateAccess)

inductive BufferSite where
  | refill
  | unaligned

def BufferSite.offset : BufferSite → Nat
  | .refill => 109
  | .unaligned => 280

def BufferSite.delta : BufferSite → Val
  | .refill => 476#64
  | .unaligned => 305#64

def bufferArgs : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rbx), 3⟩, ⟨.lea .q .rsi {base := some .rbx, disp := 72#64}, 4⟩]

def buffers (s : Cpu) := run bufferArgs s
def callStart (s : Cpu) := shortCall (buffers s)
def BufferSite.enter (site : BufferSite) (s : Cpu) := step (seedCall site.delta) (callStart s)

set_option maxRecDepth 8192 in
theorem BufferSite.checked (site : BufferSite) :
    (match site with
      | .refill => (update.drop 35).take 4
      | .unaligned => (update.drop 84).take 4).mapM seedDecode = some (bufferArgs ++ shortArgs) ∧
    decodeAt seedDecode update (site.offset + 18) = some (seedCall site.delta) := by
  cases site <;> decide +kernel

private theorem buffers_effect (s : Cpu) (live : s.ms = none) :
    (buffers s).rip = s.rip + 7#64 ∧ (buffers s).ms = none ∧
      (buffers s).mem = s.mem ∧ (buffers s).regs.get .rsp = s.regs.get .rsp ∧
      (buffers s).regs.get .rdi = s.regs.get .rbx ∧
      (buffers s).regs.get .rsi = s.regs.get .rbx + 72#64 := by
  simp (config := {decide := true}) [buffers, bufferArgs, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Value.writeView_q, Value.trunc_q,
    Regs.get_set_ne, Regs.get_set_same, Ea.addr, Ea.offset, BitVec.add_assoc]

private theorem singleton_registers (s : Cpu) (live : s.ms = none) :
    (shortCall s).rip = s.rip + 11#64 ∧ (shortCall s).regs.get .rdi = s.regs.get .rdi ∧
      (shortCall s).regs.get .rsi = s.regs.get .rsi := by
  simp (config := {decide := true}) [shortCall, shortArgs, storeCount, pointCount, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
    Cpu.getReg, Cpu.writeMem, Value.writeView_q, Value.trunc_q, Regs.get_set_ne, Regs.get_set_same,
    Ea.addr, Ea.offset, BitVec.add_assoc]

structure BufferEntry (site : BufferSite) (base : Val) (s t : Cpu) : Prop where
  target : t.rip = base + 608#64
  ret : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (site.offset + 23)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  live : t.ms = none
  context : t.regs.get .rdi = s.regs.get .rbx
  data : t.regs.get .rsi = s.regs.get .rbx + 72#64
  countPointer : t.regs.get .rdx = s.regs.get .rsp
  count : t.mem.readSize .q (t.regs.get .rdx) = 1#64

set_option maxRecDepth 8192 in
theorem BufferSite.enter_replays (site : BufferSite) {base rights s}
    (pc : s.rip = base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (buffersPlaced : RepairedUpdateAccess base rights s bufferArgs)
    (countPlaced : RepairedUpdateAccess base rights (buffers s) shortArgs)
    (callPlaced : SeedCallPlacement update base rights (callStart s) (site.offset + 18) site.delta) :
    MachineSeedPath seedDecode update base rights s (callStart s) ∧
      MachineSeedCallView seedDecode update base rights (callStart s) (site.enter s) site.delta ∧
      BufferEntry site base s (site.enter s) := by
  have prep := buffers_effect s live
  have args := singleton_count_prepared (buffers s) prep.2.1
  have regs := singleton_registers (buffers s) prep.2.1
  have jump := seedCall_replays update base rights _ _ _ (by cases site <;> decide) site.checked.2 callPlaced
  have word := preserves_countWord (callStart s) 1#64 site.delta (args.1.trans args.2.2.1.symm)
    args.2.1 args.2.2.2 callPlaced.canonical
  have retPC : (callStart s).rip + 5#64 = base + BitVec.ofNat 64 (site.offset + 23) := by
    change (shortCall (buffers s)).rip + 5#64 = _
    rw [regs.1, prep.1, pc]
    cases site <;> simp only [BufferSite.offset, BitVec.add_assoc] <;> rfl
  have targets : (callStart s).rip + 5#64 + site.delta = base + 608#64 := by
    rw [retPC]
    cases site <;> simp only [BufferSite.offset, BufferSite.delta, BitVec.add_assoc] <;> rfl
  have call := Crypto.HMACSHA256.X86_64.direct_call (callStart s) site.delta callPlaced.live callPlaced.canonical
  have rdi : (site.enter s).regs.get .rdi = (callStart s).regs.get .rdi := by
    unfold BufferSite.enter seedCall
    rw [call]
    simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  have rsi : (site.enter s).regs.get .rsi = (callStart s).regs.get .rsi := by
    unfold BufferSite.enter seedCall
    rw [call]
    simp (config := {decide := true}) [Cpu.push, Cpu.setRip, Cpu.setReg, Regs.get_set_ne]
  have sp : (callStart s).regs.get .rsp = s.regs.get .rsp := args.2.2.1.trans prep.2.2.2.1
  exact ⟨(MachineSeedPath.fragment buffersPlaced).trans (MachineSeedPath.fragment countPlaced), jump,
    ⟨jump.pc.trans targets, jump.returnWord.trans retPC, jump.stack.trans (congrArg (· - 8#64) sp), jump.live,
      rdi.trans (regs.2.1.trans prep.2.2.2.2.1), rsi.trans (regs.2.2.trans prep.2.2.2.2.2),
      word.1.trans sp, word.2⟩⟩

end Crypto.SHA512Update.X86_64
