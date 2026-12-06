import Proofs.SHA512OneShot.X86UpdateData
import Proofs.Ed25519PublicKey.X86SHAUpdateReturnAdmission

namespace Crypto.SHA512OneShot.X86_64

open X86
open Crypto.Reference.SHA512Block (Block)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.SHA512Block.X86_64 (updateCopyArgs_effect copyTest_effect updateRestoreCode)
open Crypto.Poly1305.X86_64 (caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (restoredState restored_stack_and_link restored_register restored_live)
open Crypto.X86_64 (savedReg)

structure UpdateBodyControl (s out : Cpu) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none

set_option maxRecDepth 8192 in
theorem updateBody_control (s : Cpu) (blocks : List Block) (ready : UpdateDataInput s blocks) :
    UpdateBodyControl s (updateBody s blocks) := by
  let after := afterFullBlocks s blocks
  let entry := updateTailEntry s blocks
  let total := (s.regs.get .r12).toNat % 128
  let out := updateBody s blocks
  have full := updateBlocks_result s blocks ready.compressed
  have args := updateCopyArgs_effect after full.live
  have pc : entry.rip = s.rip + 41#64 := by
    rw [show entry.rip = _ from args.pc, show after.rip = _ from full.pc, BitVec.add_assoc]
    rfl
  have source : entry.regs.get .rbp = s.regs.get .rbp + (BitVec.ofNat 64 blocks.length <<< 7) :=
    args.source.trans full.source
  have dest : entry.regs.get .rdi = s.regs.get .rbx + 72#64 := args.dest.trans (congrArg (· + 72#64) full.context)
  have fit : total < 128 := Nat.mod_lt _ (by decide)
  have left : entry.regs.get .rcx = BitVec.ofNat 64 total := by
    rw [show entry.regs.get .rcx = _ from args.count, show after.regs.get .r12 = _ from full.length]
    apply BitVec.eq_of_toNat_eq
    rw [tailCount, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by omega : total < 2^64)).symm
  have place : CopyInput entry total := ⟨by omega, args.live, left, by rw [pc]; exact ready.copyPC,
    by rw [pc, BitVec.add_assoc]; exact ready.exitPC, fun j => by rw [source, dest]; exact (ready.tail j).2.2⟩
  let last := copyPrefix entry total
  have core := copyPrefix_effect entry total place total (by omega)
  have done := copyTest_effect last core.live (by rw [show last.rip = _ from core.pc]; exact place.exit)
  have stack : out.regs.get .rsp = s.regs.get .rsp := by
    rw [show out.regs = _ from done.registers]
    exact core.stack.trans (args.stack.trans full.stack)
  exact ⟨stack, done.live⟩

def callReturn (frame : Val) (length : Nat) (s : Cpu) :=
  run ([⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩] ++ Crypto.HMACSHA256.X86_64.returnCode frame length) s

structure CallReturnResult (s out : Cpu) (locals : Val) : Prop where
  stack : out.regs.get .rsp = s.regs.get .rsp + locals + 56#64
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp + locals + 48#64)
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) =
    s.mem.readSize .q (s.regs.get .rsp + locals + BitVec.ofNat 64 (8 * (5 - i.val)))
  memory : out.mem = s.mem
  live : out.ms = none

theorem callReturn_effect (s : Cpu) (locals : Val) (length : Nat) (alive : s.ms = none)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp + locals + 48#64)) = true) :
    CallReturnResult s (callReturn locals length s) locals := by
  let zero : Instr := ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩
  let ready := step zero s
  have rz : ready = {s with regs := s.regs.set .rax 0#64, rip := s.rip + 5#64} := by
    simp [ready, zero, step, Cpu.stopped, alive, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg,
      Cpu.setRip, Value.writeView, Value.trunc, wellFormed2, Operand.isMem]
  have sp : ready.regs.get .rsp = s.regs.get .rsp := by rw [rz, Regs.get_set_ne _ _ _ _ (by decide)]
  have mem : ready.mem = s.mem := by rw [rz]
  have live : ready.ms = none := (congrArg Cpu.ms rz).trans alive
  have returnPC : canonical (ready.mem.readSize .q (ready.regs.get .rsp + locals + 48#64)) = true := by
    rw [sp, mem]
    exact link
  change CallReturnResult s (run (Crypto.HMACSHA256.X86_64.returnCode locals length) ready) locals
  rw [Crypto.HMACSHA256.X86_64.return_run _ _ _ live returnPC]
  have retire := restored_stack_and_link ready locals length
  refine ⟨?_, ?_, ?_, ?_, ?_, (restored_live ready locals length).trans live⟩
  · rw [retire.1, sp]
  · rw [retire.2.1, sp, mem]
  · have keep := Crypto.HMACSHA256.X86_64.restored_status ready locals length
    rw [keep, rz, Regs.get_set_same]
  · intro i
    rw [restored_register, sp, mem]
  · rw [retire.2.2, mem]

end Crypto.SHA512OneShot.X86_64
