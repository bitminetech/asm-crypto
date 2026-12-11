import Proofs.SHA512Update.X86FocusedReplay
import Proofs.SHA512Blocks.X86OrdinaryUpdateReturn
import Proofs.SHA512Blocks.X86UpdateTail
import Proofs.SHA512Blocks.X86OrdinaryUpdateTrace

namespace Crypto.SHA512Update.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess RepairedUpdatePath zeroStatus statusView tailCopyStart tailCopied tailReturned UpdateTailPlacement updateTail_replays TailCopyInput tailCopyPrefix_effect)
open Crypto.HMACSHA256.X86_64 (restoredState return_run restored_stack_and_link restored_register restored_live restored_status)
open Crypto.X86_64 (savedReg)

def finish (s : Cpu) := run updateRestoreCode s

structure ReturnPlacement (base : Val) (rights : Authority) (entry s : Cpu) : Prop where
  placed : RepairedUpdateAccess base rights s updateRestoreCode
  link : s.mem.readSize .q (s.regs.get .rsp + 8#64 + 48#64) = entry.mem.readSize .q (entry.regs.get .rsp)
  linkCanonical : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true
  stack : s.regs.get .rsp = entry.regs.get .rsp - 56#64
  saved : ∀ i : Fin 6, s.mem.readSize .q (s.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val))) =
    entry.regs.get (savedReg i)

structure ReturnResult (entry s out : Cpu) : Prop where
  pc : out.rip = entry.mem.readSize .q (entry.regs.get .rsp)
  stack : out.regs.get .rsp = entry.regs.get .rsp + 8#64
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = entry.regs.get (savedReg i)
  memory : out.mem = s.mem

theorem return_exact {base rights entry s} (g : ReturnPlacement base rights entry s) (live : s.ms = none) :
    RepairedUpdatePath base rights s (finish s) ∧ ReturnResult entry s (finish s) := by
  let a := step zeroStatus s
  have b := statusView s live
  have stack : a.regs.get .rsp = s.regs.get .rsp := b.2.1
  have memory : a.mem = s.mem := b.2.2.1
  have link : a.mem.readSize .q (a.regs.get .rsp + 8#64 + 48#64) =
      entry.mem.readSize .q (entry.regs.get .rsp) := by rw [stack, memory, g.link]
  have available : canonical (a.mem.readSize .q (a.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [link]; exact g.linkCanonical
  have run : finish s = restoredState a 8#64 4 := return_run a 8#64 4 b.1 available
  have done := restored_stack_and_link a 8#64 4
  refine ⟨MachineSeedPath.fragment g.placed, ?_⟩
  rw [run]
  refine ⟨done.2.1.trans link, ?_, (restored_live _ _ _).trans b.1, (restored_status _ _ _).trans b.2.2.2,
    ?_, done.2.2.trans memory⟩
  · rw [done.1, stack, g.stack, BitVec.add_assoc, BitVec.add_comm (8#64) 56#64,
      ← BitVec.add_assoc, BitVec.sub_add_cancel]
  · intro i
    rw [restored_register, stack, memory, g.saved i]

theorem tail_returns {base rights entry s n} (plan : UpdateTailPlacement base rights s n)
    (live : s.ms = none) (input : TailCopyInput (tailCopyStart s) n)
    (finishPlan : ReturnPlacement base rights entry (tailCopied s n)) :
    let out := tailReturned s n
    RepairedUpdatePath base rights s out ∧ ReturnResult entry (tailCopied s n) out ∧
      (∀ i : Fin n, out.mem.read (s.regs.get .rbx + 72#64 + BitVec.ofNat 64 i.val) =
        s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i.val)) ∧
      (∀ p, n ≤ (p - (s.regs.get .rbx + 72#64)).toNat → out.mem.read p = s.mem.read p) := by
  let start := tailCopyStart s
  have prep := updateCopyArgs_effect s live
  have copy := tailCopyPrefix_effect start input n (Nat.le_refl n)
  have tested := copyTest_effect (seedCopyPrefix start n) copy.live (by rw [copy.pc]; exact input.exit)
  have exit := (return_exact finishPlan tested.live).2
  have noWrite : start.mem = s.mem := by
    unfold start tailCopyStart
    simp (config := {decide := true}) [updateCopyArgsCode, step, Cpu.stopped, live, wellFormed2, Operand.isMem,
      Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, Cpu.getReg, Cpu.setFlags,
      Value.writeView, Value.trunc_q, Ea.addr, Ea.offset, Regs.get_set_ne, Regs.get_set_same]
  have memory : (tailReturned s n).mem = (seedCopyPrefix start n).mem := exit.memory.trans tested.memory
  have dst : start.regs.get .rdi = s.regs.get .rbx + 72#64 := prep.dest
  have src : start.regs.get .rbp = s.regs.get .rbp := prep.source
  refine ⟨updateTail_replays plan, exit, ?_, ?_⟩
  · intro i
    have byte := copy.copied i.val i.isLt
    rw [dst, src, noWrite] at byte
    exact (congrArg (fun m : Mem => m.read _) memory).trans byte
  · intro p outside
    have keep := copy.preserved p
    rw [dst, noWrite] at keep
    exact (congrArg (fun m : Mem => m.read p) memory).trans (keep outside)

open Crypto.SHA512Blocks.X86_64.Caller (updateFetch ordinaryScalarObs)
open Crypto.Ed25519.PublicKey.X86_64 (callerReturn_tracePublic)

theorem return_matched {root a b entryS entryT s t}
    (ls : ReturnPlacement (root + 176#64) a entryS s) (lt : ReturnPlacement (root + 176#64) b entryT t)
    (hs : s.ms = none) (ht : t.ms = none) (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ events, UpdateReplay root a s events (finish s) ∧ UpdateReplay root b t events (finish t) ∧ events.length ≤ 16 := by
  have after (u : Cpu) (live : u.ms = none) : (step zeroStatus u).rip = u.rip + 5#64 := by
    simp [zeroStatus, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.writeOperand, Cpu.setRip, Cpu.setReg]
  have obs : blockObservation updateRestoreCode s = blockObservation updateRestoreCode t := by
    change (s.rip, zeroStatus, []) :: blockObservation _ (step zeroStatus s) =
      (t.rip, zeroStatus, []) :: blockObservation _ (step zeroStatus t)
    rw [ordinaryScalarObs, ordinaryScalarObs, pc]
    congr 1
    have x := statusView s hs
    have y := statusView t ht
    exact callerReturn_tracePublic 8 4 ((after s hs).trans ((congrArg (· + 5#64) pc).trans (after t ht).symm))
      (x.2.1.trans (sp.trans y.2.1.symm)) x.1 y.1
  obtain ⟨events, l, r, count⟩ := matchedFragment (updateFetch root) ls.placed lt.placed obs
  exact ⟨events, l, r, count.trans_le (by decide +kernel)⟩

end Crypto.SHA512Update.X86_64
